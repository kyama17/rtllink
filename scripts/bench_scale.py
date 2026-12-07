#!/usr/bin/env python3
"""Deterministic synthetic scale bench images (stdlib only, opt-in).

The images are Yosys-style JSON netlists shaped like a prefix-OR tree plus a
control mux tree and a payload mux tree.  They are **generated, not
synthesised**: no Yosys, Lean, emitter or ``rtllink check`` process is started,
so the tool is safe to run in the CI environment used by this repository.

For N in {8, 16, 32, 64, 128} the canonical JSON is byte-stable; its SHA-256 is
pinned by ``tests/test_bench_scale.py``.  Reported ``checks`` are a *projected*
exhaustive workload: for each observed output bit, one comparison per assignment
to the input atoms in its cone of influence (``2 ** atom_width``).  They are not
measured ``rtllink check`` results and never enter the sign-off gate.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import resource
import sys
import time
from pathlib import Path

#: Supported scale points.  Other widths are refused (the pins only cover these).
SCALE_NS = (8, 16, 32, 64, 128)
#: Payload width of the synthetic image; fixed so the SHA pins stay meaningful.
PAYLOAD_WIDTH = 8
MODULE = "scale_bench"
CONTROL_PORTS = frozenset({"req_i", "sel_i"})
DATA_PORTS = frozenset({"data_i"})
#: Default sampled assignments per scale point in ``--measure`` mode.  The
#: exhaustive ``checks`` aggregate stays a projection; these are real runs.
MEASURE_VECTORS = 32
#: Same pinned 32-bit LCG family as crosscheck's hybrid mode (no random.Random).
LCG_MULTIPLIER = 1103515245
LCG_INCREMENT = 12345
LCG_MODULUS = 1 << 32


def _bin(n: int) -> str:
    """Yosys-style 32-bit binary parameter."""
    return format(n, "032b")


class _Builder:
    """Allocate net bits and cells in a fixed order."""

    def __init__(self) -> None:
        self.next_bit = 0
        self.cells: dict[str, dict] = {}
        self.netnames: dict[str, dict] = {}

    def bits(self, count: int = 1) -> list[int]:
        out = list(range(self.next_bit, self.next_bit + count))
        self.next_bit += count
        return out

    def cell(self, name: str, ctype: str, a: list[int], b: list[int],
             s: list[int], y: list[int]) -> None:
        assert name not in self.cells
        conns = {"A": a, "B": b, "Y": y}
        if ctype == "$mux":
            conns["S"] = s
        self.cells[name] = {
            "type": ctype,
            "parameters": {"A_WIDTH": _bin(len(a)), "B_WIDTH": _bin(len(b)),
                           "Y_WIDTH": _bin(len(y))},
            "port_directions": {port: ("output" if port == "Y" else "input")
                                for port in conns},
            "connections": conns,
        }

    def name(self, net: str, bits: list[int]) -> None:
        assert net not in self.netnames
        self.netnames[net] = {"bits": list(bits)}


def build_image(n: int, *, dw: int = PAYLOAD_WIDTH) -> dict:
    """Build one synthetic netlist.  Identical arguments give identical bytes.

    The design has three observation words: ``prefix_o`` (bit i is the OR of
    ``req_i[0..i]``), ``mux_o`` (one of the request bits selected by ``sel_i``)
    and ``data_o`` (one of the N payload words of ``data_i``, DW bits wide,
    selected by the same ``sel_i``).  Control and data atoms therefore stay
    disjoint, mirroring the control/data separation planned for the real
    emitter (issue #2).
    """
    if n not in SCALE_NS:
        raise ValueError(f"unsupported N={n}; expected one of {SCALE_NS}")
    if dw <= 0:
        raise ValueError(f"payload width must be positive, got {dw}")
    select_width = n.bit_length() - 1
    if 1 << select_width != n:
        raise ValueError(f"N must be a power of two, got {n}")

    b = _Builder()
    req = b.bits(n)
    sel = b.bits(select_width)
    # N payload words of DW bits each; word i occupies data[i*DW:(i+1)*DW].
    data = b.bits(n * dw)
    b.name("req_i", req)
    b.name("sel_i", sel)
    b.name("data_i", data)

    # Prefix OR: stage k combines bit i with bit i - 2**k.  N - 2**k cells.
    prev = req
    for k in range(select_width):
        distance = 1 << k
        curr: list[int] = []
        for i in range(n):
            if i < distance:
                curr.append(prev[i])
                continue
            (out,) = b.bits()
            b.cell(f"prefix.s{k}.b{i}", "$or", [prev[i]],
                   [prev[i - distance]], [], [out])
            curr.append(out)
        b.name(f"prefix.s{k}", curr)
        prev = curr
    prefix_out = prev

    # Control mux tree: halve the candidate request bits at each stage.
    level = req
    for k in range(select_width):
        nxt: list[int] = []
        for j in range(0, len(level), 2):
            (out,) = b.bits()
            b.cell(f"mux.s{k}.b{j}", "$mux", [level[j]], [level[j + 1]],
                   [sel[select_width - 1 - k]], [out])
            nxt.append(out)
        b.name(f"mux.s{k}", nxt)
        level = nxt
    mux_out = level

    # Payload mux tree: one 1-bit mux chain per payload bit (N-1 cells each).
    data_out: list[int] = []
    for lane in range(dw):
        level = [data[word * dw + lane] for word in range(n)]
        for k in range(select_width):
            nxt = []
            for j in range(0, len(level), 2):
                (out,) = b.bits()
                b.cell(f"data.b{lane}.s{k}.b{j}", "$mux", [level[j]],
                       [level[j + 1]], [sel[select_width - 1 - k]], [out])
                nxt.append(out)
            b.name(f"data.b{lane}.s{k}", nxt)
            level = nxt
        data_out.extend(level)

    ports = {
        "req_i": {"direction": "input", "bits": req},
        "sel_i": {"direction": "input", "bits": sel},
        "data_i": {"direction": "input", "bits": data},
        "prefix_o": {"direction": "output", "bits": prefix_out},
        "mux_o": {"direction": "output", "bits": mux_out},
        "data_o": {"direction": "output", "bits": data_out},
    }
    return {
        "creator": "rtllink bench_scale synthetic/1 (stdlib only)",
        "modules": {
            MODULE: {
                "attributes": {"hdlname": MODULE,
                               "top": _bin(1)},
                "ports": ports,
                "cells": b.cells,
                "netnames": b.netnames,
            }
        },
    }


def canonical_bytes(image: dict) -> bytes:
    """The exact bytes whose SHA-256 is pinned by the tests."""
    return json.dumps(image, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True).encode("utf-8")


def _producers(module: dict) -> dict[int, tuple]:
    producers: dict[int, tuple] = {}
    for port, entry in module["ports"].items():
        if entry["direction"] != "input":
            continue
        for index, bit in enumerate(entry["bits"]):
            if bit in producers:
                raise ValueError(f"multi-driven input bit {bit}")
            producers[bit] = ("input", port, index)
    for name, cell in module["cells"].items():
        for bit in cell["connections"]["Y"]:
            if bit in producers:
                raise ValueError(f"multi-driven cell output bit {bit}")
            producers[bit] = ("cell", name)
    return producers


def cone_inventory(image: dict) -> list[dict]:
    """One cone per observed output bit, with its reachable input atoms.

    This is the synthetic analogue of ``rtllink.cones``: traversal stops at
    input ports, collects distinct cells on the paths, and never confuses a
    control atom with a data atom.  ``cases = 2 ** atom_width`` is the number
    of assignments an exhaustive checker would need for that single cone.
    """
    module = image["modules"][MODULE]
    producers = _producers(module)
    cones: list[dict] = []
    for port, entry in module["ports"].items():
        if entry["direction"] != "output":
            continue
        for index, bit in enumerate(entry["bits"]):
            seen_bits: set[int] = set()
            seen_cells: set[str] = set()
            atoms: set[tuple[str, int]] = set()
            stack = [bit]
            while stack:
                cur = stack.pop()
                if cur in seen_bits:
                    continue
                seen_bits.add(cur)
                source = producers.get(cur)
                if source is None:
                    raise ValueError(f"undriven net bit {cur}")
                if source[0] == "input":
                    atoms.add((source[1], source[2]))
                    continue
                seen_cells.add(source[1])
                conns = module["cells"][source[1]]["connections"]
                for key in ("A", "B", "S"):
                    stack.extend(conns.get(key, []))
            control = sum(1 for atom in atoms if atom[0] in CONTROL_PORTS)
            data = sum(1 for atom in atoms if atom[0] in DATA_PORTS)
            if control + data != len(atoms):
                raise ValueError(f"unexpected atom port in cone {port}[{index}]")
            width = len(atoms)
            cones.append({
                "name": f"{port}[{index}]",
                "atom_width": width,
                "cases": 1 << width,
                "control_atoms": control,
                "data_atoms": data,
                "cells": len(seen_cells),
            })
    return cones


def report(n: int, *, dw: int = PAYLOAD_WIDTH) -> dict:
    """Aggregate SHA, cell census, cone count and projected checks for one N."""
    image = build_image(n, dw=dw)
    blob = canonical_bytes(image)
    cones = cone_inventory(image)
    module = image["modules"][MODULE]
    census: dict[str, int] = {}
    for cell in module["cells"].values():
        census[cell["type"]] = census.get(cell["type"], 0) + 1
    select_width = n.bit_length() - 1
    return {
        "n": n,
        "dw": dw,
        "select_width": select_width,
        "sha256": hashlib.sha256(blob).hexdigest(),
        "json_bytes": len(blob),
        "cells": len(module["cells"]),
        "cell_census": dict(sorted(census.items())),
        "cones": len(cones),
        "control_cones": sum(1 for c in cones if c["data_atoms"] == 0),
        "data_cones": sum(1 for c in cones if c["data_atoms"] > 0),
        "checks": sum(c["cases"] for c in cones),
        "vector_space": 1 << (n + select_width + n * dw),
        "cones_detail": cones,
    }


# ---------------------------------------------------------------------------
# Opt-in measurement: actually run the generated images through a Python
# evaluator.  No external tool is started; wall time and peak RSS come from
# stdlib only, and the sampled vectors are deterministic.
# ---------------------------------------------------------------------------


def _lcg(seed: int):
    x = seed & 0xffffffff
    while True:
        x = (LCG_MULTIPLIER * x + LCG_INCREMENT) % LCG_MODULUS
        yield x


def _boundary_vector(n: int, select_width: int, dw: int, index: int) -> list[int]:
    """Four fixed boundary assignments (zero, ones, max select, first lane)."""
    total = n + select_width + n * dw
    bits = [0] * total
    if index == 1:
        return [1] * total
    if index == 2:
        for i in range(select_width):
            bits[n + i] = 1
    elif index == 3:
        bits[0] = 1
        for i in range(dw):
            bits[n + select_width + i] = 1
    return bits


class NetlistEvaluator:
    """Bit-accurate evaluator for a generated image (``$or`` / ``$mux``).

    The bit lists are LSB-first and a Yosys ``$mux`` yields ``S ? B : A``,
    matching :func:`build_image`.  Cell outputs are memoised per assignment.
    """

    def __init__(self, module: dict) -> None:
        self.module = module
        self.producers = _producers(module)
        self.memo: dict[str, list[int]] = {}

    def _bit(self, bit, env: dict, stack: frozenset) -> int:
        if isinstance(bit, str):
            if bit not in ("0", "1"):
                raise ValueError(f"x/z connection constant {bit!r}")
            return int(bit)
        source = self.producers.get(bit)
        if source is None:
            raise ValueError(f"undriven net bit {bit}")
        if source[0] == "input":
            port, index = source[1], source[2]
            if index >= len(env[port]):
                raise ValueError(f"{port}[{index}] outside the assignment")
            return env[port][index] & 1
        name = source[1]
        if name in stack:
            raise ValueError(f"combinational cycle through cell {name!r}")
        if name not in self.memo:
            self.memo[name] = self._cell(name, env, frozenset(stack | {name}))
        # Every generated cell has a one-bit Y; `_producers` records the cell
        # name only (see _producers above).
        if len(self.memo[name]) != 1:
            raise ValueError(f"{name}: expected a one-bit Y")
        return self.memo[name][0]

    def _cell(self, name: str, env: dict, stack: frozenset) -> list[int]:
        cell = self.module["cells"][name]
        ctype = cell["type"]
        conns = cell["connections"]

        def bits(port: str) -> list[int]:
            return [self._bit(x, env, stack) for x in conns.get(port, [])]

        a, b = bits("A"), bits("B")
        if ctype == "$or":
            if len(a) != len(b):
                raise ValueError(f"{name}: $or operand width mismatch")
            return [x | y for x, y in zip(a, b)]
        if ctype == "$mux":
            s = bits("S")
            if len(s) != 1 or len(a) != len(b):
                raise ValueError(f"{name}: $mux select/width mismatch")
            return [y if s[0] else x for x, y in zip(a, b)]
        raise ValueError(f"unsupported cell type {ctype!r} at {name!r}")

    def run(self, env: dict) -> dict[str, list[int]]:
        """Evaluate every output port for one complete input assignment."""
        self.memo = {}
        return {
            name: [self._bit(bit, env, frozenset()) for bit in entry["bits"]]
            for name, entry in self.module["ports"].items()
            if entry["direction"] == "output"
        }


def expected_outputs(n: int, dw: int, env: dict) -> dict[str, list[int]]:
    """Closed-form gold: prefix OR, selected request, selected payload word.

    ``build_image`` feeds ``sel[log2(N)-1-k]`` into mux stage ``k``, so the
    first (coarsest) stage contributes the *least* significant index bit.
    """
    sel = env["sel_i"]
    select = sum(sel[len(sel) - 1 - i] << i for i in range(len(sel)))
    if select >= n:
        raise ValueError(f"select {select} is outside N={n}")
    prefix: list[int] = []
    acc = 0
    for bit in env["req_i"]:
        acc |= bit
        prefix.append(acc)
    return {
        "prefix_o": prefix,
        "mux_o": [env["req_i"][select]],
        "data_o": [env["data_i"][select * dw + lane] for lane in range(dw)],
    }


def measure(n: int, *, vectors: int = MEASURE_VECTORS,
            dw: int = PAYLOAD_WIDTH, seed: int = 1) -> dict:
    """Run ``vectors`` deterministic assignments through the generated image.

    Reports real comparisons (``measured_checks``) and mismatches against the
    closed-form gold, plus wall time and peak RSS from stdlib.  ``checks`` from
    :func:`report` remains the unchanged projected exhaustive workload.
    """
    if n not in SCALE_NS:
        raise ValueError(f"unsupported N={n}; expected one of {SCALE_NS}")
    if vectors < 1:
        raise ValueError(f"vectors must be positive, got {vectors}")
    image = build_image(n, dw=dw)
    module = image["modules"][MODULE]
    evaluator = NetlistEvaluator(module)
    select_width = n.bit_length() - 1
    input_bits = n + select_width + n * dw
    rng = _lcg(seed)
    baseline = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    start = time.perf_counter()
    checks = 0
    mismatches = 0
    for index in range(vectors):
        if index < min(4, vectors):
            bits = _boundary_vector(n, select_width, dw, index)
        else:
            bits = [(next(rng) >> 16) & 1 for _ in range(input_bits)]
        env = {
            "req_i": bits[:n],
            "sel_i": bits[n:n + select_width],
            "data_i": bits[n + select_width:],
        }
        got = evaluator.run(env)
        want = expected_outputs(n, dw, env)
        for port, expected in want.items():
            actual = got[port]
            if len(actual) != len(expected):
                raise ValueError(f"{port}: got {len(actual)} bits, want {len(expected)}")
            for observed, gold in zip(actual, expected):
                checks += 1
                if observed != gold:
                    mismatches += 1
    wall_s = time.perf_counter() - start
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    aggregate = report(n, dw=dw)
    return {
        "n": n,
        "dw": dw,
        "vectors": vectors,
        "seed": seed,
        "input_bits": input_bits,
        "sha256": aggregate["sha256"],
        "cells": aggregate["cells"],
        "cones": aggregate["cones"],
        "projected_checks": aggregate["checks"],
        "measured_checks": checks,
        "mismatches": mismatches,
        "wall_s": round(wall_s, 6),
        "peak_rss_kib": peak,
        "rss_delta_kib": max(0, peak - baseline),
    }


def render_markdown(results: list[dict], measured: list[dict] | None) -> str:
    """Human-readable, gate-external record for ``docs/benchmark_scale.md``."""
    lines = [
        "# Scale bench (opt-in reference measurement)",
        "",
        "Generated by `python3 scripts/bench_scale.py --all --measure "
        "--out docs/benchmark_scale.md`.  Stdlib only: no Yosys, Lean, emitter "
        "or `rtllink check` call.  This is **not** a sign-off gate; the sign-off "
        "condition `exit == 0 && TIMEOUT == 0 && UNKNOWN == 0` is unchanged.",
        "",
        "`projected checks` = sum of `2 ** atom_width` over the observed bit "
        "cones (unchanged pin).  `measured checks` = observed output bits x "
        "sampled assignments actually evaluated by the Python netlist "
        "evaluator, compared against the closed-form gold.  Vectors are the "
        "four boundary assignments plus a pinned 32-bit LCG sample; wall time "
        "comes from `time.perf_counter`, peak RSS from `resource.ru_maxrss` "
        "(Linux KiB, process high-water mark; the delta is relative to the "
        "baseline taken before that scale point).  Timing/RSS depend on the "
        "host and are recorded, not pinned.",
        "",
        "| N | cells | cones | projected checks | measured checks | vectors | "
        "wall (s) | peak RSS (KiB) | delta RSS (KiB) | mismatches | sha256 |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for index, result in enumerate(results):
        m = measured[index] if measured is not None else None
        values = [
            str(result["n"]), str(result["cells"]), str(result["cones"]),
            str(result["checks"]),
            str(m["measured_checks"]) if m else "—",
            str(m["vectors"]) if m else "—",
            f"{m['wall_s']:.6f}" if m else "—",
            str(m["peak_rss_kib"]) if m else "—",
            str(m["rss_delta_kib"]) if m else "—",
            str(m["mismatches"]) if m else "—",
            result["sha256"],
        ]
        lines.append("| " + " | ".join(values) + " |")
    lines += [
        "",
        "SHA-256 and the projected aggregate are byte-stable and pinned by "
        "`tests/test_bench_scale.py`.  A non-zero `mismatches` count is a "
        "generator/evaluator disagreement and makes the run invalid.",
        "",
    ]
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--n", type=int, choices=SCALE_NS, default=SCALE_NS[0],
                        help="single scale point (default: 8)")
    parser.add_argument("--all", action="store_true",
                        help="report every scale point in {8,16,32,64,128}")
    parser.add_argument("--out", type=Path, metavar="DIR_OR_FILE.md",
                        help="write canonical JSON images as N.json into a "
                             "directory, or a markdown report when the path "
                             "ends in .md")
    parser.add_argument("--json", action="store_true",
                        help="print machine-readable JSON instead of a summary")
    parser.add_argument("--measure", action="store_true",
                        help="opt-in: actually evaluate the generated images "
                             "in Python and time the run (never part of "
                             "sign-off)")
    parser.add_argument("--vectors", type=int, default=MEASURE_VECTORS,
                        metavar="K",
                        help=f"sampled assignments per N in --measure mode "
                             f"(default: {MEASURE_VECTORS})")
    args = parser.parse_args(argv)
    points = SCALE_NS if args.all else (args.n,)
    results = [report(n) for n in points]
    measured = None
    if args.measure:
        if args.vectors < 1:
            raise ValueError(f"--vectors must be positive, got {args.vectors}")
        measured = [measure(n, vectors=args.vectors) for n in points]
        for result, sample in zip(results, measured):
            result["measured"] = sample
    markdown = render_markdown(results, measured)
    report_path = args.out if args.out is not None and args.out.suffix == ".md" else None
    if report_path is not None:
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_text(markdown, encoding="utf-8")
    elif args.out is not None:
        args.out.mkdir(parents=True, exist_ok=True)
        for n, result in zip(points, results):
            (args.out / f"n{n}.json").write_bytes(
                canonical_bytes(build_image(n)))
        if measured is not None:
            (args.out / "benchmark_scale.md").write_text(markdown, encoding="utf-8")
    if args.json:
        json.dump(results if args.all else results[0], sys.stdout,
                  sort_keys=True, separators=(",", ":"))
        sys.stdout.write("\n")
    elif args.measure and report_path is None:
        sys.stdout.write(markdown)
    else:
        for r in results:
            print(f"N={r['n']:3d} cells={r['cells']:5d} "
                  f"cones={r['cones']:4d} checks={r['checks']} "
                  f"sha256={r['sha256']}")
            if measured is not None:
                print(f"    measured checks={r['measured']['measured_checks']} "
                      f"mismatches={r['measured']['mismatches']} "
                      f"wall={r['measured']['wall_s']:.6f}s "
                      f"peak_rss={r['measured']['peak_rss_kib']}KiB")
        if report_path is not None:
            print(f"wrote {report_path}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except ValueError as exc:
        print(f"bench_scale: {exc}", file=sys.stderr)
        raise SystemExit(2) from None