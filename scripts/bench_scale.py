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
import sys
from pathlib import Path

#: Supported scale points.  Other widths are refused (the pins only cover these).
SCALE_NS = (8, 16, 32, 64, 128)
#: Payload width of the synthetic image; fixed so the SHA pins stay meaningful.
PAYLOAD_WIDTH = 8
MODULE = "scale_bench"
CONTROL_PORTS = frozenset({"req_i", "sel_i"})
DATA_PORTS = frozenset({"data_i"})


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


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--n", type=int, choices=SCALE_NS, default=SCALE_NS[0],
                        help="single scale point (default: 8)")
    parser.add_argument("--all", action="store_true",
                        help="report every scale point in {8,16,32,64,128}")
    parser.add_argument("--out", type=Path, metavar="DIR",
                        help="also write canonical JSON images as N.json")
    parser.add_argument("--json", action="store_true",
                        help="print machine-readable JSON instead of a summary")
    args = parser.parse_args(argv)
    points = SCALE_NS if args.all else (args.n,)
    results = [report(n) for n in points]
    if args.out is not None:
        args.out.mkdir(parents=True, exist_ok=True)
        for n, result in zip(points, results):
            (args.out / f"n{n}.json").write_bytes(
                canonical_bytes(build_image(n)))
    if args.json:
        json.dump(results if args.all else results[0], sys.stdout,
                  sort_keys=True, separators=(",", ":"))
        sys.stdout.write("\n")
    else:
        for r in results:
            print(f"N={r['n']:3d} cells={r['cells']:5d} "
                  f"cones={r['cones']:4d} checks={r['checks']} "
                  f"sha256={r['sha256']}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except ValueError as exc:
        print(f"bench_scale: {exc}", file=sys.stderr)
        raise SystemExit(2) from None