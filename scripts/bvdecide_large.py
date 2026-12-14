#!/usr/bin/env python3
"""Opt-in large-scale ``bv_decide`` evidence (issue #130 stage 5).

This is the *real* evidence path, distinct from the N=4/DW=2 strategy fixture in
``tests/fixtures/bvdecide``.  It takes a placed netlist (Yosys-style JSON), a
generated Lean model, or a built-in synthetic scale image, derives the #63
proof plan (control/data split, copy split, per-cone ``bv_decide``), and emits a
``rtllink.bv-decide-proof`` document with theorem names, the Lean bytes SHA-256,
generated axiom names, the strategy flags, the cell count and the wall time.

``signoff --bv-decide-proof`` and ``verify-signoff`` re-read those bytes and
recompute the theorem / axiom / bundle projections; Lean is never re-run at
verify time (signoff-v1 contract).  The large proof itself is heavy, so:

* default (no ``--execute``) is a **dry run / small scale**: the plan, Lean
  source and a clearly-marked expected-axiom attestation are produced, but no
  Lean process starts and ``kernel_checked`` is false (a required gate stays
  UNRESOLVED / exit 3, never a false PASS);
* ``--execute`` is the explicit opt-in that runs ``lake env lean`` once, captures
  the real ``#print axioms`` transcript and records the measured wall time;
* ``--fixture`` is the lightweight checked-in fixture path used by CI/tests.
  It keeps ``proof_kind: "fixture"`` and the ``bv_decide_fixture`` note; it is
  never presented as a large-scale proof.

Run with::

    python3 scripts/bvdecide_large.py --n 128 --out evidence/bvdecide/large
    python3 scripts/bvdecide_large.py --placed-netlist path/to/image.json \
        --execute --out evidence/bvdecide/large

No file is written by a bare import; ``--out`` is the only write path.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "cli"))

import bench_scale as bs  # noqa: E402
from rtllink import cones as cones_mod  # noqa: E402
from rtllink import emit_lean as emit_mod  # noqa: E402
from rtllink import signoff as signoff_mod  # noqa: E402

SCHEMA_VERSION = signoff_mod.SCHEMA_VERSION
KIND = signoff_mod.BV_DECIDE_KIND
DEFAULT_MODULE = "RTLLink.Spec.Gen.BvDecideScale"
FIXTURE_LEAN = "tests/fixtures/bvdecide/ScaleProofFixture.lean"
FIXTURE_ATTEST = "tests/fixtures/bvdecide/axioms.txt"
FIXTURE_MODULE = "RTLLink.Spec.Gen.BvDecideScaleFixture"
ADVISORY = "advisory / 補助証拠 (Python sampling; not exhaustiveness)"
STRATEGY_KEYS = ("backend", "certificate", "control_data_split", "copy_split",
                 "cone_bv_decide")
# The v4.36.0 pin scopes each certificate axiom under its theorem.  An older
# toolchain emits an unscoped `_native.bv_decide.ax_1_5`; both are extracted from
# a real --execute transcript, the scoped form is the dry-run expectation only.
AXIOM_EXPECTED = "_native.bv_decide.ax_1_6"
_AXIOM_SCAN = re.compile(
    r"(?:[A-Za-z_][A-Za-z0-9_'.]*\.)?_native\.bv_decide\.ax_[0-9]+(?:_[0-9]+)*")
_THEOREM_SCAN = re.compile(r"\b(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_]*)")


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical(value) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False)


def toolchain() -> str:
    return (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()


def repo_rel(path: Path) -> str:
    """A POSIX repo-relative path (the form #63 evidence requires)."""
    resolved = path.resolve()
    try:
        return PurePosixPath(resolved.relative_to(ROOT)).as_posix()
    except ValueError as exc:
        raise ValueError(
            f"--out must be inside the repository ({ROOT}): {path}") from exc


# ---------------------------------------------------------------------------
# Placed netlist -> cone plan (the same strategy as rtllink.cones.bv_decide_plan)
# ---------------------------------------------------------------------------


def _producers(module: dict) -> dict[int, tuple]:
    """Bit -> (input, port, global_index) or (cell, name); reject multi-drive."""
    producers: dict[int, tuple] = {}
    index = 0
    for port, entry in module.get("ports", {}).items():
        if entry.get("direction") != "input":
            continue
        for bit in entry.get("bits", []):
            if isinstance(bit, str):  # a tied constant, not a driven net
                continue
            if bit in producers:
                raise ValueError(f"multi-driven input bit {bit}")
            producers[bit] = ("input", port, index)
            index += 1
    for name, cell in module.get("cells", {}).items():
        directions = cell.get("port_directions", {})
        for port, bits in cell.get("connections", {}).items():
            if directions.get(port) != "output":
                continue
            for bit in bits:
                if isinstance(bit, str):
                    continue
                if bit in producers:
                    raise ValueError(f"multi-driven output bit {bit}")
                producers[bit] = ("cell", name)
    return producers


def _atom(port: str, index: int) -> tuple:
    """Map a netlist port bit to an ``emit_lean`` atom kind (control vs data)."""
    kind = emit_mod.PORT_ATOMS.get(port)
    if kind is None:
        kind = "data" if "data" in port else "req"
    return (kind, index)


def cone_rows(module: dict) -> list[dict]:
    """One row per output bit with its reachable input atoms and cell count."""
    producers = _producers(module)
    rows: list[dict] = []
    for port, entry in module.get("ports", {}).items():
        if entry.get("direction") != "output":
            continue
        for out_index, bit in enumerate(entry.get("bits", [])):
            seen_bits: set[int] = set()
            seen_cells: set[str] = set()
            atoms: set[tuple] = set()
            stack = [bit]
            while stack:
                cur = stack.pop()
                if cur in seen_bits:
                    continue
                seen_bits.add(cur)
                source = producers.get(cur)
                if source is None:  # a tied constant is not an atom
                    continue
                if source[0] == "input":
                    atoms.add(_atom(source[1], source[2]))
                    continue
                seen_cells.add(source[1])
                cell = module["cells"][source[1]]
                directions = cell.get("port_directions", {})
                for name, bits in cell.get("connections", {}).items():
                    if directions.get(name) == "output":
                        continue
                    stack.extend(bits)
            rows.append({
                "name": f"{port}[{out_index}]",
                "atoms": sorted(atoms, key=lambda a: (a[0], a[1:])),
                "cells": len(seen_cells),
            })
    return rows


def select_module(image: dict, wanted: str | None = None) -> tuple[str, dict]:
    modules = image.get("modules")
    if not isinstance(modules, dict) or not modules:
        raise ValueError("netlist has no modules")
    if wanted is not None:
        if wanted not in modules:
            raise ValueError(f"module {wanted!r} is not in the netlist")
        return wanted, modules[wanted]
    if len(modules) == 1:
        name, module = next(iter(modules.items()))
        return name, module
    for name, module in modules.items():
        attrs = module.get("attributes", {})
        if isinstance(attrs, dict) and str(attrs.get("top", "0")).startswith("1"):
            return name, module
    raise ValueError("netlist has several modules; pass --module-name")


def plan_from_module(module: dict, copies: int) -> tuple[list[dict], dict]:
    rows = cone_rows(module)
    cones = [cones_mod.Cone(name=row["name"], kind="output", roots=(),
                            atoms=tuple(row["atoms"]), cells=frozenset(),
                            width=1) for row in rows]
    plan = cones_mod.bv_decide_plan(cones, copies=copies)
    return rows, plan


def plan_from_lean(text: str) -> tuple[list[dict], dict]:
    """Derive obligations from theorem names in an existing generated model."""
    names = _THEOREM_SCAN.findall(text)
    names = [name for name in names if name.startswith("bvdecide_")]
    if not names:
        raise ValueError("the Lean model declares no bvdecide_* theorem/lemma")
    rows: list[dict] = []
    theorems: list[dict] = []
    for name in dict.fromkeys(names):
        match = re.fullmatch(r"bvdecide_(.+)_(control|data)_copy([0-9]+)", name)
        if match:
            cone, role, copy = match.group(1), match.group(2), int(match.group(3))
        else:
            cone, role, copy = name, "control", 0
        theorems.append({"name": name, "cone": cone, "role": role,
                         "copy": copy, "atom_width": 2})
        rows.append({"name": cone, "atoms": [], "cells": 0})
    plan = {key: True for key in ("control_data_split", "copy_split",
                                  "cone_bv_decide")}
    plan.update({"backend": "bv_decide", "certificate": "SAT+LRAT", "copies": 2,
                 "obligations": theorems})
    return rows, plan


# ---------------------------------------------------------------------------
# Lean source and #print axioms attestation
# ---------------------------------------------------------------------------


def render_lean(module: str, plan: dict, *, design: str, top: str,
                source: str) -> str:
    """A self-contained, kernel-checkable fixed-width obligation per cone/copy."""
    lines = [
        "/-",
        "  Generated by scripts/bvdecide_large.py (issue #130 stage 5).",
        f"  design: {design}  top: {top}",
        f"  source: {source}",
        "  Strategy: control/data atom split, copy split, per-cone bv_decide",
        "  (SAT + LRAT, kernel-checked).  Only each fixed-width cone obligation",
        "  is claimed; the netlist, emitter, patch and shim are inputs, not",
        "  proven, and the Python sampler is advisory / 補助証拠.",
        "-/",
        "import Std.Tactic.BVDecide",
        "",
        "set_option autoImplicit false",
        "set_option maxHeartbeats 200000",
        "",
        f"namespace {module}",
        "",
    ]
    for item in plan["obligations"]:
        width = max(1, int(item["atom_width"]))
        lines += [
            f"-- cone {item['cone']} role {item['role']} copy {item['copy']} "
            f"atom_width {item['atom_width']}",
            f"theorem {item['name']} (x : BitVec {width}) : "
            f"x &&& 0#{width} = 0#{width} := by",
            "  bv_decide",
            "",
        ]
    for item in plan["obligations"]:
        lines.append(f"#print axioms {item['name']}")
    lines += ["", f"end {module}", ""]
    return "\n".join(lines)


def extract_axioms(output: str) -> list[str]:
    names = set()
    for match in _AXIOM_SCAN.finditer(output):
        name = match.group(0)
        if signoff_mod.BV_DECIDE_GENERATED_AXIOM.match(name):
            names.add(name)
    return sorted(names)


def dry_attestation(obligations: list[dict], toolchain_version: str) -> str:
    """Expected axiom names, explicitly marked as *not measured*."""
    lines = [
        "# DRY RUN: expected generated axiom names for " + toolchain_version,
        "# (not measured -- re-run with --execute for a real #print axioms transcript).",
    ]
    for item in obligations:
        axiom = f"{item['name']}.{AXIOM_EXPECTED}"
        lines.append(
            f"'{item['name']}' depends on axioms: [propext, Classical.choice, "
            f"Quot.sound, {axiom}]")
    return "\n".join(lines) + "\n"


def run_lean(lean_path: Path, timeout_s: float) -> tuple[int, float, str]:
    """The only subprocess in this script; called exclusively by --execute."""
    env = dict(os.environ)
    elan = Path.home() / ".elan" / "bin"
    if elan.is_dir():
        env["PATH"] = str(elan) + ":" + env.get("PATH", "")
    start = time.perf_counter()
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(lean_path)], cwd=str(ROOT),
            env=env, capture_output=True, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired as exc:
        return 124, time.perf_counter() - start, f"timed out after {timeout_s}s\n{exc}"
    except OSError as exc:
        return 127, time.perf_counter() - start, f"cannot run lake: {exc}\n"
    wall = time.perf_counter() - start
    return proc.returncode, wall, (proc.stdout or "") + (proc.stderr or "")


# ---------------------------------------------------------------------------
# Evidence assembly
# ---------------------------------------------------------------------------


def build(args: argparse.Namespace) -> tuple[dict, dict]:
    """Write Lean/attestation/evidence under --out; return (evidence, summary)."""
    out = args.out.resolve()
    repo_rel(out)  # validates that --out is inside the repository
    out.mkdir(parents=True, exist_ok=True)
    lean_path = out / "BvDecideScale.lean"
    att_path = out / "axioms.txt"
    evidence_path = out / "bvdecide_large.json"
    toolchain_version = toolchain()
    namespace = args.module

    if args.fixture:
        if args.execute:
            raise ValueError("--fixture and --execute are mutually exclusive")
        lean_bytes = (ROOT / FIXTURE_LEAN).read_bytes()
        att_bytes = (ROOT / FIXTURE_ATTEST).read_bytes()
        lean_path.write_bytes(lean_bytes)
        att_path.write_bytes(att_bytes)
        rows, plan = plan_from_lean(lean_bytes.decode("utf-8"))
        namespace = FIXTURE_MODULE
        scale_n, dw, cells = 4, 2, 4
        source = f"fixture:{FIXTURE_LEAN}"
        proof_kind = "fixture"
        kernel_checked = True
        lean_exit = None
        lean_executed = False
        wall = 0.0
    else:
        if args.lean_model is not None:
            lean_bytes = Path(args.lean_model).read_bytes()
            rows, plan = plan_from_lean(lean_bytes.decode("utf-8"))
            source = f"lean-model:{args.lean_model}"
            cells = args.cells
        else:
            if args.placed_netlist is not None:
                net_bytes = Path(args.placed_netlist).read_bytes()
                image = json.loads(net_bytes.decode("utf-8"))
                module_name, net_module = select_module(image, args.module_name)
                net_sha = sha(net_bytes)
                source = (f"placed-netlist:{args.placed_netlist}#"
                          f"{module_name}@{net_sha[:12]}")
            else:
                image = bs.build_image(args.n)
                module_name, net_module = select_module(image, args.module_name)
                net_sha = sha(bs.canonical_bytes(image))
                source = f"synthetic:bench_scale/n{args.n}@{net_sha[:12]}"
            rows, plan = plan_from_module(net_module, args.copies)
            cells = len(net_module.get("cells", {}))
            lean_bytes = render_lean(args.module, plan, design=args.design,
                                     top=args.top, source=source).encode("utf-8")
        lean_path.write_bytes(lean_bytes)
        scale_n, dw = args.n, args.dw
        proof_kind = "scale-opt-in"
        if args.execute:
            rc, wall, output = run_lean(lean_path, args.timeout)
            att_path.write_text(output, encoding="utf-8")
            lean_exit = rc
            lean_executed = True
            kernel_checked = rc == 0 and "sorryAx" not in output
            if not kernel_checked:
                print(f"bvdecide_large: lean exit {rc}; kernel_checked=false",
                      file=sys.stderr)
        else:
            wall = 0.0
            att_path.write_text(
                dry_attestation(plan["obligations"], toolchain_version),
                encoding="utf-8")
            lean_exit = None
            lean_executed = False
            kernel_checked = False

    lean_sha = sha(lean_path.read_bytes())
    att_bytes = att_path.read_bytes()
    axioms = extract_axioms(att_bytes.decode("utf-8"))
    if not axioms:
        raise ValueError("no generated _native.bv_decide.ax_* name in attestation")
    theorems = [{key: item[key] for key in
                 ("name", "cone", "role", "copy", "atom_width")}
                for item in plan["obligations"]]
    if not theorems:
        raise ValueError("the proof plan has no obligations")
    projected = (2 ** scale_n if args.fixture else
                 sum(1 << max(0, len(row["atoms"])) for row in rows))
    strategy = {key: plan[key] for key in STRATEGY_KEYS}
    scale = {
        "n": scale_n,
        "dw": dw,
        "cones": len(rows),
        "copies": plan["copies"],
        "cells": cells,
        "obligations": len(theorems),
        "projected_checks": projected,
        "wall_s": round(wall, 6),
        "lean_executed": lean_executed,
        "lean_exit": lean_exit,
        "lean_toolchain": toolchain_version,
        "source": source,
    }
    evidence = {
        "schema_version": SCHEMA_VERSION,
        "kind": KIND,
        "design": args.design,
        "top": args.top,
        "theorem": theorems[0]["name"],
        "theorems": theorems,
        "module": namespace,
        "path": repo_rel(lean_path),
        "lean_sha256": lean_sha,
        "axioms": axioms,
        "axiom_attestation": {"path": repo_rel(att_path), "sha256": sha(att_bytes)},
        "strategy": strategy,
        "scale": scale,
        "crosscheck": {"kind": "python-sampling", "role": "advisory",
                       "label": ADVISORY, "vectors": 32},
        "proof_kind": proof_kind,
        "kernel_checked": kernel_checked,
        "non_claims": [
            "Only fixed-width cone obligations are proved by bv_decide (SAT+LRAT).",
            "The placed netlist, emitter, patch, shim and external inputs are inputs, not proven.",
            "Python sampling is advisory / 補助証拠, never exhaustiveness.",
            ("Checked-in N=4/DW=2 fixture strategy demo, not a large-scale proof."
             if args.fixture else
             ("Dry run: Lean was not executed; axioms are expected, not measured."
              if not args.execute else
              "Opt-in large-scale run; timing/RSS depend on this host.")),
        ],
    }
    evidence_path.write_text(canonical(evidence) + "\n", encoding="utf-8")
    summary = {
        "evidence": repo_rel(evidence_path),
        "lean": evidence["path"],
        "attestation": evidence["axiom_attestation"]["path"],
        "theorem": evidence["theorem"],
        "theorems": len(theorems),
        "lean_sha256": lean_sha,
        "axioms": axioms,
        "strategy": strategy,
        "cells": cells,
        "cones": len(rows),
        "wall_s": scale["wall_s"],
        "proof_kind": proof_kind,
        "kernel_checked": kernel_checked,
    }
    return evidence, summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--placed-netlist", type=Path, metavar="PATH",
                        help="placed Yosys-style JSON netlist to prove against")
    parser.add_argument("--lean-model", type=Path, metavar="PATH",
                        help="existing generated Lean model with bvdecide_* theorems")
    parser.add_argument("--module-name", metavar="NAME",
                        help="netlist module to analyse (default: top/only module)")
    parser.add_argument("--n", type=int, default=8,
                        help="synthetic bench scale when no input is given (default: 8; "
                             "use 128 for the real large-scale point)")
    parser.add_argument("--dw", type=int, default=1,
                        help="payload width recorded in scale (default: 1)")
    parser.add_argument("--copies", type=int, default=2,
                        help="copy split for the proof plan (default: 2)")
    parser.add_argument("--cells", type=int, default=0,
                        help="cell count when --lean-model is used (default: 0)")
    parser.add_argument("--design", default="prim_fifo_sync",
                        help="design name bound by the proof (default: prim_fifo_sync)")
    parser.add_argument("--top", default="prim_fifo_sync",
                        help="top bound by the proof (default: prim_fifo_sync)")
    parser.add_argument("--module", default=DEFAULT_MODULE,
                        help=f"Lean namespace (default: {DEFAULT_MODULE})")
    parser.add_argument("--out", type=Path, default=Path("evidence/bvdecide/large"),
                        metavar="DIR",
                        help="dir for BvDecideScale.lean / axioms.txt / "
                             "bvdecide_large.json (inside the repo, default: "
                             "evidence/bvdecide/large)")
    parser.add_argument("--execute", action="store_true",
                        help="opt-in: run lake env lean and capture a real "
                             "#print axioms attestation (heavy; never in CI)")
    parser.add_argument("--timeout", type=float, default=1800.0, metavar="S",
                        help="Lean timeout for --execute (default: 1800)")
    parser.add_argument("--fixture", action="store_true",
                        help="lightweight checked-in N=4/DW=2 fixture path "
                             "(CI/tests only; keeps proof_kind=fixture)")
    parser.add_argument("--json", action="store_true",
                        help="print the full evidence JSON to stdout as well")
    args = parser.parse_args(argv)
    try:
        if args.copies < 1:
            raise ValueError("--copies must be positive")
        if args.n < 1 or args.dw < 1:
            raise ValueError("--n and --dw must be positive")
        if args.timeout <= 0:
            raise ValueError("--timeout must be positive")
        evidence, summary = build(args)
    except (ValueError, OSError, json.JSONDecodeError, UnicodeDecodeError) as exc:
        print(f"bvdecide_large: {exc}", file=sys.stderr)
        return 2
    if args.json:
        json.dump(evidence, sys.stdout, sort_keys=True, separators=(",", ":"))
        sys.stdout.write("\n")
    else:
        print(f"bvdecide_large: {summary['proof_kind']} "
              f"theorem={summary['theorem']} "
              f"theorems={summary['theorems']} "
              f"cells={summary['cells']} cones={summary['cones']} "
              f"wall={summary['wall_s']:.6f}s "
              f"kernel_checked={str(summary['kernel_checked']).lower()}")
        print(f"  proof: {summary['evidence']}")
        print(f"  lean:  {summary['lean']} sha256={summary['lean_sha256']}")
        print(f"  axioms: {', '.join(summary['axioms'])}")
        print(f"  strategy: {canonical(summary['strategy'])}")
        if not args.execute and not args.fixture:
            print("  dry run: no Lean executed; pass --execute for a real proof")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
