#!/usr/bin/env python3
"""Opt-in PoC for issue #156 Task 5: module-boundary / COI inventory.

This script is standalone and opt-in.  It is never called by the default
``check`` / ``gen`` / ``signoff`` paths, writes no repository file, and only
reads or (with ``--image`` omitted) inspects an in-memory synthetic hierarchy.
It does **not** emit Lean, start Lean, or claim equivalence: it reports the
structural module graph, instance ports, and per-output cone boundaries of a
hierarchy-preserving Yosys JSON image (ports, local registers and child
instance outputs are boundary stops).

With ``--yosys PATH`` it additionally runs a small Yosys experiment in a
temporary directory on the repository's **adapted shimA** ``prim_arbiter_ppc``
RTL under ``examples/prim_arbiter_wide/rtl`` (patch + vbits stub, as pinned in
``examples/prim_arbiter_wide/contract.json``; this is not unmodified upstream
RTL): hierarchy-preserving write_json, selected-module extraction, and a
flatten round-trip census.  The result is a measurement record for that
adapted image's hierarchy/selected/flatten behaviour only, not a proof and not
a claim about unmodified upstream RTL or semantic equivalence.
"""

from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ARB_RTL = ROOT / "examples" / "prim_arbiter_wide" / "rtl"
ASSERT_INC = ROOT / "external" / "opentitan" / "upstream" / "hw" / "ip" / "prim" / "rtl"

STATE_TYPES = ("$dff", "$adff", "$sdff", "$dffe", "$adffe", "$sdffe", "$aldff")
BOUNDARY_PREFIX = "boundary:"


def _producers(module: dict) -> dict:
    """Bit -> (kind, owner, port, index), rejecting multi-drives."""
    produced: dict = {}

    def put(bit, value):
        if isinstance(bit, str):
            return
        if bit in produced:
            raise ValueError(f"multi-driven net bit {bit}")
        produced[bit] = value

    for port, entry in sorted(module.get("ports", {}).items()):
        if entry.get("direction") != "input":
            continue
        for index, bit in enumerate(entry.get("bits", [])):
            put(bit, ("input", port, port, index))
    for name, cell in sorted(module.get("cells", {}).items()):
        ctype = cell.get("type", "")
        conns = cell.get("connections", {})
        dirs = cell.get("port_directions", {})
        # Yosys standard cells have Y/Q outputs; submodule instances use named
        # ports whose directions are recorded in port_directions.
        outputs = [p for p, d in dirs.items() if d == "output"]
        if not outputs:
            outputs = [p for p in ("Y", "Q") if p in conns]
        if ctype in STATE_TYPES:
            for index, bit in enumerate(conns.get("Q", [])):
                put(bit, ("state", name, "Q", index))
            continue
        for port in outputs:
            for index, bit in enumerate(conns.get(port, [])):
                kind = ("instance"
                        if (not ctype.startswith("$")
                            or ctype.startswith("$paramod"))
                        else "cell")
                put(bit, (kind, name, port, index))
    return produced


def _cone(module: dict, producers: dict, roots: list) -> dict:
    """Walk local cells from *roots*; stop at inputs, state and instance outputs."""
    seen_bits: set = set()
    seen_cells: set = set()
    boundaries: set = set()
    states: set = set()
    stack = [b for b in roots if not isinstance(b, str)]
    while stack:
        bit = stack.pop()
        if bit in seen_bits:
            continue
        seen_bits.add(bit)
        prod = producers.get(bit)
        if prod is None:
            raise ValueError(f"undriven net bit {bit}")
        kind, owner, port, index = prod
        if kind == "input":
            boundaries.add(f"in:{port}[{index}]")
            continue
        if kind == "state":
            states.add(f"reg:{owner}[{index}]")
            continue
        if kind == "instance":
            boundaries.add(f"inst:{owner}.{port}[{index}]")
            continue
        seen_cells.add(owner)
        cell = module["cells"][owner]
        dirs = cell.get("port_directions", {})
        for p, bits in cell.get("connections", {}).items():
            if dirs.get(p) == "output" or (not dirs and p in ("Y", "Q")):
                continue
            stack.extend(b for b in bits if not isinstance(b, str))
    return {
        "boundary_atoms": len(boundaries),
        "state_atoms": len(states),
        "cells": len(seen_cells),
        "boundary": sorted(boundaries),
    }


def analyze(document: dict, top: str | None = None) -> dict:
    """Structural module graph and boundary-stopped output COI inventory."""
    modules = document.get("modules")
    if not isinstance(modules, dict) or not modules:
        raise ValueError("not a Yosys JSON with modules")
    if top is None:
        if len(modules) == 1:
            top = next(iter(modules))
        else:
            marked = []
            for n, m in modules.items():
                value = str(m.get("attributes", {}).get("top", "0")).strip()
                truthy = value.endswith("1") if set(value) <= {"0", "1"} else value not in ("", "0")
                if truthy:
                    marked.append(n)
            top = marked[0] if len(marked) == 1 else None
    report = {"modules": {}, "instances": []}
    for name in sorted(modules):
        module = modules[name]
        cells = module.get("cells", {})
        census: dict[str, int] = {}
        instances = []
        state_cells = []
        for cell_name, cell in sorted(cells.items()):
            ctype = cell.get("type", "")
            census[ctype] = census.get(ctype, 0) + 1
            if ctype in modules or ctype.startswith("$paramod"):
                instances.append({
                    "instance": cell_name,
                    "type": ctype,
                    "resolved": ctype in modules,
                    "ports": {p: len(bits) for p, bits in
                              sorted(cell.get("connections", {}).items())},
                })
                report["instances"].append(
                    {"parent": name, "instance": cell_name, "type": ctype,
                     "resolved": ctype in modules})
            elif ctype in STATE_TYPES:
                state_cells.append(cell_name)
        producers = _producers(module)
        output_rows = []
        for port, entry in sorted(module.get("ports", {}).items()):
            if entry.get("direction") != "output":
                continue
            bits = entry.get("bits", [])
            cone = _cone(module, producers, bits)
            width = len(bits)
            if width and cone["boundary"]:
                # Word-level summary; per-bit max gives the widest single cone.
                max_bit = max(
                    _cone(module, producers, [bit])["boundary_atoms"]
                    for bit in bits if not isinstance(bit, str))
            else:
                max_bit = 0
            output_rows.append({
                "port": port,
                "width": width,
                "boundary_atoms": cone["boundary_atoms"],
                "max_bit_boundary_atoms": max_bit,
                "cells": cone["cells"],
                "boundary": cone["boundary"][:32],
            })
        report["modules"][name] = {
            "cells": len(cells),
            "leaf_cells": sum(1 for c in cells.values()
                              if c.get("type") not in modules),
            "state_cells": len(state_cells),
            "census": dict(sorted(census.items())),
            "ports": {p: {"direction": e.get("direction"),
                          "width": len(e.get("bits", []))}
                      for p, e in sorted(module.get("ports", {}).items())},
            "instances": instances,
            "output_cones": output_rows,
        }
    report["top"] = top
    report["module_graph"] = {
        name: sorted({i["type"] for i in info["instances"]})
        for name, info in report["modules"].items()
        if info["instances"]
    }
    return report


def demo_document() -> dict:
    """A small two-module hierarchy for a Yosys-free smoke run."""
    child = {
        "ports": {"clk": {"direction": "input", "bits": [0]},
                  "inc": {"direction": "input", "bits": [1]},
                  "q": {"direction": "output", "bits": [2]}},
        "cells": {
            "u_xor": {"type": "$xor", "port_directions": {"A": "input", "B": "input", "Y": "output"},
                      "connections": {"A": [2], "B": [1], "Y": [3]}},
            "u_ff": {"type": "$dff", "port_directions": {"CLK": "input", "D": "input", "Q": "output"},
                     "connections": {"CLK": [0], "D": [3], "Q": [2]}},
        },
        "netnames": {},
    }
    top = {
        "attributes": {"top": "00000000000000000000000000000001"},
        "ports": {"clk": {"direction": "input", "bits": [0]},
                  "inc": {"direction": "input", "bits": [1]},
                  "y": {"direction": "output", "bits": [4]}},
        "cells": {
            "u_child": {"type": "child", "port_directions": {
                "clk": "input", "inc": "input", "q": "output"},
                "connections": {"clk": [0], "inc": [1], "q": [3]}},
            "u_and": {"type": "$and", "port_directions": {"A": "input", "B": "input", "Y": "output"},
                      "connections": {"A": [3], "B": [1], "Y": [4]}},
        },
        "netnames": {},
    }
    return {"creator": "issue156_ag_poc demo", "modules": {"child": child, "top": top}}


def yosys_experiment(yosys: str) -> dict:
    """Run the opt-in hierarchy / selected / flatten round-trip measurement."""
    if shutil.which(yosys) is None and not Path(yosys).is_file():
        raise ValueError(f"yosys not found: {yosys}")
    with tempfile.TemporaryDirectory(prefix="rtllink-ag156-") as tmp:
        work = Path(tmp)
        hjson = work / "hier.json"
        flat = work / "flat.json"
        selected = work / "selected.json"
        base = (
            f"read_verilog -sv -I {ASSERT_INC} -I {ARB_RTL} "
            f"{ARB_RTL / 'prim_util_pkg.sv'} "
            f"{ARB_RTL / 'prim_leading_one_ppc.sv'} "
            f"{ARB_RTL / 'prim_arbiter_ppc.sv'}; "
            "chparam -set N 8 -set EnDataPort 0 -set DW 32 prim_arbiter_ppc; "
            "hierarchy -check -top prim_arbiter_ppc; proc; opt_clean; "
        )
        script = (
            base + f"write_json {hjson}; "
            f"flatten; delete t:$scopeinfo; opt_clean; write_json {flat}"
        )
        proc = subprocess.run([yosys, "-q", "-p", script], cwd=work,
                              capture_output=True, text=True, timeout=120)
        if proc.returncode != 0:
            raise RuntimeError((proc.stderr or proc.stdout).strip()[:500])
        proc2 = subprocess.run(
            [yosys, "-q", "-p",
             f"read_json {hjson}; select prim_arbiter_ppc; "
             f"write_json -selected {selected}"],
            cwd=work, capture_output=True, text=True, timeout=120)
        if proc2.returncode != 0:
            raise RuntimeError((proc2.stderr or proc2.stdout).strip()[:500])
        hier = json.loads(hjson.read_text(encoding="utf-8"))
        flat_doc = json.loads(flat.read_text(encoding="utf-8"))
        sel_doc = json.loads(selected.read_text(encoding="utf-8"))
        ver = subprocess.run([yosys, "-V"], capture_output=True, text=True,
                             timeout=30).stdout.strip().splitlines()
        return {
            "yosys": ver[0] if ver else "unknown",
            "hierarchy_modules": {
                name: len(mod.get("cells", {}))
                for name, mod in sorted(hier["modules"].items())
            },
            "hierarchy_leaf_cells": sum(
                1 for mod in hier["modules"].values()
                for cell in mod.get("cells", {}).values()
                if cell.get("type") not in hier["modules"]
            ),
            "flat_modules": sorted(flat_doc["modules"]),
            "flat_cells": sum(len(mod.get("cells", {}))
                              for mod in flat_doc["modules"].values()),
            "selected_modules": sorted(sel_doc["modules"]),
            "selected_cells": sum(len(mod.get("cells", {}))
                                  for mod in sel_doc["modules"].values()),
            "hierarchy_analysis": analyze(hier, top="prim_arbiter_ppc"),
        }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--image", type=Path,
                        help="hierarchy-preserving Yosys JSON (default: demo)")
    parser.add_argument("--module", help="expected top module name")
    parser.add_argument("--yosys", help="optional Yosys binary for the measurement")
    args = parser.parse_args(argv)
    try:
        if args.image:
            document = json.loads(args.image.read_text(encoding="utf-8"))
        else:
            document = demo_document()
        result = {"analysis": analyze(document, top=args.module)}
        if args.yosys:
            result["yosys_experiment"] = yosys_experiment(args.yosys)
        json.dump(result, sys.stdout, sort_keys=True, separators=(",", ":"))
        sys.stdout.write("\n")
    except Exception as exc:
        print(f"issue156_ag_poc: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
