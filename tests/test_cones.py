"""PR1 tests: pure-Python cone inventory for the pinned N8 image.

Only the new inventory module is exercised.  The emitter, its generated Lean,
the examples and design.toml must be byte-identical before and after.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NETLIST = (ROOT / "examples" / "prim_arbiter_wide" / "data" /
           "prim_arbiter_ppc_n8_edp0_dw32.json")
sys.path.insert(0, str(ROOT / "cli"))

from rtllink.cones import Cone, MANUAL_CONES, cone_inventory  # noqa: E402

SHA8 = "5e2e8d482a1858b9c65e0e1ad8bbd9b79bdfd7e7a42df7ce2c434970c349fafa"


def by_name(result: dict) -> dict:
    return {cone["name"]: cone for cone in result["cones"]}


def summaries(result: dict) -> dict:
    """Comparable small view (JSON turns tuples into lists, roots are huge)."""
    return {
        cone["name"]: {
            "kind": cone["kind"],
            "width": cone["width"],
            "atoms": [list(atom) for atom in cone["atoms"]],
            "cells": list(cone["cells"]),
            "atom_width": cone["atom_width"],
            "cases": cone["cases"],
            "n_roots": len(cone["roots"]),
        }
        for cone in result["cones"]
    }


def frozen_files() -> dict:
    """Hash every existing emitter/example/Lean file that must not change."""
    paths = [ROOT / "cli" / "rtllink" / "emit_lean.py",
             ROOT / "docs" / "DESIGN.md"]
    for folder in ("lean", "examples"):
        paths.extend(p for p in (ROOT / folder).rglob("*") if p.is_file())
    return {
        str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(set(paths))
    }


class ConeDataclassTests(unittest.TestCase):
    def test_cone_fields_and_case_count(self):
        cone = Cone("mask_next", "reg", (("const", 0),),
                    (("mask", 0), ("req", 0), ("ready",)),
                    frozenset({"cell"}), 8)
        self.assertEqual(cone.atom_width, 3)
        self.assertEqual(cone.cases, 8)
        self.assertEqual(cone.cells, frozenset({"cell"}))


class InventoryTests(unittest.TestCase):
    def test_four_manual_cones_detected(self):
        result = cone_inventory(NETLIST)
        self.assertEqual(result["sha256"], SHA8)
        self.assertEqual(result["n"], 8)
        self.assertEqual(result["cells"], 26)
        self.assertEqual(result["manual_cones"], MANUAL_CONES)
        cones = by_name(result)
        for manual, name in MANUAL_CONES.items():
            with self.subTest(manual=manual, cone=name):
                self.assertIn(name, cones)
        self.assertEqual(cones["mask_next"]["kind"], "reg")
        self.assertEqual(cones["mask_next"]["width"], 8)
        self.assertEqual(cones["gnt_o"]["width"], 8)
        self.assertEqual(cones["idx_gnt"]["width"], 8)
        self.assertEqual(cones["backpressure"]["width"], 3)
        for name in MANUAL_CONES.values():
            self.assertEqual(cones[name]["atom_width"], 17)
            self.assertEqual(cones[name]["cases"], 1 << 17)

    def test_mask_cone_atoms_and_cells(self):
        cone = by_name(cone_inventory(NETLIST))["mask_next"]
        nonconst = [atom for atom in cone["atoms"] if atom[0] != "const"]
        expected = {("mask", i) for i in range(8)} | {
            ("req", i) for i in range(8)} | {("ready",)}
        self.assertEqual(set(nonconst), expected)
        self.assertEqual([atom for atom in cone["atoms"] if atom[0] == "const"],
                         [("const", 0)])
        self.assertEqual(len(cone["cells"]), 16)
        self.assertEqual(len(cone["roots"]), 8)

    def test_gnt_idx_and_backpressure_cells(self):
        cones = by_name(cone_inventory(NETLIST))
        for name, n_cells in (("gnt_o", 12), ("idx_gnt", 19),
                              ("backpressure", 24)):
            with self.subTest(cone=name):
                self.assertEqual(len(cones[name]["cells"]), n_cells)
                self.assertIn(("ready",), cones[name]["atoms"])
        # The idx cone itself is ready-free; backpressure composes it with
        # the register D cone, which is where `ready` enters.
        self.assertNotIn(("ready",), cones["idx_o"]["atoms"])
        self.assertEqual(cones["idx_o"]["atom_width"], 16)
        self.assertEqual(cones["idx_gnt"]["cells"],
                         tuple(sorted(set(cones["idx_o"]["cells"]) |
                                      set(cones["gnt_o"]["cells"]))))
        self.assertEqual(cones["backpressure"]["cells"],
                         tuple(sorted(set(cones["mask_next"]["cells"]) |
                                      set(cones["idx_o"]["cells"]))))
        self.assertEqual(cones["backpressure"]["roots"],
                         cones["mask_next"]["roots"] + cones["idx_o"]["roots"])

    def test_unused_output_cones(self):
        cones = by_name(cone_inventory(NETLIST))
        self.assertEqual(cones["data_o"]["atoms"], (("const", 1),))
        self.assertEqual(cones["data_o"]["cells"], ())
        self.assertEqual(set(cones["valid_o"]["atoms"]),
                         {("req", i) for i in range(8)})
        self.assertEqual(len(cones["valid_o"]["cells"]), 1)

    def test_reproducible(self):
        first = cone_inventory(NETLIST)
        second = cone_inventory(NETLIST)
        self.assertEqual(first, second)
        self.assertEqual(json.dumps(first, sort_keys=True),
                         json.dumps(second, sort_keys=True))


class CliTests(unittest.TestCase):
    def test_json_cli(self):
        proc = subprocess.run(
            [sys.executable, "-m", "rtllink.cones", "--json", str(NETLIST)],
            cwd=ROOT, capture_output=True, text=True, timeout=60,
            env={**os.environ, "PYTHONPATH": str(ROOT / "cli")},
        )
        self.assertEqual(proc.returncode, 0, proc.stderr[-800:])
        result = json.loads(proc.stdout)
        self.assertEqual(result["sha256"], SHA8)
        self.assertEqual(result["manual_cones"], MANUAL_CONES)
        self.assertEqual(summaries(result), summaries(cone_inventory(NETLIST)))

    def test_bad_path_refused(self):
        proc = subprocess.run(
            [sys.executable, "-m", "rtllink.cones", "--json", str(NETLIST) + ".missing"],
            cwd=ROOT, capture_output=True, text=True, timeout=60,
            env={**os.environ, "PYTHONPATH": str(ROOT / "cli")},
        )
        self.assertEqual(proc.returncode, 2)
        self.assertIn("rtllink.cones:", proc.stderr)


class NonInterferenceTests(unittest.TestCase):
    def test_emitter_paths_are_byte_frozen(self):
        before = frozen_files()
        cone_inventory(NETLIST)
        self.assertEqual(frozen_files(), before)


if __name__ == "__main__":
    unittest.main()
