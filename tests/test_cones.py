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
NETLIST_N4 = (ROOT / "examples" / "prim_arbiter_wide" / "data" /
              "prim_arbiter_ppc_n4_edp1_dw8.json")
sys.path.insert(0, str(ROOT / "cli"))

from rtllink.cones import Cone, MANUAL_CONES, cone_inventory  # noqa: E402

SHA8 = "5e2e8d482a1858b9c65e0e1ad8bbd9b79bdfd7e7a42df7ce2c434970c349fafa"

# Pinned helper boundary and lemma ids (kept literal so a drift is caught).
HELPER_WORD = "gen_normal_case.arb_req"
HELPER_ATOMS = tuple(("arb_req", i) for i in range(8))
LEMMAS = {
    "mask_next": "n8_arb_req_mask_top",
    "gnt_o": "n8_arb_winner_onehot0",
    "idx_gnt": "n8_arb_winner_idx_gnt",
    "backpressure": "n8_arb_req_idx_lock",
}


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
            "stage_atoms": [list(atom) for atom in cone["stage_atoms"]],
            "link_atoms": [list(atom) for atom in cone["link_atoms"]],
            "stage_cases": cone["stage_cases"],
            "helper_lemma": cone["helper_lemma"],
            "n_roots": len(cone["roots"]),
        }
        for cone in result["cones"]
    }


def frozen_files() -> dict:
    """Hash generated Lean / examples: the byte-frozen emitter contract.

    ``emit_lean.py`` and ``docs/DESIGN.md`` became living (additive-only)
    files in the issue #2 final PR: the port classification helpers and a
    short doc note.  The generated text itself stays frozen and is checked
    directly by ``tests.test_control_data.EmitterFreezeTests``.
    """
    paths: list[Path] = []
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

    def test_legacy_constructor_gets_additive_fields(self):
        cone = Cone("raw", "output", (("const", 0),),
                    (("req", 0), ("ready",)), frozenset(), 1)
        self.assertEqual(cone.stage_atoms, cone.atoms)
        self.assertEqual(cone.stage_cases, cone.cases)
        self.assertEqual(cone.link_atoms, ())
        self.assertIsNone(cone.helper_lemma)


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
        for path, key in ((NETLIST, "n8_edp0_dw32"),
                          (NETLIST_N4, "n4_edp1_dw8")):
            with self.subTest(key=key):
                first = cone_inventory(path, key=key)
                second = cone_inventory(path, key=key)
                self.assertEqual(first, second)
                self.assertEqual(json.dumps(first, sort_keys=True),
                                 json.dumps(second, sort_keys=True))


class HelperBoundaryTests(unittest.TestCase):
    def test_helper_boundary_is_8bit_word(self):
        result = cone_inventory(NETLIST)
        self.assertEqual(result["helper_word"], HELPER_WORD)
        self.assertEqual(result["helper_width"], 8)
        cones = by_name(result)
        for name, lemma in LEMMAS.items():
            with self.subTest(cone=name):
                cone = cones[name]
                self.assertEqual(cone["stage_atoms"], HELPER_ATOMS)
                self.assertEqual(cone["stage_cases"], 256)
                self.assertEqual(cone["helper_lemma"], lemma)

    def test_link_atoms_are_not_hidden_in_helper(self):
        cones = by_name(cone_inventory(NETLIST))
        mask_link = ({("mask", i) for i in range(8)} |
                     {("req", i) for i in range(8)} | {("ready",)})
        for name in ("mask_next", "backpressure"):
            with self.subTest(cone=name):
                self.assertEqual(set(cones[name]["link_atoms"]), mask_link)
        for name in ("gnt_o", "idx_gnt"):
            with self.subTest(cone=name):
                self.assertEqual(cones[name]["link_atoms"], (("ready",),))
        for name in LEMMAS:
            cone = cones[name]
            raw = set(cone["atoms"])
            stage = set(cone["stage_atoms"])
            link = set(cone["link_atoms"])
            const = {atom for atom in raw if atom[0] == "const"}
            with self.subTest(cone=name):
                self.assertFalse(stage & raw)       # helper kind is separate
                self.assertTrue(link <= raw)       # link atoms are not erased
                self.assertFalse(stage & link)
                self.assertFalse(stage & const)
                self.assertFalse(link & const)
                self.assertEqual(len(stage | link | const),
                                 len(stage) + len(link) + len(const))

    def test_raw_fields_unchanged(self):
        cones = by_name(cone_inventory(NETLIST))
        for name in LEMMAS:
            with self.subTest(cone=name):
                self.assertEqual(cones[name]["atom_width"], 17)
                self.assertEqual(cones[name]["cases"], 1 << 17)
                self.assertFalse(any(atom[0] == "arb_req"
                                     for atom in cones[name]["atoms"]))
                self.assertEqual(len(cones[name]["roots"]),
                                 {"mask_next": 8, "gnt_o": 8,
                                  "idx_gnt": 11, "backpressure": 11}[name])

    def test_n4_backward_compatible(self):
        result = cone_inventory(NETLIST_N4, key="n4_edp1_dw8")
        self.assertIsNone(result["helper_word"])
        self.assertIsNone(result["helper_width"])
        expected = {
            "mask_next": (9, 512), "gnt_o": (9, 512),
            "idx_gnt": (9, 512), "backpressure": (9, 512),
            "idx_o": (8, 256), "valid_o": (4, 16), "data_o": (12, 4096),
        }
        cones = by_name(result)
        self.assertEqual(set(cones), set(expected))
        for name, (width, cases) in expected.items():
            with self.subTest(cone=name):
                cone = cones[name]
                self.assertEqual(cone["atom_width"], width)
                self.assertEqual(cone["cases"], cases)
                self.assertEqual(cone["stage_atoms"], cone["atoms"])
                self.assertEqual(cone["stage_cases"], cases)
                self.assertEqual(cone["link_atoms"], ())
                self.assertIsNone(cone["helper_lemma"])
                self.assertFalse(any(atom[0] == "arb_req"
                                     for atom in cone["atoms"]))


class HelperLemmaTests(unittest.TestCase):
    def test_pinned_lemma_ids_exist_in_lean_helpers(self):
        """The four Python pins must name real declarations in the Lean helpers."""
        helpers = (ROOT / "lean" / "RTLLink" / "Spec" /
                   "PrimArbiterPpcN8Helpers.lean").read_text()
        for lemma in LEMMAS.values():
            with self.subTest(lemma=lemma):
                self.assertIn(f"theorem {lemma} ", helpers)
        # Both Mask and Backpressure links now apply their helper instead of
        # cone_eq.  The Backpressure link rewrites the generated `index` via
        # the definition-only bridge in Helpers, then applies the full helper.
        mask_link = (ROOT / "lean" / "RTLLink" / "Spec" /
                     "PrimArbiterPpcN8MaskLink.lean").read_text()
        self.assertNotIn("cone_eq", mask_link)
        self.assertIn("n8_arb_req_mask_top", mask_link)
        bp_link = (ROOT / "lean" / "RTLLink" / "Spec" /
                   "PrimArbiterPpcN8BackpressureLink.lean").read_text()
        self.assertNotIn("cone_eq", bp_link)
        self.assertIn("n8_gen_index_eq_helper", bp_link)
        self.assertIn("n8_arb_req_idx_lock_full", bp_link)
        # 256 (helper word) / 2^16 (bridge) / 2^17 (old link) are spelled out
        # in the Helpers header so the three case counts are not conflated.
        self.assertIn("2^16", helpers)
        self.assertIn("2^17", helpers)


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
        self.assertEqual(result["helper_word"], HELPER_WORD)
        self.assertEqual(result["helper_width"], 8)

    def test_json_cli_both_keys(self):
        for path, key, word, width in (
            (NETLIST, "n8_edp0_dw32", HELPER_WORD, 8),
            (NETLIST_N4, "n4_edp1_dw8", None, None),
        ):
            with self.subTest(key=key):
                proc = subprocess.run(
                    [sys.executable, "-m", "rtllink.cones", "--json",
                     str(path), "--key", key],
                    cwd=ROOT, capture_output=True, text=True, timeout=60,
                    env={**os.environ, "PYTHONPATH": str(ROOT / "cli")},
                )
                self.assertEqual(proc.returncode, 0, proc.stderr[-800:])
                result = json.loads(proc.stdout)
                self.assertEqual(result["helper_word"], word)
                self.assertEqual(result["helper_width"], width)
                self.assertEqual(summaries(result),
                                 summaries(cone_inventory(path, key=key)))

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
