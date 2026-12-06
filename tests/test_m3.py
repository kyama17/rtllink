"""M3 regression tests: wide BitVec images, delayed cone reduction, bv_decide."""

from __future__ import annotations

import os
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples" / "prim_arbiter_wide"
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import yosys as yosys_mod  # noqa: E402
from rtllink.config import load_config  # noqa: E402

SHA4 = "8326c31769f6980f6667a74acd0c55c53dde44dc0c1342d9e04856b3d1d654f7"
SHA8 = "5e2e8d482a1858b9c65e0e1ad8bbd9b79bdfd7e7a42df7ce2c434970c349fafa"


def cfg_for() -> dict:
    return {
        "repo_root": ROOT,
        "example_dir": EXAMPLE,
        "netlist": EXAMPLE / "data" / "prim_arbiter_ppc_n4_edp1_dw8.json",
        "contract": EXAMPLE / "contract.json",
        "vacuity": EXAMPLE / "audit" / "vacuity.lean",
        "mutants_dir": EXAMPLE / "audit" / "mutants",
        "spec": EXAMPLE / "Spec.lean",
        "model": ROOT / "lean/RTLLink/Spec/Gen/PrimArbiterPpcN4Edp1Dw8.lean",
        "link": EXAMPLE / "Spec.lean",
        "name": "prim_arbiter_wide",
        "top": "prim_arbiter_ppc",
        "backend": "bv_decide",
        "params": {"N": 4, "EnDataPort": 1, "DW": 8},
        "xcheck_enabled": False,
    }


class ConfigTests(unittest.TestCase):
    def test_load(self):
        cfg = load_config(EXAMPLE / "design.toml")
        self.assertEqual(cfg.name, "prim_arbiter_wide")
        self.assertEqual(cfg.backend, "bv_decide")
        self.assertEqual(cfg.params, {"N": 4, "EnDataPort": 1, "DW": 8})
        self.assertEqual(cfg.netlist_sha256, SHA4)
        self.assertEqual(cfg.module_dict()["backend"], "bv_decide")


class InventoryTests(unittest.TestCase):
    def test_both_images(self):
        from rtllink.ir import inventory
        for filename, sha, cells in (
            ("prim_arbiter_ppc_n4_edp1_dw8.json", SHA4, 22),
            ("prim_arbiter_ppc_n8_edp0_dw32.json", SHA8, 26),
        ):
            with self.subTest(filename=filename):
                result = inventory(EXAMPLE / "data" / filename, module="prim_arbiter_wide")
                self.assertTrue(result["ok"], result.get("message"))
                self.assertEqual(result["sha256"], sha)
                self.assertEqual(result["cells"], cells)
                self.assertEqual(result["unsupported"], [])


class EmitterTests(unittest.TestCase):
    def test_emission_byte_stable(self):
        from rtllink.emit_lean import emit_ppc_wide
        for filename, params, model in (
            ("prim_arbiter_ppc_n4_edp1_dw8.json",
             {"N": 4, "EnDataPort": 1, "DW": 8}, "PrimArbiterPpcN4Edp1Dw8.lean"),
            ("prim_arbiter_ppc_n8_edp0_dw32.json",
             {"N": 8, "EnDataPort": 0}, "PrimArbiterPpcN8Edp0.lean"),
        ):
            with self.subTest(filename=filename):
                out = ROOT / "lean/RTLLink/Spec/Gen" / model
                result = emit_ppc_wide(EXAMPLE / "data" / filename, out,
                                       check=True, params=params)
                self.assertTrue(result["ok"])


class CrosscheckTests(unittest.TestCase):
    def test_crosscheck(self):
        from rtllink.crosscheck import run
        result = run(cfg_for())
        self.assertTrue(result["pass"], result.get("failures", [])[:3])
        self.assertGreater(result["checks"], 100)


class AuditTests(unittest.TestCase):
    def test_bv_decide_is_allowed_for_this_backend(self):
        from rtllink.audit import scan_axioms
        ok = scan_axioms(cfg_for())
        self.assertTrue(ok["ok"])
        self.assertTrue(ok["bv_decide_allowed"])

    def test_bv_decide_not_allowed_for_decide_backend(self):
        from rtllink.audit import scan_axioms
        cfg = cfg_for()
        cfg["backend"] = "decide"
        result = scan_axioms(cfg)
        self.assertFalse(result["bv_decide_allowed"])

    def test_vacuity_and_mutants(self):
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        vacuity = subprocess.run(
            ["lake", "env", "lean", str(EXAMPLE / "audit/vacuity.lean")],
            cwd=ROOT, capture_output=True, text=True, timeout=600,
        )
        self.assertEqual(vacuity.returncode, 0, vacuity.stderr[-800:])
        for mutant in sorted((EXAMPLE / "audit/mutants").glob("*.lean")):
            proc = subprocess.run(
                ["lake", "env", "lean", str(mutant)], cwd=ROOT,
                capture_output=True, text=True, timeout=600,
            )
            self.assertNotEqual(proc.returncode, 0, f"mutant survived: {mutant.name}")


class CheckTests(unittest.TestCase):
    def test_cli_check_exit_zero(self):
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        proc = subprocess.run(
            [sys.executable, str(ROOT / "rtllink"), "check", str(EXAMPLE / "design.toml")],
            cwd=ROOT, env={**os.environ, "PYTHONPATH": str(ROOT / "cli")},
            capture_output=True, text=True, timeout=1800,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout[-1500:] + proc.stderr[-1500:])


if __name__ == "__main__":
    unittest.main()
