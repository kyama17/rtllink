"""M2 regression tests for the Stateful X check and VCD output."""

from __future__ import annotations

import os
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples" / "skid_buffer_x"
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import yosys as yosys_mod  # noqa: E402
from rtllink.config import load_config  # noqa: E402

CFG = {
    "repo_root": ROOT,
    "example_dir": EXAMPLE,
    "netlist": EXAMPLE / "data" / "skid_dw1.json",
    "contract": EXAMPLE / "contract.json",
    "vacuity": EXAMPLE / "audit" / "vacuity.lean",
    "mutants_dir": EXAMPLE / "audit" / "mutants",
    "spec": EXAMPLE / "Spec.lean",
    "model": ROOT / "lean/RTLLink/XVal.lean",
    "link": EXAMPLE / "Spec.lean",
    "name": "skid_buffer_x",
    "top": "skid_buffer",
    "emit_vcd": True,
    "xcheck_enabled": True,
    "vcd": EXAMPLE / "xcheck_counterexample.vcd",
}


class ConfigTests(unittest.TestCase):
    def test_load(self):
        cfg = load_config(EXAMPLE / "design.toml")
        self.assertEqual(cfg.name, "skid_buffer_x")
        self.assertTrue(cfg.xcheck_enabled)
        self.assertTrue(cfg.emit_vcd)
        self.assertEqual(cfg.netlist_sha256,
                         "71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d")


class InventoryTests(unittest.TestCase):
    def test_inventory(self):
        from rtllink.ir import inventory
        result = inventory(CFG["netlist"], module="skid_buffer_x")
        self.assertTrue(result["ok"])
        self.assertEqual(result["cells"], 32)
        self.assertEqual(result["unsupported"], [])
        self.assertEqual(result["undriven"], [])
        self.assertEqual(len(result["state_regs"]), 4)


class XCheckTests(unittest.TestCase):
    def test_xcheck_and_vcd(self):
        from rtllink.xcheck import run
        result = run(CFG)
        self.assertTrue(result["pass"], result.get("failures", [])[:3])
        self.assertGreater(result["checks"], 100)
        vcd = Path(result["vcd"])
        self.assertTrue(vcd.is_file())
        text = vcd.read_text()
        self.assertIn("$timescale", text)
        self.assertIn("$dumpvars", text)
        self.assertIn("det_top", text)
        self.assertIn("#30", text)

    def test_sabotage_is_detected(self):
        from rtllink.xcheck import run
        result = run(CFG, sabotage=True)
        self.assertFalse(result["pass"])
        self.assertGreater(len(result["failures"]), 0)

    def test_crosscheck_delegates(self):
        from rtllink.crosscheck import run
        result = run(CFG)
        self.assertTrue(result["pass"])
        self.assertGreater(result["checks"], 100)
        self.assertEqual(result["script"], "xcheck/stateful-x-detector")


class AuditTests(unittest.TestCase):
    def test_vacuity_and_mutants(self):
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        vacuity = subprocess.run(
            ["lake", "env", "lean", str(CFG["vacuity"])], cwd=ROOT,
            capture_output=True, text=True, timeout=300,
        )
        self.assertEqual(vacuity.returncode, 0, vacuity.stderr[-800:])
        mutants = sorted(CFG["mutants_dir"].glob("*.lean"))
        self.assertGreaterEqual(len(mutants), 3)
        for mutant in mutants:
            proc = subprocess.run(
                ["lake", "env", "lean", str(mutant)], cwd=ROOT,
                capture_output=True, text=True, timeout=300,
            )
            self.assertNotEqual(proc.returncode, 0, f"mutant survived: {mutant.name}")


class CheckTests(unittest.TestCase):
    def test_cli_check_exit_zero(self):
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        proc = subprocess.run(
            [sys.executable, str(ROOT / "rtllink"), "check", str(EXAMPLE / "design.toml")],
            cwd=ROOT, env={**os.environ, "PYTHONPATH": str(ROOT / "cli")},
            capture_output=True, text=True, timeout=1200,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout[-1500:] + proc.stderr[-1500:])


if __name__ == "__main__":
    unittest.main()
