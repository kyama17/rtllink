"""M0 regression tests (stdlib unittest, pytest-compatible).

Run with:  PYTHONPATH=cli python3 -m unittest discover -s tests -v
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
sys.path.insert(0, str(ROOT / "cli"))

from rtllink.config import load_config  # noqa: E402
from rtllink.report import StepResult, build_report, PASS, FAIL, SKIP  # noqa: E402
from rtllink import yosys as yosys_mod  # noqa: E402

SHA256 = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"
CFG = {
    "repo_root": ROOT,
    "example_dir": EXAMPLE,
    "netlist": EXAMPLE / "data" / "prim_fifo_d2_w8.json",
    "contract": EXAMPLE / "contract.json",
    "vacuity": EXAMPLE / "audit" / "vacuity.lean",
    "mutants_dir": EXAMPLE / "audit" / "mutants",
}


class ConfigTests(unittest.TestCase):
    def test_load_config(self):
        cfg = load_config(EXAMPLE / "design.toml")
        self.assertEqual(cfg.name, "prim_fifo_sync")
        self.assertEqual(cfg.top, "prim_fifo_sync")
        self.assertEqual(cfg.params["Depth"], 2)
        self.assertEqual(cfg.params["Width"], 8)
        self.assertEqual(cfg.netlist_sha256, SHA256)
        self.assertEqual(cfg.clock_ports, ["clk_i"])
        self.assertEqual(cfg.reset_port, "rst_ni")
        self.assertTrue(cfg.reset_active_low)
        self.assertEqual(cfg.root, ROOT)

    def test_pinned_image_sha(self):
        import hashlib
        digest = hashlib.sha256(CFG["netlist"].read_bytes()).hexdigest()
        self.assertEqual(digest, SHA256)


class InventoryTests(unittest.TestCase):
    def test_inventory_is_clean(self):
        from rtllink.ir import inventory
        result = inventory(CFG["netlist"], module="prim_fifo_sync")
        self.assertTrue(result["ok"], result)
        self.assertEqual(result["cells"], 49)
        self.assertEqual(result["sha256"], SHA256)
        self.assertEqual(result["unsupported"], [])
        self.assertEqual(result["undriven"], [])
        self.assertEqual(result["checked_assignments"], 128)
        self.assertEqual(result["cell_types"]["$adff"], 3)
        self.assertEqual(result["cell_types"]["$dff"], 1)
        self.assertEqual(len(result["state_regs"]), 4)

    def test_inventory_refuses_changed_census(self):
        from rtllink.emit_lean import Refusal
        from rtllink.ir import inventory
        import tempfile
        with tempfile.TemporaryDirectory(prefix="rtllink-") as tmp:
            bad = Path(tmp) / "bad.json"
            data = json.loads(CFG["netlist"].read_text())
            first = next(iter(data["modules"].values()))
            first["cells"]["__extra"] = {"type": "$not", "connections": {}}
            bad.write_text(json.dumps(data))
            with self.assertRaises(Refusal):
                inventory(bad)


class EmitterTests(unittest.TestCase):
    def test_emission_is_byte_stable(self):
        from rtllink.emit_lean import PrimFifoD2Image
        model = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimFifoD2.lean"
        if not model.exists():
            self.skipTest("Lean port not yet in place")
        image = PrimFifoD2Image(CFG["netlist"])
        self.assertEqual(image.text(), model.read_text(encoding="utf-8"))
        self.assertIn("namespace RTLLink.Spec.Gen.PrimFifoD2", image.text())
        self.assertNotIn("SilicaMine", image.text())


class CrosscheckTests(unittest.TestCase):
    def test_independent_crosscheck(self):
        from rtllink.crosscheck import run
        result = run(CFG)
        self.assertTrue(result["pass"], result.get("failures", [])[:5])
        self.assertGreater(result["checks"], 1000)


class AuditTests(unittest.TestCase):
    def test_lean_compiles_vacuity_and_kills_mutants(self):
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        vacuity = subprocess.run(
            ["lake", "env", "lean", str(CFG["vacuity"])], cwd=ROOT,
            capture_output=True, text=True, timeout=300,
        )
        self.assertEqual(vacuity.returncode, 0, vacuity.stderr[-1000:])
        mutants = sorted(CFG["mutants_dir"].glob("*.lean"))
        self.assertEqual(len(mutants), 5)
        for mutant in mutants:
            proc = subprocess.run(
                ["lake", "env", "lean", str(mutant)], cwd=ROOT,
                capture_output=True, text=True, timeout=300,
            )
            self.assertNotEqual(proc.returncode, 0, f"mutant survived: {mutant.name}")

    def test_audit_run(self):
        from rtllink.audit import run
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        result = run(CFG)
        self.assertTrue(result["pass"], json.dumps(result, ensure_ascii=False)[:800])
        self.assertEqual(result["mutants_killed"], 5)


class ReportTests(unittest.TestCase):
    def test_exit_code_contract(self):
        cfg = load_config(EXAMPLE / "design.toml")
        steps = [StepResult("a", PASS), StepResult("b", SKIP)]
        self.assertEqual(build_report(cfg, steps)["exit_code"], 0)
        steps.append(StepResult("c", FAIL))
        self.assertEqual(build_report(cfg, steps)["exit_code"], 1)

    def test_cli_check_exit_zero(self):
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        env = dict(os.environ)
        env["PYTHONPATH"] = str(ROOT / "cli")
        proc = subprocess.run(
            [sys.executable, str(ROOT / "rtllink"), "check", str(EXAMPLE / "design.toml")],
            cwd=ROOT, env=env, capture_output=True, text=True, timeout=900,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout[-2000:] + proc.stderr[-2000:])
        report = json.loads((EXAMPLE / "report.json").read_text())
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(report["summary"]["PASS"], 4)
        self.assertEqual(report["summary"]["SKIP"], 1)


if __name__ == "__main__":
    unittest.main()
