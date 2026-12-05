"""M1 regression tests for prim_arbiter_ppc and prim_fifo_async."""

from __future__ import annotations

import os
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import yosys as yosys_mod  # noqa: E402
from rtllink.config import load_config  # noqa: E402

EXAMPLES = ("prim_arbiter_ppc", "prim_fifo_async")
EXPECTED_CELLS = {"prim_arbiter_ppc": 18, "prim_fifo_async": 59}
EXPECTED_SHA = {
    "prim_arbiter_ppc": "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c",
    "prim_fifo_async": "290a762bae2606e2605c7f2bc39c7c5d3b1a7bb4ee048215b320dd9710025d08",
}


def cfg_for(name: str) -> dict:
    example = ROOT / "examples" / name
    return {
        "repo_root": ROOT,
        "example_dir": example,
        "netlist": example / "data" / (
            "prim_arbiter_ppc_n4_edp0.json" if name == "prim_arbiter_ppc"
            else "prim_fifo_async_d4_w8.json"
        ),
        "contract": example / "contract.json",
        "vacuity": example / "audit" / "vacuity.lean",
        "mutants_dir": example / "audit" / "mutants",
        "name": name,
        "top": name,
        "model": ROOT / "lean/RTLLink/Spec/Gen" / (
            "PrimArbiterPpcN4.lean" if name == "prim_arbiter_ppc"
            else "PrimFifoAsyncD4W8.lean"
        ),
    }


class ConfigTests(unittest.TestCase):
    def test_frontends_and_pins(self):
        for name in EXAMPLES:
            with self.subTest(name=name):
                cfg = load_config(ROOT / "examples" / name / "design.toml")
                self.assertEqual(cfg.name, name)
                self.assertEqual(cfg.frontend, "slang")
                self.assertEqual(cfg.netlist_sha256, EXPECTED_SHA[name])


class InventoryTests(unittest.TestCase):
    def test_inventory(self):
        from rtllink.ir import inventory
        for name in EXAMPLES:
            with self.subTest(name=name):
                cfg = cfg_for(name)
                result = inventory(cfg["netlist"], module=name)
                self.assertTrue(result["ok"], result.get("message"))
                self.assertEqual(result["cells"], EXPECTED_CELLS[name])
                self.assertEqual(result["sha256"], EXPECTED_SHA[name])
                self.assertEqual(result["unsupported"], [])


class CrosscheckTests(unittest.TestCase):
    def test_crosscheck(self):
        from rtllink.crosscheck import run
        for name in EXAMPLES:
            with self.subTest(name=name):
                result = run(cfg_for(name))
                self.assertTrue(result["pass"], result.get("failures", [])[:3])
                self.assertGreater(result["checks"], 100)


class EmitterTests(unittest.TestCase):
    def test_emission_byte_stable(self):
        from rtllink.emit_lean import emit_arbiter, emit_async, emit
        emitter = {"prim_arbiter_ppc": emit_arbiter, "prim_fifo_async": emit_async}
        for name in EXAMPLES:
            with self.subTest(name=name):
                cfg = cfg_for(name)
                result = emitter[name](cfg["netlist"], cfg["model"], check=True)
                self.assertTrue(result["ok"])

    def test_m0_emission_still_stable(self):
        from rtllink.emit_lean import emit
        cfg = load_config(ROOT / "examples/prim_fifo_sync/design.toml")
        self.assertTrue(emit(cfg.netlist_image, cfg.model, check=True)["ok"])


class CheckTests(unittest.TestCase):
    def test_cli_check_exit_zero(self):
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        for name in EXAMPLES:
            with self.subTest(name=name):
                design = ROOT / "examples" / name / "design.toml"
                proc = subprocess.run(
                    [sys.executable, str(ROOT / "rtllink"), "check", str(design)],
                    cwd=ROOT, env={**os.environ, "PYTHONPATH": str(ROOT / "cli")},
                    capture_output=True, text=True, timeout=1200,
                )
                self.assertEqual(proc.returncode, 0, proc.stdout[-1500:] + proc.stderr[-1500:])


if __name__ == "__main__":
    unittest.main()
