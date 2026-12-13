"""Issue #121 (P1): generic emitter must accept Yosys ``$reduce_bool``.

Yosys emits ``$reduce_bool`` for truth-value tests such as ``A != 0``.  Its
meaning is ``Y = (A != 0) = |A`` with ``A_SIGNED`` / ``Y_WIDTH`` handled exactly
as for ``$reduce_or``.  The emitter's shared acceptor and the *independent*
Python evaluator must agree, so this test checks both plus Lean typecheck /
crosscheck on the checked-in ``all_cells.json`` fixture.

Stdlib unittest only.  Lean-dependent checks use the same ``_lake_ready()``
guard as the other generic-emitter tests.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue121 -v
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import emit_generic  # noqa: E402
from rtllink import generic_xcheck  # noqa: E402
from rtllink.emit_lean import Refusal  # noqa: E402
from rtllink.ir import inventory  # noqa: E402
from tests.test_generic_emitter import (  # noqa: E402
    ALL_CELLS, MODULE, _lake_ready, cli, sandbox, sha256,
)


class ReduceBoolTests(unittest.TestCase):
    def test_accepted_as_reduce_or_and_lowered_to_truth_value(self):
        payload = json.loads(ALL_CELLS.read_text(encoding="utf-8"))
        cell = payload["modules"][MODULE]["cells"]["c_reduce_bool"]
        self.assertEqual(cell["type"], "$reduce_bool")
        self.assertEqual(int(cell["parameters"]["A_SIGNED"], 2), 0)
        self.assertEqual(int(cell["parameters"]["A_WIDTH"], 2), 2)
        self.assertEqual(int(cell["parameters"]["Y_WIDTH"], 2), 1)
        self.assertEqual(len(cell["connections"]["A"]), 2)
        self.assertEqual(len(cell["connections"]["Y"]), 1)

        self.assertIn("$reduce_bool", emit_generic.COMB_CELLS)
        self.assertIn("$reduce_bool", emit_generic.ACCEPTED_CELLS)
        self.assertIsNone(emit_generic.cell_width_problem(cell))

        im = emit_generic.GenericImage(ALL_CELLS, module=MODULE)
        self.assertEqual(im.census["$reduce_bool"], 1)
        bits = im.cell_bits("c_reduce_bool", frozenset())
        self.assertEqual(len(bits), 1)                  # Y_WIDTH = 1
        expr = im._cdefs["c_reduce_bool"][1]
        # The 2-bit A is folded with exactly one || (the `|A` truth value).
        # The 4-bit c_reduce_or uses three ||: the same reduce-or lowering.
        self.assertEqual(expr.count("||"), 1)
        # Force the (lazily lowered) 4-bit reduce_or too and compare shapes.
        im.cell_bits("c_reduce_or", frozenset())
        self.assertEqual(im._cdefs["c_reduce_or"][1].count("||"), 3)
        self.assertNotIn("toInt", expr)
        self.assertNotIn("toNat", expr)                 # A_SIGNED is irrelevant

    def test_inventory_agrees_with_gen(self):
        digest = sha256(ALL_CELLS)
        im = emit_generic.GenericImage(ALL_CELLS, module=MODULE)
        result = inventory(ALL_CELLS, module=MODULE, emitter="generic",
                           sha256=digest)
        self.assertTrue(result["ok"])
        self.assertEqual(result["unsupported"], [])
        self.assertEqual(result["cell_types"]["$reduce_bool"], 1)
        self.assertEqual(result["sha256"], im.sha256)
        self.assertEqual(result["cells"], len(im.cells))

    def test_unknown_cell_is_still_refused_by_both(self):
        payload = json.loads(ALL_CELLS.read_text(encoding="utf-8"))
        payload["modules"][MODULE]["cells"]["c_reduce_bool"]["type"] = "$foobar"
        with tempfile.TemporaryDirectory(prefix="rtllink-121-refuse-") as tmp:
            image = Path(tmp) / "unknown.json"
            image.write_text(json.dumps(payload), encoding="utf-8")
            with self.assertRaises(Refusal):
                emit_generic.GenericImage(image, module=MODULE)
            with self.assertRaises(Refusal):
                inventory(image, module=MODULE, emitter="generic",
                          sha256=sha256(image))
            design = sandbox(Path(tmp), image=image)
            proc = cli("gen", design / "design.toml", "--json")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertFalse((design / "gen/MyCtrl.lean").exists())

    def test_independent_evaluator_truth_table(self):
        net = generic_xcheck._Netlist(
            json.loads(ALL_CELLS.read_text(encoding="utf-8")), MODULE)
        inputs = {field: 0 for field, _, _ in net.inputs + net.abstract}
        state = {reg["field"]: 0 for reg in net.regs}
        # c_reduce_bool reads a_i[1:0] (bits 4, 5) and drives o_c_reduce_bool.
        for a, want in ((0, 0), (1, 1), (2, 1), (3, 1)):
            with self.subTest(a=a):
                inputs["a_i"] = a
                out = net.evaluate(state, inputs)["out"]
                self.assertEqual(out["o_c_reduce_bool"], want)

    def test_gen_check_typecheck_and_crosscheck(self):
        if not _lake_ready():
            self.skipTest("lake env lean unavailable")
        with tempfile.TemporaryDirectory(prefix="rtllink-121-e2e-") as tmp:
            design = sandbox(Path(tmp), image=ALL_CELLS, extra="vectors = 8")
            self.assertEqual(cli("gen", design / "design.toml").returncode, 0)
            self.assertEqual(
                cli("gen", design / "design.toml", "--check").returncode, 0)
            text = (design / "gen/MyCtrl.lean").read_text(encoding="utf-8")
            self.assertIn("c_reduce_bool", text)

            env = dict(os.environ, LAKE_JOBS="1")
            elan = str(Path.home() / ".elan" / "bin")
            if elan not in env.get("PATH", ""):
                env["PATH"] = f"{elan}:{env.get('PATH', '')}"
            proc = subprocess.run(
                ["lake", "env", "lean", str(design / "gen/MyCtrl.lean")],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=600)
            self.assertEqual(proc.returncode, 0, proc.stderr[-1000:])

            proc = cli("crosscheck", design / "design.toml", "--json",
                       timeout=900)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            result = json.loads(proc.stdout)
            self.assertTrue(result["pass"], result.get("failures"))

    def test_all_cells_and_existing_examples_regression(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-121-regress-") as tmp:
            design = sandbox(Path(tmp), image=ALL_CELLS, extra="vectors = 8")
            gen = cli("gen", design / "design.toml")
            self.assertEqual(gen.returncode, 0, gen.stdout + gen.stderr)
            check = cli("gen", design / "design.toml", "--check")
            self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
            text = (design / "gen/MyCtrl.lean").read_text(encoding="utf-8")
            self.assertIn("c_reduce_bool", text)
            result = inventory(ALL_CELLS, module=MODULE, emitter="generic",
                               sha256=sha256(ALL_CELLS))
            self.assertTrue(result["ok"])
            self.assertEqual(result["unsupported"], [])
            self.assertEqual(result["cell_types"]["$reduce_bool"], 1)
        for name in ("prim_fifo_sync", "prim_arbiter_ppc", "prim_fifo_async",
                     "prim_arbiter_wide", "skid_buffer_x"):
            with self.subTest(example=name):
                config = ROOT / "examples" / name / "design.toml"
                proc = cli("gen", config, "--check")
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main()
