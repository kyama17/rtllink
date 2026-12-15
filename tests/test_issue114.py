"""Issue #114 (P1): multi-bit ``$logic_and`` / ``$logic_or`` are truth values.

stdlib unittest only.  The fixture is derived in memory from the existing
``all_cells.json`` so no new checked-in JSON is needed: two cells with
``A_WIDTH=1, B_WIDTH=8, Y_WIDTH=1`` (the shape Yosys 0.33 emits for Verilog
``&&`` / ``||`` on a one-bit and a wide operand) are added to the standard
generic image.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue114 -v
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


def _w(value: int) -> str:
    return format(value, "032b")


def logic_image(tmp: Path, *, zero_width: bool = False,
                x_constant: bool = False) -> Path:
    """``all_cells`` plus a 1-bit x 8-bit ``$logic_and`` / ``$logic_or``.

    ``zero_width`` / ``x_constant`` make the image one the emitter must refuse
    (empty operand / undefined connection) for the inventory-consistency test.
    """
    payload = json.loads(ALL_CELLS.read_text(encoding="utf-8"))
    mod = payload["modules"][MODULE]
    params = {"A_SIGNED": _w(0), "B_SIGNED": _w(0),
              "A_WIDTH": _w(0 if zero_width else 1),
              "B_WIDTH": _w(8), "Y_WIDTH": _w(1)}
    for ctype, net in (("$logic_and", 300), ("$logic_or", 301)):
        b_bits = [4, 5, 6, 7, 8, 9, 10, 11]  # a_i ++ b_i
        if x_constant:
            b_bits[0] = "x"
        mod["cells"]["c_" + ctype[1:] + "_multi"] = {
            "type": ctype,
            "parameters": dict(params),
            "attributes": {"src": "arbiter.v:104"},
            "connections": {"A": [] if zero_width else [12], "B": b_bits,
                            "Y": [net]},
        }
    mod["ports"]["o_logic_and_multi"] = {
        "direction": "output", "bits": [300],
        "attributes": {"src": "arbiter.v:104"},
    }
    mod["ports"]["o_logic_or_multi"] = {
        "direction": "output", "bits": [301],
        "attributes": {"src": "arbiter.v:104"},
    }
    path = tmp / "logic_multi.json"
    path.write_text(json.dumps(payload), encoding="utf-8")
    return path


class MultiBitLogicTests(unittest.TestCase):
    def test_lowering_reduces_each_operand_to_truth_value(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-114-lower-") as tmp:
            image = logic_image(Path(tmp))
            im = emit_generic.GenericImage(image, module=MODULE)
            self.assertEqual(im.census["$logic_and"], 2)
            self.assertEqual(im.census["$logic_or"], 2)
            for cell in ("c_logic_and_multi", "c_logic_or_multi"):
                bits = im.cell_bits(cell, frozenset())
                self.assertEqual(len(bits), 1)          # Y_WIDTH = 1
                expr = im._cdefs[cell][1]                # single emitted `let` body
                op = "&&" if cell.endswith("and_multi") else "||"
                # Issue #145: each operand is reduced to the Verilog truth
                # value with a native `!= 0#W` comparison (no bit fold).
                self.assertIn("!= 0#8", expr)
                self.assertIn(op, expr)
                self.assertEqual(expr.count("||"), 1 if op == "||" else 0)
                self.assertNotIn("ofBoolListLE", expr)

    def test_inventory_agrees_with_gen(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-114-inv-") as tmp:
            image = logic_image(Path(tmp))
            digest = sha256(image)
            im = emit_generic.GenericImage(image, module=MODULE)
            result = inventory(image, module=MODULE, emitter="generic",
                               sha256=digest)
            self.assertTrue(result["ok"])
            self.assertEqual(result["unsupported"], [])
            self.assertEqual(result["cell_types"]["$logic_and"], 2)
            self.assertEqual(result["cell_types"]["$logic_or"], 2)
            self.assertEqual(result["sha256"], im.sha256)
            self.assertEqual(result["cells"], len(im.cells))

    def test_gen_and_check_accept_multibit_logic(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-114-gen-") as tmp:
            design = sandbox(Path(tmp), image=logic_image(Path(tmp)),
                             extra="vectors = 8")
            proc = cli("gen", design / "design.toml")
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            text = (design / "gen/MyCtrl.lean").read_text(encoding="utf-8")
            self.assertIn("c_logic_and_multi", text)
            self.assertIn("c_logic_or_multi", text)
            again = cli("gen", design / "design.toml", "--check")
            self.assertEqual(again.returncode, 0, again.stdout + again.stderr)

    def test_independent_evaluator_matches_verilog_truth_table(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-114-values-") as tmp:
            image = logic_image(Path(tmp))
            net = generic_xcheck._Netlist(
                json.loads(image.read_text(encoding="utf-8")), MODULE)
            inputs = {field: 0 for field, _, _ in net.inputs + net.abstract}
            state = {reg["field"]: 0 for reg in net.regs}
            for a, b, s in ((0, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1),
                            (0, 8, 1), (15, 0, 1), (15, 255, 1), (2, 4, 0)):
                with self.subTest(a=a, b=b, s=s):
                    inputs.update(a_i=a, b_i=b, s_i=s)
                    outs = net.evaluate(state, inputs)["out"]
                    wide = a | (b << 4)
                    self.assertEqual(outs["o_logic_and_multi"],
                                     int(bool(s) and bool(wide)))
                    self.assertEqual(outs["o_logic_or_multi"],
                                     int(bool(s) or bool(wide)))

    def test_crosscheck_and_lean_typecheck(self):
        if not _lake_ready():
            self.skipTest("lake env lean unavailable")
        with tempfile.TemporaryDirectory(prefix="rtllink-114-cc-") as tmp:
            design = sandbox(Path(tmp), image=logic_image(Path(tmp)),
                             extra="vectors = 8")
            self.assertEqual(cli("gen", design / "design.toml").returncode, 0)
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
            self.assertTrue(json.loads(proc.stdout)["pass"],
                            json.loads(proc.stdout).get("failures"))

    def test_refused_images_are_not_inventory_pass(self):
        for label, kwargs in (("zero-width", {"zero_width": True}),
                              ("x-constant", {"x_constant": True})):
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory(prefix="rtllink-114-refuse-") as tmp:
                    image = logic_image(Path(tmp), **kwargs)
                    with self.assertRaises(Refusal):
                        emit_generic.GenericImage(image, module=MODULE)
                    with self.assertRaises(Refusal):
                        inventory(image, module=MODULE, emitter="generic",
                                  sha256=sha256(image))
                    design = sandbox(Path(tmp), image=image)
                    proc = cli("gen", design / "design.toml", "--json")
                    self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
                    self.assertFalse((design / "gen/MyCtrl.lean").exists())

    def test_all_cells_and_existing_examples_regression(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-114-regress-") as tmp:
            design = sandbox(Path(tmp), image=ALL_CELLS, extra="vectors = 8")
            gen = cli("gen", design / "design.toml")
            self.assertEqual(gen.returncode, 0, gen.stdout + gen.stderr)
            check = cli("gen", design / "design.toml", "--check")
            self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        for name in ("prim_fifo_sync", "prim_arbiter_ppc", "prim_fifo_async",
                     "prim_arbiter_wide", "skid_buffer_x"):
            with self.subTest(example=name):
                config = ROOT / "examples" / name / "design.toml"
                proc = cli("gen", config, "--check")
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main()
