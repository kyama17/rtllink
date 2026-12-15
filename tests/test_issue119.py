"""Issue #119 (P1): ``$pmux`` must use Yosys' real ports (no ``P``).

Yosys emits ``A`` (WIDTH-bit default), ``B`` (N × WIDTH arms), ``S`` (N-bit
one-hot select) and ``Y`` (WIDTH-bit output).  The old emitter/xcheck read a
non-existent ``P`` connection and refused ordinary RTL such as ``axil_adapter``.

The fixture is derived in memory from ``all_cells.json``; its cell shape is the
one reported in the issue: ``A=1 / B=2 / S=2 / Y=1``.  Stdlib unittest only.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue119 -v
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


def pmux_image(tmp: Path, *, bad_b: bool = False,
               bad_ay: bool = False) -> Path:
    """``all_cells`` with an axil_adapter-shaped ``$pmux`` (A=1/B=2/S=2/Y=1).

    ``bad_b`` / ``bad_ay`` break ``len(B) == len(S)*WIDTH`` /
    ``len(A) == len(Y) == WIDTH`` respectively; both must be refused by the
    shared width acceptor.
    """
    payload = json.loads(ALL_CELLS.read_text(encoding="utf-8"))
    mod = payload["modules"][MODULE]
    del mod["cells"]["c_pmux"]
    del mod["ports"]["o_c_pmux"]
    del mod["netnames"]["o_c_pmux"]
    connections = {
        "A": [13],          # en_i (1 bit): default
        "B": [12, 3],       # s_i, rst_ni: two 1-bit arms
        "S": [5, 6],        # two select bits (a_i[1:0])
        "Y": [1005],
    }
    if bad_b:
        connections["B"] = [12, 3, 7]      # 3 != 2 * 1
    if bad_ay:
        connections["A"] = [13, 11]        # 2 != len(Y) = 1
    mod["cells"]["c_pmux_axil"] = {
        "type": "$pmux",
        "parameters": {"WIDTH": _w(1), "S_WIDTH": _w(2)},
        "attributes": {"src": "axil_adapter.v:458"},
        "connections": connections,
    }
    port = {"direction": "output", "bits": [1005],
            "attributes": {"src": "axil_adapter.v:458"}}
    mod["ports"]["o_pmux_axil"] = port
    mod["netnames"]["o_pmux_axil"] = {
        "hide_name": 0, "bits": [1005],
        "attributes": {"src": "axil_adapter.v:458"},
    }
    path = tmp / "pmux_axil.json"
    path.write_text(json.dumps(payload), encoding="utf-8")
    return path


class PmuxPortTests(unittest.TestCase):
    def test_real_ports_pass_the_shared_width_contract(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-119-width-") as tmp:
            image = pmux_image(Path(tmp))
            cell = json.loads(image.read_text(encoding="utf-8"))[
                "modules"][MODULE]["cells"]["c_pmux_axil"]
            self.assertNotIn("P", cell["connections"])
            self.assertEqual(len(cell["connections"]["A"]), 1)
            self.assertEqual(len(cell["connections"]["B"]), 2)
            self.assertEqual(len(cell["connections"]["S"]), 2)
            self.assertEqual(len(cell["connections"]["Y"]), 1)
            self.assertIsNone(emit_generic.cell_width_problem(cell))
            im = emit_generic.GenericImage(image, module=MODULE)
            bits = im.cell_bits("c_pmux_axil", frozenset())
            self.assertEqual(len(bits), 1)         # Y_WIDTH = 1
            expr = im._cdefs["c_pmux_axil"][1]
            # base = A (en_i); S = a_i[1:0] selects arm0 (s_i) then arm1
            # (rst_ni), and the later arm overrides the earlier one.
            # Issue #145: word-level native form; 1-bit conditions use
            # `== 1#1`, the two-word S slice uses extractLsb''/getLsbD.
            self.assertIn("(i.en_i)", expr)
            self.assertIn("BitVec.extractLsb' 1 2 (i.a_i)", expr)
            self.assertIn(".getLsbD 1", expr)
            self.assertIn(".getLsbD 0", expr)
            self.assertIn("i.s_i", expr)
            self.assertIn("i.rst_ni", expr)
            self.assertNotIn("P", expr)
            self.assertNotIn("ofBoolListLE", expr)
            self.assertEqual(expr.count("if "), 2)

    def test_independent_evaluator_matches_yosys_one_hot_semantics(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-119-values-") as tmp:
            image = pmux_image(Path(tmp))
            net = generic_xcheck._Netlist(
                json.loads(image.read_text(encoding="utf-8")), MODULE)
            inputs = {field: 0 for field, _, _ in net.inputs + net.abstract}
            state = {reg["field"]: 0 for reg in net.regs}
            # A = en_i, B = [s_i, rst_ni], S = [a_i[1], a_i[2]] = [s0, s1].
            for default, arm0, arm1, s0, s1 in (
                    (0, 0, 0, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1),
                    (0, 1, 0, 1, 0), (0, 1, 0, 0, 1), (1, 0, 1, 0, 0),
                    (1, 0, 1, 1, 0), (1, 0, 1, 0, 1), (1, 1, 0, 1, 1),
                    (0, 1, 1, 1, 1)):
                with self.subTest(a=default, b0=arm0, b1=arm1, s0=s0, s1=s1):
                    inputs.update(en_i=default, s_i=arm0, rst_ni=arm1)
                    inputs["a_i"] = (s1 << 2) | (s0 << 1)  # S=[a_i[1], a_i[2]]
                    out = net.evaluate(state, inputs)["out"]["o_pmux_axil"]
                    # Backmost asserted select wins (Yosys simlib.v loop).
                    want = arm1 if s1 else arm0 if s0 else default
                    self.assertEqual(out, want)

    def test_inventory_agrees_with_gen(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-119-inv-") as tmp:
            image = pmux_image(Path(tmp))
            digest = sha256(image)
            im = emit_generic.GenericImage(image, module=MODULE)
            result = inventory(image, module=MODULE, emitter="generic",
                               sha256=digest)
            self.assertTrue(result["ok"])
            self.assertEqual(result["unsupported"], [])
            self.assertEqual(result["cell_types"]["$pmux"], 1)
            self.assertEqual(result["sha256"], im.sha256)
            self.assertEqual(result["cells"], len(im.cells))

    def test_width_mismatch_refused_by_gen_and_inventory(self):
        for label, kwargs in (("bad-B/S", {"bad_b": True}),
                              ("bad-A/Y", {"bad_ay": True})):
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory(prefix="rtllink-119-bad-") as tmp:
                    image = pmux_image(Path(tmp), **kwargs)
                    cell = json.loads(image.read_text(encoding="utf-8"))[
                        "modules"][MODULE]["cells"]["c_pmux_axil"]
                    self.assertIsNotNone(emit_generic.cell_width_problem(cell))
                    with self.assertRaises(Refusal):
                        emit_generic.GenericImage(image, module=MODULE)
                    with self.assertRaises(Refusal):
                        inventory(image, module=MODULE, emitter="generic",
                                  sha256=sha256(image))
                    design = sandbox(Path(tmp), image=image)
                    proc = cli("gen", design / "design.toml", "--json")
                    self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
                    self.assertFalse((design / "gen/MyCtrl.lean").exists())

    def test_gen_check_typecheck_and_crosscheck(self):
        if not _lake_ready():
            self.skipTest("lake env lean unavailable")
        with tempfile.TemporaryDirectory(prefix="rtllink-119-e2e-") as tmp:
            design = sandbox(Path(tmp), image=pmux_image(Path(tmp)),
                             extra="vectors = 8")
            self.assertEqual(cli("gen", design / "design.toml").returncode, 0)
            self.assertEqual(
                cli("gen", design / "design.toml", "--check").returncode, 0)
            text = (design / "gen/MyCtrl.lean").read_text(encoding="utf-8")
            self.assertIn("c_pmux_axil", text)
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

    def test_all_cells_regression(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-119-regress-") as tmp:
            design = sandbox(Path(tmp), image=ALL_CELLS, extra="vectors = 8")
            gen = cli("gen", design / "design.toml")
            self.assertEqual(gen.returncode, 0, gen.stdout + gen.stderr)
            check = cli("gen", design / "design.toml", "--check")
            self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
            text = (design / "gen/MyCtrl.lean").read_text(encoding="utf-8")
            self.assertIn("c_pmux", text)
            result = inventory(ALL_CELLS, module=MODULE, emitter="generic",
                               sha256=sha256(ALL_CELLS))
            self.assertTrue(result["ok"])
            self.assertEqual(result["unsupported"], [])


if __name__ == "__main__":
    unittest.main()
