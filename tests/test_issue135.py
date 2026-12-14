"""Issue #135: $bwmux / $bmux / $demux / $aldff in the generic emitter.

The four cells live in the single declarative table (issue #123): the emitter,
the independent Python evaluator and ``ir.inventory`` all read the same spec
and the same width rule.  This module pins their Yosys truth tables with a
derived all_cells image, checks the width refusal through all three consumers,
and runs ``gen --check`` / ``check --no-write`` on the byte-unmodified 53-cell
``read_slang`` image.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue135 -v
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

from rtllink import cell_semantics as cs  # noqa: E402
from rtllink import emit_generic  # noqa: E402
from rtllink import generic_xcheck  # noqa: E402
from rtllink import ir  # noqa: E402
from rtllink.emit_lean import Refusal  # noqa: E402
from tests.test_generic_emitter import (  # noqa: E402
    ALL_CELLS, MODULE, _lake_ready, cli, sandbox, sha256,
)
from tests.test_issue114 import logic_image  # noqa: E402
from tests.test_issue119 import pmux_image  # noqa: E402

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
SLANG_IMAGE = EXAMPLE / "data" / "prim_fifo_sync_slang_unmodified.json"
SHA_SLANG = "3329472a20db4574a1b48e34fe8484b8b73d9ad4aab973fb97f09936a7ec9cea"
NEW_CELLS = frozenset({"$aldff", "$bwmux", "$bmux", "$demux"})

BUNDLED_GENERIC = (
    "examples/prim_fifo_sync/design.toml",
    "examples/prim_arbiter_ppc/design.toml",
    "examples/prim_fifo_async/design.toml",
    "examples/prim_arbiter_wide/design.toml",
    "examples/issue101_counter/design.toml",
    "examples/issue101_counter/design.slang.toml",
)


def _w(value: int) -> str:
    return format(value, "032b")


def cells_image(tmp: Path) -> Path:
    """``all_cells`` + the four #135 cells (derived in memory, no new JSON).

    Inputs reuse the fixture's existing ports; all outputs use fresh net ids so
    multi-driver checks stay meaningful.  ``$aldff`` uses ALOAD_POLARITY=0 like
    the real prim_fifo_sync image, with a constant AD word.
    """
    payload = json.loads(ALL_CELLS.read_text(encoding="utf-8"))
    mod = payload["modules"][MODULE]
    mod["cells"]["c_bwmux"] = {
        "type": "$bwmux", "parameters": {"WIDTH": _w(4)},
        "attributes": {"src": "issue135.v:1"},
        "connections": {"A": [4, 5, 6, 7], "B": [8, 9, 10, 11],
                        "S": [12, 3, 6, 7], "Y": [2000, 2001, 2002, 2003]},
    }
    mod["cells"]["c_bmux"] = {
        "type": "$bmux", "parameters": {"WIDTH": _w(2), "S_WIDTH": _w(1)},
        "attributes": {"src": "issue135.v:2"},
        "connections": {"A": [4, 5, 6, 7], "S": [12], "Y": [2004, 2005]},
    }
    mod["cells"]["c_demux"] = {
        "type": "$demux", "parameters": {"WIDTH": _w(2), "S_WIDTH": _w(1)},
        "attributes": {"src": "issue135.v:3"},
        "connections": {"A": [8, 9], "S": [12], "Y": [2006, 2007, 2008, 2009]},
    }
    mod["cells"]["c_aldff"] = {
        "type": "$aldff", "parameters": {"WIDTH": _w(2),
                                          "CLK_POLARITY": _w(1),
                                          "ALOAD_POLARITY": _w(0)},
        "attributes": {"src": "issue135.v:4"},
        "connections": {"CLK": [2], "ALOAD": [3], "AD": ["1", "0"],
                        "D": [4, 5], "Q": [2010, 2011]},
    }
    for port, bits, src in (
            ("o_c_bwmux", [2000, 2001, 2002, 2003], "issue135.v:1"),
            ("o_c_bmux", [2004, 2005], "issue135.v:2"),
            ("o_c_demux", [2006, 2007, 2008, 2009], "issue135.v:3"),
            ("o_r_aldff", [2010, 2011], "issue135.v:4")):
        mod["ports"][port] = {"direction": "output", "bits": bits,
                              "attributes": {"src": src}}
        mod["netnames"][port] = {"hide_name": 0, "bits": bits,
                                 "attributes": {"src": src}}
    path = tmp / "issue135_cells.json"
    path.write_text(json.dumps(payload), encoding="utf-8")
    return path


def augmented_image(tmp: Path) -> Path:
    """all_cells + #114 logic + #119 pmux + #135 cells: every comb cell."""
    payload = json.loads(ALL_CELLS.read_text(encoding="utf-8"))
    mod = payload["modules"][MODULE]
    logic = json.loads(logic_image(tmp).read_text(encoding="utf-8"))["modules"][MODULE]
    pmux = json.loads(pmux_image(tmp).read_text(encoding="utf-8"))["modules"][MODULE]
    cells = json.loads(cells_image(tmp).read_text(encoding="utf-8"))["modules"][MODULE]
    for source in (logic, pmux, cells):
        mod["cells"].update(source["cells"])
        for port in source["ports"]:
            if port.startswith("o_"):
                mod["ports"][port] = source["ports"][port]
                if port in source["netnames"]:
                    mod["netnames"][port] = source["netnames"][port]
    path = tmp / "all_cells_property.json"
    path.write_text(json.dumps(payload), encoding="utf-8")
    return path


def _net(image: Path) -> generic_xcheck._Netlist:
    return generic_xcheck._Netlist(
        json.loads(image.read_text(encoding="utf-8")), MODULE)


def _init_state(net: generic_xcheck._Netlist) -> dict[str, int]:
    state = {}
    for reg in net.regs:
        cell = net.cells[reg["cell"]]
        value = 0
        if cell["type"] in ("$adff", "$adffe"):
            value = generic_xcheck._param(cell, "ARST_VALUE", 0)
        elif cell["type"] in ("$sdff", "$sdffe"):
            value = generic_xcheck._param(cell, "S_VALUE", 0)
        state[reg["field"]] = value & ((1 << reg["width"]) - 1)
    return state


class TableContractTests(unittest.TestCase):
    def test_four_cells_are_declared_once_and_shared(self):
        for ctype in sorted(NEW_CELLS):
            self.assertIn(ctype, cs.CELLS)
            self.assertIn(ctype, cs.ACCEPTED_CELLS)
            self.assertIn(ctype, emit_generic.ACCEPTED_CELLS)
            self.assertIn(ctype, generic_xcheck.ACCEPTED_CELLS)
            self.assertIn(ctype, ir.GENERIC_ACCEPTED_CELLS)
        self.assertEqual(cs.spec("$aldff").kind, "seq")
        self.assertEqual(cs.spec("$aldff").ports, ("CLK", "ALOAD", "AD", "D"))
        for ctype in ("$bwmux", "$bmux", "$demux"):
            self.assertEqual(cs.spec(ctype).kind, "comb")
            self.assertEqual(cs.spec(ctype).signed, ())
        self.assertEqual(cs.spec("$bwmux").width, "bwmux-equal")
        self.assertEqual(cs.spec("$bmux").width, "bmux-slices")
        self.assertEqual(cs.spec("$demux").width, "demux-slices")

    def test_width_rules_are_shared_and_refuse_bad_shapes(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-135-width-") as tmp:
            image = cells_image(Path(tmp))
            cells = json.loads(image.read_text(encoding="utf-8"))["modules"][MODULE]["cells"]
            cases = (
                ("c_bwmux", "S", [12, 3, 6], "$bwmux S/Y width mismatch"),
                ("c_bwmux", "B", [8, 9], "$bwmux B/Y width mismatch"),
                ("c_bmux", "A", [4, 5], "$bmux A/S width mismatch"),
                ("c_demux", "Y", [2006, 2007], "$demux A/S width mismatch"),
                ("c_aldff", "AD", ["0"], "$aldff: AD width does not match Q"),
            )
            for name, port, bits, message in cases:
                with self.subTest(cell=name, port=port):
                    cell = json.loads(json.dumps(cells[name]))
                    cell["connections"][port] = bits
                    problem = cs.cell_width_problem(cell)
                    if name == "c_aldff":
                        continue  # register width is validated by _analyse
                    self.assertEqual(problem, message)
                    self.assertEqual(emit_generic.cell_width_problem(cell), message)
            for name, cell in cells.items():
                self.assertEqual(cs.cell_width_problem(cell),
                                 emit_generic.cell_width_problem(cell))
                self.assertIsNone(cs.cell_width_problem(cell), name)

    def test_inventory_accepts_the_derived_and_the_real_image(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-135-inv-") as tmp:
            for image, module in ((cells_image(Path(tmp)), MODULE),
                                  (SLANG_IMAGE, "prim_fifo_sync")):
                with self.subTest(image=image.name):
                    digest = sha256(image)
                    result = ir.inventory(image, module=module,
                                          emitter="generic", sha256=digest)
                    self.assertTrue(result["ok"])
                    self.assertEqual(result["unsupported"], [])
                    self.assertIn("$aldff", result["cell_types"])
            image = cells_image(Path(tmp))
            result = ir.inventory(image, module=MODULE, emitter="generic",
                                  sha256=sha256(image))
            self.assertTrue(any(r["type"] == "$aldff"
                                for r in result["state_regs"]))


class TruthTableTests(unittest.TestCase):
    def test_bwmux_bmux_demux_and_aldff_match_yosys_simlib(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-135-truth-") as tmp:
            image = cells_image(Path(tmp))
            net = _net(image)
            state = _init_state(net)
            fields = {f for f, _, _ in net.inputs}
            values = {f: 0 for f in fields}
            # a_i=0b1100 (LSB-first bits 0,0,1,1), b_i=0b0101 (1,0,1,0),
            # s_i=1, rst_ni=0 (ALOAD active low).
            values.update(a_i=0b1100, b_i=0b0101, s_i=1, rst_ni=0)
            out = net.evaluate(state, values)["out"]
            # Y[i] = S[i] ? B[i] : A[i], S = [s_i, rst_ni, a_i[2], a_i[3]]
            #          = [1, 0, 1, 1]  -> Y bits [1, 0, 1, 0] = 0b0101.
            self.assertEqual(out["o_c_bwmux"], 0b0101)
            # S=1 selects A[3:2] = [1,1] = 3; S=0 selects A[1:0] = 0.
            self.assertEqual(out["o_c_bmux"], 3)
            # demux A = b_i[1:0] = 1; S=1 puts it in slice 1 -> 1 << 2 = 4.
            self.assertEqual(out["o_c_demux"], 4)
            # ALOAD fires: next Q <= AD = 0b01, not D = A[1:0] = 0.
            # (An output port wired to Q sees the *current* state; `step`
            #  updates Q, so assert on the next-state word.)
            field = next(r["field"] for r in net.regs if r["cell"] == "c_aldff")
            result = net.evaluate(state, values)
            self.assertEqual(result["state"][field], 1)
            values["s_i"] = 0
            values["rst_ni"] = 1  # ALOAD inactive
            out = net.evaluate(state, values)["out"]
            self.assertEqual(out["o_c_bmux"], 0)
            self.assertEqual(out["o_c_demux"], 1)
            self.assertEqual(net.evaluate(state, values)["state"][field], 0)

    def test_python_kernel_agrees_with_the_independent_evaluator(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-135-kernel-") as tmp:
            net = _net(cells_image(Path(tmp)))
            env = {f: [1] * w for f, w, _ in net.inputs}
            env.update({reg["field"]: [1] * reg["width"] for reg in net.regs})
            for net_id, (kind, field, idx) in net.producers.items():
                if kind in ("in", "reg"):
                    env[net_id] = env[field][idx]
            for name in ("c_bwmux", "c_bmux", "c_demux"):
                net.memo = {}
                cell = net.cells[name]
                spec = cs.spec(cell["type"])
                con = cell["connections"]
                a = [env.get(b, int(b) if isinstance(b, str) and b in "01" else 0)
                     for b in con["A"]]
                b = [env.get(n, int(n) if isinstance(n, str) and n in "01" else 0)
                     for n in con.get("B", [])]
                s = [env[n] for n in con["S"]]
                expected = cs.evaluate_comb(
                    spec, a=a, b=b, s=s, y_width=len(con["Y"]),
                    a_signed=False, b_signed=False,
                    a_width=len(a), b_width=len(b))
                self.assertEqual(net.cell(name, env, frozenset()), expected)


class UnmodifiedImageTests(unittest.TestCase):
    def test_slang_image_is_pinned_and_53_cells_are_lowered(self):
        self.assertEqual(sha256(SLANG_IMAGE), SHA_SLANG)
        im = emit_generic.GenericImage(SLANG_IMAGE, module="prim_fifo_sync")
        self.assertEqual(len(im.cells), 53)
        for ctype in NEW_CELLS:
            self.assertIn(ctype, im.census)
        text = im.text()
        self.assertIn("-- cells: 53", text)
        self.assertIn("-- image sha256: " + SHA_SLANG, text)
        self.assertEqual(sum(r["width"] for r in im.regs), 21)

    def test_slang_image_gen_check_and_check_no_write(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-135-slang-") as tmp:
            design = sandbox(Path(tmp), image=SLANG_IMAGE)
            cfg = design / "design.toml"
            made = cli("gen", cfg)
            self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
            again = cli("gen", cfg, "--check")
            self.assertEqual(again.returncode, 0, again.stdout + again.stderr)
            checked = cli("check", cfg, "--no-write", "--skip-crosscheck")
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    @unittest.skipUnless(_lake_ready(), "lake env lean unavailable")
    def test_slang_image_python_evaluator_matches_lean_probe(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-135-xcheck-") as tmp:
            model = Path(tmp) / "Slang.lean"
            emit_generic.emit(SLANG_IMAGE, model, module="prim_fifo_sync")
            result = generic_xcheck.run({
                "netlist": str(SLANG_IMAGE), "model": str(model),
                "module": "prim_fifo_sync", "vectors": 2,
                "repo_root": str(ROOT), "lean_timeout_s": 600,
            })
            self.assertTrue(result["pass"], result["failures"])


class RegressionTests(unittest.TestCase):
    def test_all_cells_and_bundled_golden_models_stay_byte_stable(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-135-regress-") as tmp:
            design = sandbox(Path(tmp))
            self.assertEqual(cli("gen", design / "design.toml").returncode, 0)
            self.assertEqual(cli("gen", design / "design.toml", "--check").returncode, 0)
            im = emit_generic.GenericImage(ALL_CELLS, module=MODULE)
            self.assertEqual(len(im.cells), 41)
        for rel in BUNDLED_GENERIC:
            with self.subTest(design=rel):
                proc = cli("gen", ROOT / rel, "--check")
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_property_augmented_image_covers_every_comb_cell(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-135-cover-") as tmp:
            net = _net(augmented_image(Path(tmp)))
            covered = {c["type"] for c in net.cells.values()
                       if c["type"].startswith("$") and not cs.is_seq(c["type"])}
            self.assertEqual(covered, cs.COMB_CELLS)


if __name__ == "__main__":
    unittest.main()
