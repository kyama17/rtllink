"""Issue #123: one declarative cell table, three agreeing consumers.

The emitter's accepted set / width acceptor / lowering dispatch, the
independent evaluator's cell set, and ``ir.inventory``'s acceptor must all be
projections of :mod:`rtllink.cell_semantics`.  These tests fail if any of the
three reintroduces its own private cell list.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_cell_semantics -v
"""

from __future__ import annotations

import json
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
from tests.test_generic_emitter import ALL_CELLS, MODULE  # noqa: E402


def _cells() -> dict:
    return json.loads(ALL_CELLS.read_text(encoding="utf-8"))["modules"][MODULE]["cells"]


class SingleSourceTests(unittest.TestCase):
    def test_all_three_acceptors_are_the_table(self):
        self.assertEqual(cs.SEQ_CELLS | cs.COMB_CELLS, cs.ACCEPTED_CELLS)
        self.assertEqual(emit_generic.SEQ_CELLS, cs.SEQ_CELLS)
        self.assertEqual(emit_generic.COMB_CELLS, cs.COMB_CELLS)
        self.assertEqual(emit_generic.ACCEPTED_CELLS, cs.ACCEPTED_CELLS)
        self.assertEqual(generic_xcheck.SEQ_CELLS, cs.SEQ_CELLS)
        self.assertEqual(generic_xcheck.COMB_CELLS, cs.COMB_CELLS)
        self.assertEqual(generic_xcheck.ACCEPTED_CELLS, cs.ACCEPTED_CELLS)
        self.assertEqual(ir.GENERIC_ACCEPTED_CELLS, cs.ACCEPTED_CELLS)
        self.assertNotIn("$foobar", cs.ACCEPTED_CELLS)

    def test_every_comb_cell_in_the_fixture_is_declared(self):
        fixture = {c["type"] for c in _cells().values()}
        self.assertLessEqual(fixture, cs.ACCEPTED_CELLS)
        self.assertEqual({t for t in fixture if cs.spec(t).kind == "comb"},
                         cs.COMB_CELLS)
        self.assertEqual({t for t in fixture if cs.spec(t).kind == "seq"},
                         {"$dff", "$adff", "$sdff", "$dffe"})

    def test_specs_are_complete_and_unambiguous(self):
        pairs = set()
        for spec in cs.CELLS.values():
            with self.subTest(cell=spec.type):
                self.assertIn(spec.kind, ("seq", "comb"))
                self.assertTrue(spec.ports)
                self.assertIn(spec.width, ("any", "truthy-a", "truthy-ab",
                                           "equal-ab", "mux-onebit", "pmux-arms"))
                self.assertIn(spec.output, ("Y", "Q"))
                self.assertEqual(spec.output == "Q", spec.kind == "seq")
                self.assertNotIn(spec.type, pairs)  # table keys are unique
                pairs.add((spec.family, spec.op))
                if spec.kind == "seq":
                    self.assertIn("CLK", spec.ports)
                    self.assertEqual(spec.family, "register")
                else:
                    self.assertIn(spec.family, (
                        "bitwise", "bitwise-unary", "reduce", "logic", "mux",
                        "pmux", "arith", "compare", "shift"))
                    if spec.family == "logic":
                        self.assertIn("A", spec.truthy)
                        self.assertEqual("B" in spec.truthy, spec.op != "not")
                    if spec.family == "reduce":
                        self.assertIn(spec.reduction,
                                      ("and", "or", "bool", "xor", "xnor"))
                    if spec.family == "pmux":
                        self.assertEqual(spec.arms, "ascending-last-wins")
                    if spec.family in ("reduce", "logic", "mux", "pmux"):
                        self.assertEqual(spec.signed, ())  # sign-insensitive
        # A (family, op) pair selects exactly one lowering/evaluator branch.
        self.assertEqual(len(pairs), len(cs.CELLS))

    def test_width_acceptor_is_identical_in_table_and_emitter(self):
        cells = _cells()
        mutations = {
            "equal-ab": ("c_and", "A", [4, 5, 6]),
            "truthy-ab": ("c_logic_and", "A", []),
            "truthy-a": ("c_logic_not", "A", []),
            "mux-onebit": ("c_mux", "S", [12, 13]),
            "pmux-arms-b": ("c_pmux", "B", [8, 9, 10, 11]),
            "pmux-arms-ay": ("c_pmux", "A", [4, 5]),
        }
        for label, (name, port, bits) in mutations.items():
            with self.subTest(mutation=label):
                cell = json.loads(json.dumps(cells[name]))
                cell["connections"][port] = bits
                expected = cs.cell_width_problem(cell)
                self.assertIsNotNone(expected)
                self.assertEqual(emit_generic.cell_width_problem(cell), expected)
        for name, cell in sorted(cells.items()):
            with self.subTest(cell=name):
                self.assertEqual(cs.cell_width_problem(cell),
                                 emit_generic.cell_width_problem(cell))
        unknown = json.loads(json.dumps(cells["c_and"]))
        unknown["type"] = "$foobar"
        self.assertIsNone(cs.cell_width_problem(unknown))  # refused by cell set
        self.assertIsNone(emit_generic.cell_width_problem(unknown))

    def test_non_dollar_cells_have_no_width_contract(self):
        self.assertIsNone(cs.cell_width_problem({"type": "ram", "connections": {}}))
        self.assertIsNone(cs.cell_width_problem({}))

    def test_docs_list_every_declared_cell(self):
        text = (ROOT / "docs/cell_coverage.md").read_text(encoding="utf-8")
        for ctype in sorted(cs.ACCEPTED_CELLS):
            with self.subTest(cell=ctype):
                self.assertIn(f"`{ctype}`", text)


class RefusalBoundaryTests(unittest.TestCase):
    def test_undeclared_dollar_cell_is_refused_by_all_consumers(self):
        payload = json.loads(ALL_CELLS.read_text(encoding="utf-8"))
        payload["modules"][MODULE]["cells"]["c_and"]["type"] = "$foobar"
        with tempfile.TemporaryDirectory(prefix="rtllink-123-boundary-") as tmp:
            image = Path(tmp) / "undeclared.json"
            image.write_text(json.dumps(payload), encoding="utf-8")
            with self.assertRaises(Refusal):
                emit_generic.GenericImage(image, module=MODULE)
            with self.assertRaises(Refusal):
                ir.inventory(image, module=MODULE, emitter="generic")
        with self.assertRaises(ValueError):
            generic_xcheck._Netlist(payload, MODULE)
        self.assertNotIn("$foobar", ir.GENERIC_ACCEPTED_CELLS)


if __name__ == "__main__":
    unittest.main()
