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
from tests.test_generic_emitter import ALL_CELLS, MODULE, sha256  # noqa: E402
from tests.test_issue130_mem import synthetic_image  # noqa: E402


def _cells() -> dict:
    return json.loads(ALL_CELLS.read_text(encoding="utf-8"))["modules"][MODULE]["cells"]


# Hand-written expectations, deliberately independent of `cell_semantics`.
# They pin what each consumer must *do*, not that two aliases return the same
# object; a future refactor that reintroduces local rules fails here.
GOLDEN_ACCEPTED_CELLS = frozenset({
    "$add", "$adff", "$adffe", "$aldff", "$and", "$bmux", "$bwmux", "$demux",
    "$dff", "$dffe", "$eq", "$ge", "$gt",
    "$le", "$logic_and", "$logic_not", "$logic_or", "$lt", "$mul", "$mux",
    "$nand", "$ne", "$neg", "$nor", "$not", "$or", "$pmux", "$reduce_and",
    "$reduce_bool", "$reduce_or", "$reduce_xnor", "$reduce_xor", "$sdff",
    "$sdffe", "$shift", "$shiftx", "$shl", "$shr", "$sshl", "$sshr", "$sub",
    "$uge", "$ugt", "$ule", "$ult", "$xnor", "$xor",
})

# label, cell name, mutated port, replacement bits, expected width problem
# Issue #130: a second, abstract category.  Hand-written and independent of
# `cell_semantics`; memory cells are not logic cells and never enter the
# ACCEPTED_CELLS golden set above.
GOLDEN_MEMORY_CELLS = frozenset({
    "$mem", "$meminit", "$memrd", "$memrd_v2", "$memwr", "$memwr_v2",
})

GOLDEN_WIDTH_CASES = (
    ("bitwise equal A/B", "c_and", None, None, None),
    ("bitwise A/B mismatch", "c_and", "A", [4, 5, 6], "operand width mismatch"),
    ("logic multi-bit/mixed width", "c_logic_and", "A", [12, 13], None),
    ("logic no A", "c_logic_and", "A", [],
     "$logic_and needs a non-empty A operand for truthiness"),
    ("logic no B", "c_logic_and", "B", [],
     "$logic_and needs a non-empty B operand for truthiness"),
    ("logic_not multi-bit", "c_logic_not", None, None, None),
    ("logic_not no A", "c_logic_not", "A", [],
     "$logic_not needs a non-empty A operand"),
    ("reduce_bool 2-bit", "c_reduce_bool", None, None, None),
    ("mux one select", "c_mux", None, None, None),
    ("mux two selects", "c_mux", "S", [12, 13], "$mux select is not one bit"),
    ("pmux arms", "c_pmux", None, None, None),
    ("pmux too few arms", "c_pmux", "B", [8, 9, 10, 11],
     "$pmux B/S width mismatch"),
    ("pmux A/Y mismatch", "c_pmux", "A", [4, 5], "$pmux A/Y width mismatch"),
    ("arith unequal operands", "c_add", "B", [8, 9, 10], None),
)


def _image_with(tmp: Path, name: str, *, port: str | None = None,
                bits: list | None = None, ctype: str | None = None) -> tuple[Path, dict]:
    """Write an all_cells variant with one cell mutation; return path + cell."""
    payload = json.loads(ALL_CELLS.read_text(encoding="utf-8"))
    cell = payload["modules"][MODULE]["cells"][name]
    if port is not None:
        cell["connections"][port] = bits
    if ctype is not None:
        cell["type"] = ctype
    path = tmp / f"{name}-{port or 'base'}-{ctype or 'same'}.json"
    path.write_text(json.dumps(payload), encoding="utf-8")
    return path, cell


def _xcheck_env(net: generic_xcheck._Netlist) -> dict:
    """All port / register bit values set to one; enough to evaluate one cell."""
    env = {field: [1] * width for field, width, _ in net.inputs + net.abstract}
    env.update({reg["field"]: [1] * reg["width"] for reg in net.regs})
    for net_id, (kind, field, idx) in net.producers.items():
        if kind in ("in", "abstract", "reg"):
            env[net_id] = env[field][idx]
    return env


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

    def test_memory_category_is_a_single_projection(self):
        # Issue #130: the abstract memory category is a separate table, but
        # all three consumers expose the same set and the same declaration
        # normalisation.  It is never folded into the logic acceptor.
        self.assertEqual(cs.MEMORY_CELL_TYPES, GOLDEN_MEMORY_CELLS)
        self.assertEqual(emit_generic.MEMORY_CELL_TYPES, cs.MEMORY_CELL_TYPES)
        self.assertEqual(generic_xcheck.MEMORY_CELL_TYPES, cs.MEMORY_CELL_TYPES)
        self.assertFalse(cs.MEMORY_CELL_TYPES & cs.ACCEPTED_CELLS)
        self.assertEqual(cs.normalize_memory_blackbox(["mem"]),
                         cs.MEMORY_CELL_TYPES)
        self.assertEqual(cs.declared_memory_types(["memrd"]),
                         frozenset({"$memrd", "$memrd_v2"}))

    def test_every_comb_cell_in_the_fixture_is_declared(self):
        fixture = {c["type"] for c in _cells().values()}
        self.assertLessEqual(fixture, cs.ACCEPTED_CELLS)
        self.assertLessEqual({t for t in fixture if cs.spec(t).kind == "comb"},
                             cs.COMB_CELLS)
        self.assertEqual({t for t in fixture if cs.spec(t).kind == "seq"},
                         {"$dff", "$adff", "$sdff", "$dffe"})
        # Issue #135: the four new cells stay absent from the frozen 41-cell
        # fixture; tests/test_issue135.py adds derived cells for their truth,
        # width and inventory contracts.
        self.assertEqual(cs.ACCEPTED_CELLS - fixture, frozenset({
            "$adffe", "$aldff", "$bmux", "$bwmux", "$demux", "$sdffe"}))

    def test_specs_are_complete_and_unambiguous(self):
        pairs = set()
        for spec in cs.CELLS.values():
            with self.subTest(cell=spec.type):
                self.assertIn(spec.kind, ("seq", "comb"))
                self.assertTrue(spec.ports)
                self.assertIn(spec.width, ("any", "truthy-a", "truthy-ab",
                                           "equal-ab", "mux-onebit", "pmux-arms",
                                           "bwmux-equal", "bmux-slices",
                                           "demux-slices"))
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
                        "pmux", "bwmux", "bmux", "demux",
                        "arith", "compare", "shift"))
                    if spec.family == "logic":
                        self.assertIn("A", spec.truthy)
                        self.assertEqual("B" in spec.truthy, spec.op != "not")
                    if spec.family == "reduce":
                        self.assertIn(spec.reduction,
                                      ("and", "or", "bool", "xor", "xnor"))
                    if spec.family == "pmux":
                        self.assertEqual(spec.arms, "ascending-last-wins")
                    if spec.family in ("reduce", "logic", "mux", "pmux",
                                       "bwmux", "bmux", "demux"):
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


class GoldenConsumerTests(unittest.TestCase):
    """Golden expectations: call each consumer's real API, never compare aliases.

    The table-alias tests above document the wiring; these tests pin the
    *behaviour* the wiring must produce.  A drifted emitter / xcheck / inventory
    (e.g. a reintroduced local width rule or cell set) fails here even if the
    aliases still agree with each other.
    """

    def test_golden_width_rules_are_enforced_by_each_consumer(self):
        for label, name, port, bits, want in GOLDEN_WIDTH_CASES:
            with self.subTest(case=label):
                cell = json.loads(json.dumps(_cells()[name]))
                if port is not None:
                    cell["connections"][port] = bits
                problem = cs.cell_width_problem(cell)
                self.assertEqual(problem, want)
                # The emitter's public acceptor must produce the golden value.
                self.assertEqual(emit_generic.cell_width_problem(cell), want)
                with tempfile.TemporaryDirectory(prefix="rtllink-123-golden-") as td:
                    image, mutated = _image_with(
                        Path(td), name, port=port, bits=bits)
                    digest = sha256(image)
                    if want is None:
                        im = emit_generic.GenericImage(image, module=MODULE)
                        self.assertIn(mutated["type"], im.census)
                        result = ir.inventory(image, module=MODULE,
                                              emitter="generic", sha256=digest)
                        self.assertTrue(result["ok"])
                        self.assertEqual(result["unsupported"], [])
                    else:
                        with self.assertRaises(Refusal):
                            emit_generic.GenericImage(image, module=MODULE)
                        with self.assertRaises(Refusal):
                            ir.inventory(image, module=MODULE,
                                         emitter="generic", sha256=digest)
                    # The independent evaluator's *actual* cell function must
                    # consume the same mutated cell and honour its Y width.
                    payload = json.loads(image.read_text(encoding="utf-8"))
                    net = generic_xcheck._Netlist(payload, MODULE)
                    out = net.cell(name, _xcheck_env(net), frozenset())
                    self.assertEqual(len(out), len(mutated["connections"]["Y"]))

    def test_golden_cell_set_is_enforced_by_each_consumer(self):
        self.assertEqual(cs.ACCEPTED_CELLS, GOLDEN_ACCEPTED_CELLS)
        self.assertEqual(emit_generic.ACCEPTED_CELLS, GOLDEN_ACCEPTED_CELLS)
        self.assertEqual(generic_xcheck.ACCEPTED_CELLS, GOLDEN_ACCEPTED_CELLS)
        self.assertEqual(ir.GENERIC_ACCEPTED_CELLS, GOLDEN_ACCEPTED_CELLS)
        with tempfile.TemporaryDirectory(prefix="rtllink-123-golden-set-") as td:
            image, mutated = _image_with(Path(td), "c_and", ctype="$foobar")
            payload = json.loads(image.read_text(encoding="utf-8"))
            self.assertEqual(mutated["type"], "$foobar")
            self.assertIsNone(cs.cell_width_problem(mutated))  # cell-set refusal
            with self.assertRaises(Refusal):
                emit_generic.GenericImage(image, module=MODULE)
            with self.assertRaises(Refusal):
                ir.inventory(image, module=MODULE, emitter="generic",
                             sha256=sha256(image))
            law_free = ir.inventory(image, module=MODULE, emitter="none")
            self.assertEqual(law_free["unsupported"], ["$foobar"])
            with self.assertRaises(ValueError):
                generic_xcheck._Netlist(payload, MODULE)

    def test_golden_scopeinfo_metadata_is_ignored_by_all_consumers(self):
        # Issue #123 corpus: Yosys 0.48 emits $scopeinfo hierarchy markers
        # (0.33 images do not).  They carry no connections and no logic, so
        # every consumer must ignore them without accepting them as logic.
        self.assertEqual(cs.METADATA_CELLS, frozenset({"$scopeinfo"}))
        self.assertNotIn("$scopeinfo", cs.ACCEPTED_CELLS)
        self.assertEqual(emit_generic.METADATA_CELLS, cs.METADATA_CELLS)
        self.assertEqual(generic_xcheck.METADATA_CELLS, cs.METADATA_CELLS)
        payload = json.loads(ALL_CELLS.read_text(encoding="utf-8"))
        payload["modules"][MODULE]["cells"]["u_scope"] = {
            "hide_name": 0, "type": "$scopeinfo",
            "parameters": {"TYPE": "module"},
            "attributes": {"module_hdlname": MODULE},
            "port_directions": {}, "connections": {},
        }
        with tempfile.TemporaryDirectory(prefix="rtllink-123-scope-") as td:
            image = Path(td) / "scopeinfo.json"
            image.write_text(json.dumps(payload), encoding="utf-8")
            im = emit_generic.GenericImage(image, module=MODULE)
            self.assertEqual(im.census["$scopeinfo"], 1)
            out = Path(td) / "model.lean"
            emit_generic.emit(image, out, module=MODULE)
            self.assertIn("-- cells:", out.read_text(encoding="utf-8"))
            result = ir.inventory(image, module=MODULE, emitter="generic",
                                  sha256=sha256(image))
            self.assertTrue(result["ok"])
            self.assertEqual(result["unsupported"], [])
            self.assertEqual(result["cell_types"]["$scopeinfo"], 1)
        net = generic_xcheck._Netlist(payload, MODULE)
        env = _xcheck_env(net)
        self.assertEqual(len(net.cell("c_mux", env, frozenset())), 4)

    def test_golden_memory_acceptor_is_shared_by_all_three(self):
        # Golden behaviour, not alias identity: each consumer must accept a
        # declared memory cell and refuse an undeclared one, with one reason.
        payload = synthetic_image("$memrd_v2")
        with tempfile.TemporaryDirectory(prefix="rtllink-123-mem-") as td:
            image = Path(td) / "mem.json"
            image.write_text(json.dumps(payload), encoding="utf-8")
            digest = sha256(image)
            im = emit_generic.GenericImage(image, module="mem_top",
                                           memory_blackbox=["memrd"])
            self.assertIn("$memrd_v2", im.census)
            self.assertEqual(im.memory_blackbox,
                             frozenset({"$memrd", "$memrd_v2"}))
            result = ir.inventory(image, module="mem_top", emitter="generic",
                                  sha256=digest, memory_blackbox=["memrd"])
            self.assertTrue(result["ok"])
            self.assertEqual(result["unsupported"], [])
            with self.assertRaises(Refusal):
                emit_generic.GenericImage(image, module="mem_top")
            with self.assertRaises(Refusal):
                ir.inventory(image, module="mem_top", emitter="generic",
                             sha256=digest)
        with self.assertRaises(ValueError):
            generic_xcheck._Netlist(payload, "mem_top")
        net = generic_xcheck._Netlist(payload, "mem_top",
                                      memory_blackbox=["memrd"])
        self.assertEqual([f for f, _, _ in net.abstract], ["abstract_m0_data"])

    def test_golden_evaluator_values_through_xcheck_cell(self):
        net = generic_xcheck._Netlist(
            json.loads(ALL_CELLS.read_text(encoding="utf-8")), MODULE)
        env = _xcheck_env(net)

        def put(net_id: int, bit: int) -> None:
            _, field, idx = net.producers[net_id]
            env[field][idx] = bit

        def value(name: str) -> list[int]:
            net.memo = {}  # cell() caches per vector
            return net.cell(name, env, frozenset())

        # `$reduce_bool` is |A over the 2-bit A at nets [4, 5].
        put(4, 0), put(5, 0)
        self.assertEqual(value("c_reduce_bool"), [0])
        put(5, 1)
        self.assertEqual(value("c_reduce_bool"), [1])

        # Signed compare: A = 0b1111 (-1), B = 0 -> lt true, ult false.
        for net_id in range(4, 8):
            put(net_id, 1)
        for net_id in range(8, 12):
            put(net_id, 0)
        self.assertEqual(value("c_lt"), [1])
        self.assertEqual(value("c_ult"), [0])

        # `$pmux` arms are [b_i (nets 8..11), a_i (nets 4..7)] with
        # S = [s_i (12), rst_ni (13)]: backmost asserted select wins.
        for net_id in range(4, 8):
            put(net_id, 0)
        for net_id in range(8, 12):
            put(net_id, 1)
        put(12, 1), put(13, 1)
        self.assertEqual(value("c_pmux"), [0, 0, 0, 0])  # a_i, not b_i
        put(13, 0)
        self.assertEqual(value("c_pmux"), [1, 1, 1, 1])  # first arm b_i


if __name__ == "__main__":
    unittest.main()
