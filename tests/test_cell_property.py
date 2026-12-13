"""Issue #123: property test over every supported combinational cell.

For random assignments (including multi-bit truth values, signed operands and
one-hot / multi-select pmux), the values produced by the table-derived Python
evaluator are compared with Lean ``#eval`` of the *emitted* model's ``probe``.
The image is the checked-in ``all_cells.json`` plus the derived multi-bit logic
(#114) and axil-style pmux (#119) cells, so every cell declared in
``cell_semantics.COMB_CELLS`` participates in every vector; the four sequential
cells are compared as the probe's next-state words.

Lean-dependent checks use the shared ``_lake_ready()`` guard.  The explicit
truth-value cases are also checked without Lean, so they gate table regressions
in environments without Lake.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_cell_property -v
"""

from __future__ import annotations

import json
import os
import random
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cell_semantics  # noqa: E402
from rtllink import emit_generic  # noqa: E402
from rtllink import generic_xcheck  # noqa: E402
from tests.test_generic_emitter import ALL_CELLS, MODULE, _lake_ready  # noqa: E402
from tests.test_issue114 import logic_image  # noqa: E402
from tests.test_issue119 import pmux_image  # noqa: E402

_VECTORS = 8


def augmented_image(tmp: Path) -> Path:
    """``all_cells`` + 1x8-bit logic cells + axil-shaped pmux (no new JSON)."""
    payload = json.loads(ALL_CELLS.read_text(encoding="utf-8"))
    mod = payload["modules"][MODULE]
    logic = json.loads(logic_image(tmp).read_text(encoding="utf-8"))["modules"][MODULE]
    pmux = json.loads(pmux_image(tmp).read_text(encoding="utf-8"))["modules"][MODULE]
    for name in ("c_logic_and_multi", "c_logic_or_multi"):
        mod["cells"][name] = logic["cells"][name]
        mod["ports"]["o_" + name[2:]] = logic["ports"]["o_" + name[2:]]
    name = "c_pmux_axil"
    mod["cells"][name] = pmux["cells"][name]
    for port in ("o_pmux_axil",):
        mod["ports"][port] = pmux["ports"][port]
        mod["netnames"][port] = pmux["netnames"][port]
    image = tmp / "all_cells_property.json"
    image.write_text(json.dumps(payload), encoding="utf-8")
    return image


def _net(image: Path) -> generic_xcheck._Netlist:
    data = json.loads(image.read_text(encoding="utf-8"))
    return generic_xcheck._Netlist(data, MODULE)


def _init_state(net: generic_xcheck._Netlist) -> dict[str, int]:
    """The emitted model's ``init`` value for every register."""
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


def vectors(net: generic_xcheck._Netlist) -> list[dict[str, int]]:
    rng = random.Random(123123)
    fields = [f for f, _, _ in net.inputs]
    # Explicit cases first: high-bit-only truthiness, multi-select pmux,
    # non-zero 2-bit reduce_bool; then random width/sign/select combinations.
    cases = [
        {f: 0 for f in fields},
        {"a_i": 3, "b_i": 0b1010, "s_i": 1, "en_i": 1, "rst_ni": 1},
        {"a_i": 0, "b_i": 8, "s_i": 0, "en_i": 0, "rst_ni": 0},
        {"a_i": 2, "b_i": 15, "s_i": 1, "en_i": 1, "rst_ni": 0},
    ]
    out = []
    for case in cases:
        values = {f: rng.getrandbits(w) for f, w, _ in net.inputs}
        values.update(case)
        out.append(values)
    while len(out) < _VECTORS:
        out.append({f: rng.getrandbits(w) for f, w, _ in net.inputs})
    return out


class ExplicitSemanticsTests(unittest.TestCase):
    """Hard-coded expectations: a wrong table cannot satisfy these by itself."""

    def test_every_comb_cell_participates(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-123-cover-") as tmp:
            net = _net(augmented_image(Path(tmp)))
            covered = {c["type"] for c in net.cells.values()
                       if c["type"].startswith("$")
                       and not cell_semantics.is_seq(c["type"])}
            self.assertEqual(covered, cell_semantics.COMB_CELLS)

    def test_truthiness_reduce_and_pmux_backmost_wins(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-123-explicit-") as tmp:
            net = _net(augmented_image(Path(tmp)))
            state = _init_state(net)
            vecs = vectors(net)
            # v2: only bit 3 of B is set; A = s_i = 0.
            out = net.evaluate(state, vecs[2])["out"]
            self.assertEqual(out["o_logic_and_multi"], 0)
            self.assertEqual(out["o_logic_or_multi"], 1)
            self.assertEqual(out["o_c_reduce_bool"], 0)
            # v3: A[1:0] = 2 is a non-zero word -> truth reduction is 1.
            out = net.evaluate(state, vecs[3])["out"]
            self.assertEqual(out["o_c_reduce_bool"], 1)
            # v1: c_pmux S = [s_i, rst_ni] = [1, 1]; arms are [b_i, a_i], so
            # the backmost asserted select wins and Y = a_i = 3, not b_i.
            out = net.evaluate(state, vecs[1])["out"]
            self.assertEqual(out["o_c_pmux"], 3)
            self.assertNotEqual(out["o_c_pmux"], vecs[1]["b_i"] & 0xF)


class LeanEvalPropertyTests(unittest.TestCase):
    def test_python_evaluator_matches_lean_eval_for_every_cell(self):
        if not _lake_ready():
            self.skipTest("lake env lean unavailable")
        with tempfile.TemporaryDirectory(prefix="rtllink-123-property-") as tmp:
            tmp = Path(tmp)
            image = augmented_image(tmp)
            im = emit_generic.GenericImage(image, module=MODULE)
            net = _net(image)
            state = _init_state(net)
            ns = im.namespace
            outputs = [field for field, _, _ in net.outputs]
            # `probe` yields next-state words first, then output words (same
            # order as crosscheck.run).
            reg_base = len(net.regs)
            order = reg_base + len(outputs)
            self.assertGreaterEqual(len(outputs), len(cell_semantics.COMB_CELLS))
            env = dict(os.environ, LAKE_JOBS="1")
            elan = str(Path.home() / ".elan" / "bin")
            if elan not in env.get("PATH", ""):
                env["PATH"] = f"{elan}:{env.get('PATH', '')}"
            for index, values in enumerate(vectors(net)):
                with self.subTest(vector=index):
                    result = net.evaluate(state, values)
                    # probe = [step s i, out s i]: the first words are the
                    # *next* state, then the combinational / output words.
                    wanted = ([result["state"][r["field"]] for r in net.regs]
                              + [result["out"][f] for f in outputs])
                    literal = generic_xcheck._input_literal(net, values)
                    lines = [im.text()]
                    lines += [f"#eval ({ns}.probe {ns}.init {literal}).getD {i} 0"
                              for i in range(order)]
                    probe = tmp / "Property.lean"
                    probe.write_text("\n".join(lines) + "\n", encoding="utf-8")
                    outcome = generic_xcheck._run_probe(probe, env, ROOT, 600)
                    self.assertEqual(outcome["status"], "OK",
                                     outcome.get("message", ""))
                    got = [int(v) for v in outcome["values"]]
                    self.assertEqual(got, wanted,
                                     f"vector {index}: Lean {got} != Python {wanted}")
                    # The hard-coded cases must also hold on the Lean side.
                    if index == 1:
                        self.assertEqual(got[reg_base + outputs.index("o_c_pmux")], 3)
                    if index == 2:
                        self.assertEqual(got[reg_base + outputs.index("o_logic_or_multi")], 1)
                        self.assertEqual(got[reg_base + outputs.index("o_logic_and_multi")], 0)


if __name__ == "__main__":
    unittest.main()
