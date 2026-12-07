"""issue #2 final: port-based control/data classification (Python, additive).

The emitter's generated Lean, checks and the original cone table stay frozen.
This module pins the new classification view and the invariant that no control
cone reaches a data atom (including EDP=1, where ``data_o`` legitimately does).
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NETLIST8 = (ROOT / "examples" / "prim_arbiter_wide" / "data" /
            "prim_arbiter_ppc_n8_edp0_dw32.json")
NETLIST4 = (ROOT / "examples" / "prim_arbiter_wide" / "data" /
            "prim_arbiter_ppc_n4_edp1_dw8.json")
sys.path.insert(0, str(ROOT / "cli"))

from rtllink.cones import CONTROL_CONES, cone_inventory  # noqa: E402
from rtllink.emit_lean import (  # noqa: E402
    CONTROL_ATOM_KINDS, CONTROL_PORTS, DATA_ATOM_KINDS, DATA_PORTS,
    PORT_CLASSES, Refusal, PpcLargeImage, atom_class, atoms_in, port_class,
    split_atoms,
)

SHA8 = "5e2e8d482a1858b9c65e0e1ad8bbd9b79bdfd7e7a42df7ce2c434970c349fafa"
# Generated Lean path, frozen bit checks and data-pattern count per pinned key.
FROZEN = {
    "n4_edp1_dw8": ("lean/RTLLink/Spec/Gen/PrimArbiterPpcN4Edp1Dw8.lean",
                    190464, 6),
    "n8_edp0_dw32": ("lean/RTLLink/Spec/Gen/PrimArbiterPpcN8Edp0.lean",
                     19922944, 1),
}


class _NoVerify(PpcLargeImage):
    """Same pins/AST, but skip the 19.9M-bit concrete verification."""

    def _verify(self) -> None:
        _, self.checks, self.data_patterns = FROZEN[self.key]


def by_name(result: dict) -> dict:
    return {cone["name"]: cone for cone in result["cones"]}


class PortClassificationTests(unittest.TestCase):
    def test_port_table_is_pinned(self):
        self.assertEqual(PORT_CLASSES, {
            "clk_i": "control", "rst_ni": "control", "req_chk_i": "control",
            "req_i": "control", "sel_i": "control", "ready_i": "control",
            "data_i": "data", "data_o": "data",
        })
        self.assertEqual(CONTROL_PORTS,
                         frozenset(p for p, c in PORT_CLASSES.items()
                                   if c == "control"))
        self.assertEqual(DATA_PORTS,
                         frozenset(p for p, c in PORT_CLASSES.items()
                                   if c == "data"))
        self.assertEqual(CONTROL_ATOM_KINDS & DATA_ATOM_KINDS, frozenset())

    def test_port_class_fails_closed(self):
        for port in sorted(CONTROL_PORTS):
            self.assertEqual(port_class(port), "control")
        for port in sorted(DATA_PORTS):
            self.assertEqual(port_class(port), "data")
        for port in ("mystery_i", "", None):
            with self.subTest(port=port), self.assertRaises(Refusal):
                port_class(port)

    def test_atom_classes_and_partition(self):
        for kind in CONTROL_ATOM_KINDS:
            self.assertEqual(atom_class((kind, 0)), "control")
        for kind in DATA_ATOM_KINDS:
            self.assertEqual(atom_class((kind, 0)), "data")
        self.assertEqual(atom_class(("const", 1)), "constant")
        with self.assertRaises(Refusal):
            atom_class(("unknown", 0))
        atoms = (("const", 0), ("mask", 1), ("req", 2), ("ready",),
                 ("arb_req", 3), ("data", 4))
        control, data = split_atoms(atoms)
        self.assertEqual(set(control), {("mask", 1), ("req", 2),
                                        ("ready",), ("arb_req", 3)})
        self.assertEqual(data, (("data", 4),))


class ControlConeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        # Full verification is fast for N4/EDP1 (190464 checks) and exercises
        # the control_ast guard on the real emitter path.
        cls.image4 = PpcLargeImage("n4_edp1_dw8")

    def test_n8_control_cones_have_no_data_atoms(self):
        result = cone_inventory(NETLIST8)
        self.assertEqual(result["sha256"], SHA8)
        self.assertEqual(result["control_cones"], list(CONTROL_CONES))
        cones = by_name(result)
        self.assertEqual(set(CONTROL_CONES) <= set(cones), True)
        for name in CONTROL_CONES:
            with self.subTest(cone=name):
                self.assertEqual(cones[name]["data_atoms"], ())
                self.assertTrue(cones[name]["control_atoms"])
        # N8/EDP0 has no data path: data_o is the all-ones constant.
        self.assertEqual(cones["data_o"]["data_atoms"], ())
        self.assertEqual(cones["data_o"]["atoms"], (("const", 1),))

    def test_n4_data_o_is_the_only_data_cone(self):
        result = cone_inventory(NETLIST4, key="n4_edp1_dw8")
        cones = by_name(result)
        for name in CONTROL_CONES:
            with self.subTest(cone=name):
                self.assertEqual(cones[name]["data_atoms"], ())
                self.assertFalse(any(atom[0] == "data"
                                     for atom in cones[name]["atoms"]))
        payload = cones["data_o"]
        # The shim's single data word exposes four lane bits; the select atoms
        # stay control and are deliberately not erased from the data cone.
        self.assertEqual(payload["data_atoms"],
                         tuple(("data", i) for i in range(4)))
        self.assertTrue(any(atom[0] == "mask" for atom in payload["control_atoms"]))
        self.assertTrue(any(atom[0] == "req" for atom in payload["control_atoms"]))

    def test_inventory_json_is_a_deterministic_superset(self):
        for path, key in ((NETLIST8, "n8_edp0_dw32"),
                          (NETLIST4, "n4_edp1_dw8")):
            with self.subTest(key=key):
                first = cone_inventory(path, key=key)
                second = cone_inventory(path, key=key)
                self.assertEqual(json.dumps(first, sort_keys=True),
                                 json.dumps(second, sort_keys=True))
                for cone in first["cones"]:
                    self.assertIn("control_atoms", cone)
                    self.assertIn("data_atoms", cone)
                    self.assertEqual(set(cone["control_atoms"]) &
                                     set(cone["data_atoms"]), set())
        proc = subprocess.run(
            [sys.executable, "-m", "rtllink.cones", "--json", str(NETLIST4),
             "--key", "n4_edp1_dw8"], cwd=ROOT, capture_output=True, text=True,
            timeout=60, env={**os.environ, "PYTHONPATH": str(ROOT / "cli")})
        self.assertEqual(proc.returncode, 0, proc.stderr[-500:])
        expected = json.dumps(cone_inventory(NETLIST4, key="n4_edp1_dw8"),
                              sort_keys=True, separators=(",", ":"))
        self.assertEqual(hashlib.sha256(proc.stdout.strip().encode()).hexdigest(),
                         hashlib.sha256(expected.encode()).hexdigest())

    def test_control_ast_refuses_data_at_edp1(self):
        image = self.image4
        self.assertEqual(image.checks, FROZEN["n4_edp1_dw8"][1])
        with self.assertRaises(Refusal):
            image.control_ast(image.ports["data_o"]["bits"][0])
        # With a fresh memo the role guard also refuses at the source; a
        # memoised data cone is instead caught by control_ast's postcondition.
        image.ast_memo = {}
        with self.assertRaises(Refusal):
            image.bit_ast(image.ports["data_o"]["bits"][0], frozenset(),
                          role="control")
        ast = image.control_ast(image.ports["gnt_o"]["bits"][0])
        self.assertFalse(split_atoms(atoms_in(ast))[1])


class EmitterFreezeTests(unittest.TestCase):
    def test_generated_lean_and_checks_are_byte_frozen(self):
        for key, (relative, checks, patterns) in FROZEN.items():
            with self.subTest(key=key):
                image = _NoVerify(key, Path(MRB_JSON[key]))
                self.assertEqual(image.report()["checks"], checks)
                self.assertEqual(image.report()["data_patterns"], patterns)
                self.assertEqual(image.text(), (ROOT / relative).read_text())

    def test_lean_sources_still_have_no_new_axioms(self):
        for path in (ROOT / "lean" / "RTLLink" / "Spec" / "Gen" /
                     "PrimArbiterPpcN8Edp0.lean",
                     ROOT / "lean" / "RTLLink" / "Spec" / "Gen" /
                     "PrimArbiterPpcN4Edp1Dw8.lean"):
            with self.subTest(path=path.name):
                # The generated header says "No bv_decide, no native_decide,
                # no custom axiom."; check only executable lines.
                code = "\n".join(line for line in path.read_text().splitlines()
                                 if not line.lstrip().startswith("--"))
                self.assertNotIn("native_decide", code)
                self.assertNotIn("bv_decide", code)
                self.assertNotIn("axiom", code)
                self.assertNotIn("sorry", code)


MRB_JSON = {
    "n4_edp1_dw8": NETLIST4,
    "n8_edp0_dw32": NETLIST8,
}


if __name__ == "__main__":
    unittest.main()
