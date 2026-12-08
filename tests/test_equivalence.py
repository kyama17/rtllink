"""epic #14 S3: opt-in second-image boundary difference detector.

Synthetic Yosys JSON images are built in temporary directories; no Lean, no
Yosys and no changes to the checked-in examples are needed.  The CLI test uses
a copy of a checked-in pinned image (never modifies it).

Run with:  python3 -m unittest tests.test_equivalence -v
"""

from __future__ import annotations

import copy
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod                 # noqa: E402
from rtllink import equivalence as eq_mod          # noqa: E402
from rtllink.config import ConfigError             # noqa: E402

WIDE_DESIGN = ROOT / "examples" / "prim_arbiter_wide" / "design.toml"
WIDE_IMAGE = (ROOT / "examples" / "prim_arbiter_wide" / "data"
              / "prim_arbiter_ppc_n4_edp1_dw8.json")


def ports(inputs=None, outputs=None):
    return {
        **(inputs or {"a": {"direction": "input", "bits": [0]},
                      "b": {"direction": "input", "bits": [1]},
                      "s": {"direction": "input", "bits": [2]}}),
        **(outputs or {"y": {"direction": "output", "bits": [3]}}),
    }


def mux(a=(0,), b=(1,), s=(2,), y=(3,)):
    return {"m": {"type": "$mux", "hide_name": 1, "parameters": {},
                  "attributes": {},
                  "connections": {"A": list(a), "B": list(b),
                                  "S": list(s), "Y": list(y)}}}


def image(cells, *, ports_table=None, name="top"):
    return {"creator": "unit-test", "modules": {
        name: {"attributes": {}, "parameter_default_values": {},
               "ports": ports_table if ports_table is not None else ports(),
               "cells": cells, "netnames": {}}}}


def write_json(directory: Path, name: str, document: dict) -> Path:
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / name
    path.write_text(json.dumps(document, ensure_ascii=False), encoding="utf-8")
    return path


class ImageApiTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def load(self, document, name="a.json"):
        return eq_mod.load_image(write_json(self.dir, name, document))

    def test_load_image_descriptor_and_census(self):
        parsed = self.load(image(mux()))
        self.assertEqual(parsed.module, "top")
        self.assertEqual(parsed.census, {"$mux": 1})
        self.assertEqual(parsed.unsupported, [])
        self.assertEqual(parsed.descriptor()["ports"]["inputs"],
                         {"a": 1, "b": 1, "s": 1})
        self.assertEqual(parsed.descriptor()["cells"], 1)
        self.assertEqual(len(parsed.sha256), 64)

    def test_identical_images_pass_and_boundary_is_recorded(self):
        left = self.load(image(mux()))
        right = self.load(image(mux()), "b.json")
        result = eq_mod.compare(left, right, vectors=64, seed=1)
        report = eq_mod.verify_result(result)
        self.assertEqual(report["status"], "PASS")
        self.assertEqual(report["mismatches"], [])
        self.assertGreater(report["checks"], 0)
        self.assertEqual(report["observation_boundary"]["outputs"], ["y[0]"])
        self.assertEqual(report["vector_selection"]["seed"], 1)
        self.assertEqual([entry["sha256"] for entry in report["images"]],
                         [left.sha256, right.sha256])

    def test_witness_is_included_in_deterministic_selection(self):
        left = self.load(image(mux()))
        right = self.load(image(mux()), "b.json")
        witness = (1, 1, 1)
        selected, meta = eq_mod.vectors_for(3, vectors=0, seed=3,
                                            witnesses=[witness])
        self.assertIn(witness, list(selected))
        first = eq_mod.compare(left, right, vectors=0, seed=3,
                               witnesses=[witness])["report"]
        second = eq_mod.compare(left, right, vectors=0, seed=3,
                                witnesses=[witness])["report"]
        self.assertEqual(first, second)
        self.assertEqual(first["status"], "PASS")
        self.assertEqual(first["vector_selection"]["boundary_count"],
                         meta["boundary_count"])

    def test_mismatching_cell_connection_is_detected(self):
        left = self.load(image(mux()))
        right = self.load(image(mux(a=(1,), b=(0,))), "b.json")
        report = eq_mod.compare(left, right, vectors=32)["report"]
        self.assertEqual(report["status"], "FAIL")
        self.assertGreater(len(report["mismatches"]), 0)
        self.assertEqual(report["mismatches"][0]["boundary"], "out:y[0]")
        self.assertNotEqual(report["mismatches"][0]["left"],
                            report["mismatches"][0]["right"])

    def test_logic_and_uses_truth_values_of_multi_bit_inputs(self):
        table = ports(
            {"a": {"direction": "input", "bits": [0]},
             "b": {"direction": "input", "bits": [1]},
             "c": {"direction": "input", "bits": [2]}},
            {"y": {"direction": "output", "bits": [4]}})

        def logical(a_bits):
            return {"g": {"type": "$logic_and", "connections": {
                "A": list(a_bits), "B": [1], "Y": [4]}}}

        left = self.load(image(logical((0, 2)), ports_table=table))
        right = self.load(image(logical((0, 0)), ports_table=table), "b.json")
        # Input-only witness (a=0, b=1, c=1): left is true (A[1]=1), right is
        # false.  Reading only A[0] would wrongly report PASS.
        witness = (0, 1, 1)
        report = eq_mod.compare(left, right, vectors=0, seed=1,
                                witnesses=[witness])["report"]
        self.assertEqual(report["status"], "FAIL")
        self.assertIn("out:y[0]", [m["boundary"] for m in report["mismatches"]])
        self.assertEqual(eq_mod.compare(left, left, vectors=0, seed=1,
                                        witnesses=[witness])["report"]["status"],
                         "PASS")

    def test_register_next_state_is_part_of_the_boundary(self):
        table = ports(
            {"a": {"direction": "input", "bits": [0]},
             "s": {"direction": "input", "bits": [1]}},
            {"y": {"direction": "output", "bits": [4]}})
        cells = {
            "r": {"type": "$dff", "connections": {"D": [5], "Q": [4]}},
            "m": {"type": "$mux", "connections": {
                "A": [0], "B": [4], "S": [1], "Y": [5]}},
        }
        left = self.load(image(cells, ports_table=table))
        right = self.load(image({
            **cells,
            "m": {"type": "$mux", "connections": {
                "A": [4], "B": [0], "S": [1], "Y": [5]}},
        }, ports_table=table), "b.json")
        report = eq_mod.compare(left, right, vectors=32)["report"]
        self.assertEqual(report["status"], "FAIL")
        self.assertIn("reg:[0][0]", [m["boundary"] for m in report["mismatches"]])

    def test_state_map_permits_register_reordering(self):
        table = ports(
            {"a": {"direction": "input", "bits": [0]},
             "s": {"direction": "input", "bits": [1]}},
            {"y": {"direction": "output", "bits": [4]}})
        cells = {
            "r": {"type": "$dff", "connections": {"D": [5], "Q": [4]}},
            "m": {"type": "$mux", "connections": {
                "A": [0], "B": [4], "S": [1], "Y": [5]}},
        }
        left = self.load(image(cells, ports_table=table))
        right = self.load(image({
            "a_reg": {"type": "$dff", "connections": {"D": [5], "Q": [4]}},
            "m": cells["m"],
        }, ports_table=table), "b.json")
        self.assertEqual(eq_mod.compare(left, right, vectors=16)["report"]["status"],
                         "PASS")
        self.assertEqual(eq_mod.compare(left, right, vectors=16,
                                        state_map=[(0, 1)])["report"]["status"],
                         "FAIL")  # out-of-range mapping fails closed

    def test_unsupported_cell_is_not_a_silent_pass(self):
        left = self.load(image({"add": {"type": "$add", "connections": {
            "A": [0], "B": [1], "Y": [3]}}}))
        right = self.load(image(mux()), "b.json")
        report = eq_mod.compare(left, right)["report"]
        self.assertEqual(report["status"], "UNSUPPORTED")
        self.assertEqual(report["checks"], 0)
        self.assertTrue(any("unsupported" in item for item in report["unsupported"]))

    def test_non_two_state_literal_is_unsupported(self):
        document = image({"m": {"type": "$mux", "connections": {
            "A": ["x"], "B": [1], "S": [2], "Y": [3]}}})
        parsed = self.load(document)
        self.assertEqual(eq_mod.compare(parsed, parsed)["report"]["status"],
                         "UNSUPPORTED")

    def test_combinational_cycle_is_unsupported(self):
        cells = {"m": {"type": "$mux", "connections": {
            "A": [0], "B": [1], "S": [3], "Y": [3]}}}
        parsed = self.load(image(cells))
        self.assertEqual(eq_mod.compare(parsed, parsed)["report"]["status"],
                         "UNSUPPORTED")

    def test_interface_mismatch_fails_with_zero_checks(self):
        left = self.load(image(mux()))
        right = self.load(image(mux(), ports_table=ports(
            outputs={"y": {"direction": "output", "bits": [3, 0]}})), "b.json")
        report = eq_mod.compare(left, right)["report"]
        self.assertEqual(report["status"], "FAIL")
        self.assertTrue(report["reason"].startswith("interface_mismatch:"))
        self.assertEqual(report["checks"], 0)

    def test_exhaustive_limit_declares_exhaustiveness(self):
        left = self.load(image(mux()))
        right = self.load(image(mux()), "b.json")
        report = eq_mod.compare(left, right, exhaustive_limit=16)["report"]
        self.assertTrue(report["vector_selection"]["exhaustive"])
        self.assertEqual(report["vector_selection"]["selected"], 8)

    def test_result_digest_detects_tampering(self):
        left = self.load(image(mux()))
        result = eq_mod.compare(left, left, vectors=8)
        self.assertEqual(eq_mod.verify_result(result),
                         result["report"])
        bad = copy.deepcopy(result)
        bad["report"]["status"] = "PASS"
        bad["report"]["checks"] = 999
        with self.assertRaises(ConfigError) as caught:
            eq_mod.verify_result(bad)
        self.assertIn("digest mismatch", str(caught.exception))

    def test_skip_result_is_visible(self):
        parsed = self.load(image(mux()))
        report = eq_mod.verify_result(eq_mod.skipped_result(parsed))
        self.assertEqual(report["status"], "SKIP")
        self.assertEqual(report["checks"], 0)

    def test_bad_image_is_config_error(self):
        with self.assertRaises(ConfigError):
            eq_mod.load_image(self.dir / "missing.json")
        broken = self.dir / "broken.json"
        broken.write_text("{}", encoding="utf-8")
        with self.assertRaises(ConfigError):
            eq_mod.load_image(broken)


class EquivalenceCliTests(unittest.TestCase):
    def tearDown(self):
        if hasattr(self, "tmp"):
            self.tmp.cleanup()

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)

    def run_cli(self, *argv):
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            code = cli_mod.main(["equivalence", *argv])
        return code, out.getvalue(), err.getvalue()

    def test_json_is_one_object_and_no_against_is_skip(self):
        code, out, err = self.run_cli(str(WIDE_DESIGN), "--json")
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        payload = json.loads(out)  # no human lines around the JSON object
        self.assertEqual(payload["report"]["status"], "SKIP")
        self.assertIn("warnings", payload)
        self.assertEqual(len(payload["digest"]), 64)

    def test_identical_copy_passes_and_mutated_copy_fails(self):
        second = self.dir / "second.json"
        second.write_bytes(WIDE_IMAGE.read_bytes())
        code, out, err = self.run_cli(
            str(WIDE_DESIGN), "--against", str(second), "--json")
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        payload = json.loads(out)
        self.assertEqual(payload["report"]["status"], "PASS")
        self.assertGreater(payload["report"]["checks"], 0)

        document = json.loads(WIDE_IMAGE.read_text(encoding="utf-8"))
        module = document["modules"]["prim_arbiter_ppc"]
        module["ports"]["data_o"]["bits"] = ["0"] * 8
        second.write_text(json.dumps(document), encoding="utf-8")
        code, out, err = self.run_cli(
            str(WIDE_DESIGN), "--against", str(second), "--json")
        self.assertEqual(code, 1)
        self.assertEqual(err, "")
        self.assertEqual(json.loads(out)["report"]["status"], "FAIL")

    def test_unsupported_second_image_exit_one(self):
        second = write_json(self.dir, "second.json",
                            image({"add": {"type": "$add", "connections": {
                                "A": [0], "B": [1], "Y": [3]}}}))
        code, out, _ = self.run_cli(
            str(WIDE_DESIGN), "--against", str(second), "--json")
        self.assertEqual(code, 1)
        self.assertEqual(json.loads(out)["report"]["status"], "UNSUPPORTED")

    def test_missing_second_image_is_config_exit_two(self):
        code, out, err = self.run_cli(
            str(WIDE_DESIGN), "--against", str(self.dir / "missing.json"))
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertTrue(err.startswith("error: "))
        self.assertNotIn("\n", err.rstrip("\n"))
        self.assertIn("netlist image", err)

    def test_parser_registers_subcommand(self):
        args = cli_mod.build_parser().parse_args(
            ["equivalence", "design.toml", "--against", "second.json", "--json"])
        self.assertEqual(args.func, cli_mod.cmd_equivalence)
        self.assertEqual(args.against, "second.json")


if __name__ == "__main__":
    unittest.main()
