"""issue #156 Task 2: lightweight checks for the JSON<->Lean 1-step PoC/plan.

No Yosys, z3 or Lean is required by default: pure translation tests run on
the pinned issue101_counter JSON/Lean files, the missing-tool path is checked
fail-closed, and the real-tool test is skipped unless Yosys and z3 are
available (or pointed to by RTLLINK_YOSYS / RTLLINK_Z3).  Default
check/gen/signoff behaviour and frozen digests are untouched.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import issue156_json_lean_poc as poc  # noqa: E402

DOC = ROOT / "docs" / "plans" / "issue-156-json-lean-validation.md"
DESIGN = ROOT / "docs" / "DESIGN.md"
SCRIPT = ROOT / "scripts" / "issue156_json_lean_poc.py"
JSON = ROOT / "examples" / "issue101_counter" / "data" / "counter_yosys.json"
LEAN = ROOT / "examples" / "issue101_counter" / "gen" / "CounterYosys.lean"

JSON_SHA = "23c3e5f2faff7113541dfa8f47277b13b19fa07eed64234ebef0a347d562ca60"
LEAN_SHA = "866ec3dddac6c0a71b3c0d3554d7de34e32c5c1b935f4fd14ef7f71d1a21704b"


class PurePocTests(unittest.TestCase):
    def setUp(self):
        self.mapping = poc.load_mapping(JSON, "counter")
        self.lean_text = LEAN.read_text(encoding="utf-8")

    def test_mapping_matches_pinned_counter(self):
        self.assertEqual(self.mapping["module"], "counter")
        self.assertEqual(set(self.mapping["states"]), {"r_q"})
        self.assertEqual(self.mapping["states"]["r_q"],
                         {"name": "q", "width": 4})
        self.assertEqual(set(self.mapping["inputs"]),
                         {"clk", "en", "rst_n"})
        self.assertEqual(self.mapping["outputs"],
                         {"q": {"name": "q", "width": 4}})
        self.assertEqual(poc.sha256(JSON), JSON_SHA)
        self.assertEqual(poc.sha256(LEAN), LEAN_SHA)

    def test_step_and_out_translate_to_smt2_queries(self):
        fields = poc.parse_def_fields(
            self.lean_text, "step", self.mapping, "|s0|")
        self.assertEqual(set(fields), {"r_q"})
        body = fields["r_q"]
        self.assertIn("bvadd", body)
        self.assertIn("ite", body)
        self.assertIn("|counter_n q|", body)
        step_assertions, expected = poc.build_step_query(
            self.mapping, self.lean_text)
        self.assertEqual(expected, "unsat")
        self.assertTrue(any("|counter_t|" in line for line in step_assertions))
        self.assertEqual(step_assertions[-1], "(check-sat)")

        out_fields = poc.parse_def_fields(
            self.lean_text, "out", self.mapping, "|s0|")
        self.assertEqual(set(out_fields), {"q"})
        out_assertions, out_expected = poc.build_out_query(
            self.mapping, self.lean_text)
        self.assertEqual(out_expected, "unsat")
        self.assertEqual(out_assertions[-1], "(check-sat)")

    def test_sabotage_flips_first_one_bit_literal(self):
        mutated = poc.sabotage_lean(self.lean_text)
        self.assertNotEqual(mutated, self.lean_text)
        self.assertEqual(mutated.count("== 0#1"),
                         self.lean_text.count("== 0#1") + 1)
        with self.assertRaises(poc.PocError):
            poc.sabotage_lean("no literals here")

    def test_unsupported_lean_subset_fails_closed(self):
        for expr in (
                "((((s.r_q))).getLsbD 0)",
                "(BitVec.extractLsb' 0 1 s.r_q)",
                "((((s.r_q))) <<< 1)",
                "unknown_name"):
            with self.subTest(expr=expr):
                with self.assertRaises(poc.PocError):
                    poc.ExprParser(expr, self.mapping, "|s0|").parse()

    def test_cli_missing_tool_is_fail_closed(self):
        proc = subprocess.run(
            [sys.executable, str(SCRIPT),
             "--json", str(JSON), "--lean", str(LEAN),
             "--yosys", "/nonexistent/rtllink-yosys",
             "--z3", "/nonexistent/rtllink-z3"],
            cwd=ROOT, capture_output=True, text=True, timeout=60)
        self.assertEqual(proc.returncode, 2)
        self.assertEqual(proc.stdout, "")
        self.assertIn("tool not found", proc.stderr)

    def test_verify_rejects_missing_executable(self):
        with self.assertRaises(poc.PocError):
            poc.verify(JSON, LEAN, module="counter",
                       yosys="/nonexistent/rtllink-yosys",
                       z3="/nonexistent/rtllink-z3")


class OptInToolTests(unittest.TestCase):
    @classmethod
    def _tools(cls):
        yosys = os.environ.get("RTLLINK_YOSYS") or shutil.which("yosys")
        z3 = os.environ.get("RTLLINK_Z3") or shutil.which("z3")
        if not yosys or not z3:
            raise unittest.SkipTest(
                "opt-in: yosys/z3 not available (set RTLLINK_YOSYS/RTLLINK_Z3)")
        return yosys, z3

    def test_counter_step_out_unsat_when_tools_available(self):
        yosys, z3 = self._tools()
        result = poc.verify(JSON, LEAN, module="counter",
                            yosys=yosys, z3=z3, sabotage=True)
        self.assertEqual(result["status"], "pass")
        self.assertEqual(result["checks"]["step"]["actual"], "unsat")
        self.assertEqual(result["checks"]["out"]["actual"], "unsat")
        self.assertIs(result["sabotage"]["detected"], True)
        self.assertEqual(result["sabotage"]["step"], "sat")
        self.assertEqual(result["image_sha256"], JSON_SHA)
        self.assertEqual(result["lean_sha256"], LEAN_SHA)
        self.assertIs(result["lean_kernel_checked"], False)


class PlanDocTests(unittest.TestCase):
    def test_plan_documents_measurements_comparison_and_limits(self):
        self.assertTrue(DOC.is_file())
        text = DOC.read_text(encoding="utf-8")
        for token in (
                "issuecomment-7789586927",
                "write_smt2",
                "async2sync",
                "dffunmap",
                "Unsupported cell type $adff",
                "0.71+164",
                "0.48+80",
                "47 標準セル = COMB 40 + SEQ 7",
                "47 セル",
                "4.15.5",
                "4.13.4",
                "23c3e5f2faff7113541dfa8f47277b13b19fa07eed64234ebef0a347d562ca60",
                "866ec3dddac6c0a71b3c0d3554d7de34e32c5c1b935f4fd14ef7f71d1a21704b",
                "scripts/issue156_json_lean_poc.py",
                "(A) JSON",
                "(B) emitter",
                "B1",
                "B2",
                "B3",
                "未実測",
                "非主張",
                "TCB は縮小されていない",
                "exit == 0 && TIMEOUT == 0 && UNKNOWN == 0"):
            self.assertIn(token, text)

    def test_design_links_plan(self):
        text = DESIGN.read_text(encoding="utf-8")
        self.assertIn(
            "[`docs/plans/issue-156-json-lean-validation.md`]"
            "(plans/issue-156-json-lean-validation.md)",
            text)
        self.assertIn("issue #156 Task 2 中長期", text)


if __name__ == "__main__":
    unittest.main()
