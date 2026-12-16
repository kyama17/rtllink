"""issue #156 Task 5: lightweight checks for the Assume-Guarantee plan/PoC.

No Yosys or Lean is needed: the standalone PoC is exercised on its built-in
two-module hierarchy, and the plan document / DESIGN link are checked for the
honest scope markers (未実装 / 未実測 / non-claim).  Default check/gen/signoff
behaviour and frozen digests are untouched.
"""

from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import issue156_ag_poc as poc  # noqa: E402

DOC = ROOT / "docs" / "plans" / "issue-156-assume-guarantee.md"
DESIGN = ROOT / "docs" / "DESIGN.md"


class PocTests(unittest.TestCase):
    def test_demo_analysis_reports_boundary_stopped_cones(self):
        result = poc.analyze(poc.demo_document())
        self.assertEqual(result["top"], "top")
        self.assertEqual(result["module_graph"], {"top": ["child"]})
        self.assertEqual(result["modules"]["top"]["leaf_cells"], 1)
        self.assertEqual(result["modules"]["top"]["state_cells"], 0)
        self.assertEqual(result["modules"]["child"]["state_cells"], 1)
        top_cone = result["modules"]["top"]["output_cones"][0]
        self.assertEqual(top_cone["port"], "y")
        self.assertEqual(top_cone["cells"], 1)
        self.assertEqual(top_cone["boundary"],
                         ["in:inc[0]", "inst:u_child.q[0]"])
        child_cone = result["modules"]["child"]["output_cones"][0]
        self.assertEqual(child_cone["port"], "q")
        self.assertEqual(child_cone["boundary_atoms"], 0)

    def test_cli_is_deterministic_stdout_only(self):
        runs = [subprocess.run(
            [sys.executable, str(ROOT / "scripts" / "issue156_ag_poc.py")],
            cwd=ROOT, capture_output=True, text=True, timeout=60)
            for _ in range(2)]
        for proc in runs:
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(proc.stderr, "")
        self.assertEqual(runs[0].stdout, runs[1].stdout)
        payload = json.loads(runs[0].stdout)
        self.assertIn("analysis", payload)
        self.assertEqual(payload["analysis"]["top"], "top")


class PlanDocTests(unittest.TestCase):
    def test_plan_documents_measured_hierarchy_and_honest_limits(self):
        self.assertTrue(DOC.is_file())
        text = DOC.read_text(encoding="utf-8")
        for token in (
                "issuecomment-7784145978",
                "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6",
                "multiple clock domains are out of scope",
                "step_refines",
                "init_refines",
                "compose",
                "Assume_M",
                "Guarantee_M",
                "module_contract",
                "hChildAssume",
                "NoCircularAssume",
                "adapted shimA",
                "未改変 upstream RTL ではない",
                "未実装",
                "未実測",
                "非主張",
                "scripts/issue156_ag_poc.py",
                "exit == 0 && TIMEOUT == 0 && UNKNOWN == 0"):
            self.assertIn(token, text)

    def test_design_links_plan(self):
        text = DESIGN.read_text(encoding="utf-8")
        self.assertIn(
            "[`docs/plans/issue-156-assume-guarantee.md`](plans/issue-156-assume-guarantee.md)",
            text)
        self.assertIn("issue #156 Task 5 前半", text)


if __name__ == "__main__":
    unittest.main()
