"""Issue #178: guard the documentation workflow's PR build / main-only deploy.

The code-to-doc reconciliation requested by issue #178 (CLI flags, design.toml
keys/emitters, SVA operators, version/Lean pins, command examples and doc
numbers) is already implemented in ``tests/test_issue126.py`` by #126, and
``docs.yml`` already builds on pull requests.  This file only adds the small
missing regression guard for the workflow contract so the PR build cannot be
dropped and deployment cannot accidentally run on a PR or manual dispatch.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_docs_sync -v
"""

from __future__ import annotations

import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS_WORKFLOW = ROOT / ".github" / "workflows" / "docs.yml"


def top_level_block(text: str, key: str) -> str:
    """Return the indented YAML block under a two-space top-level key."""
    lines = text.splitlines()
    start = lines.index(f"  {key}:")
    body: list[str] = []
    for line in lines[start + 1:]:
        if line and not line.startswith("    "):
            break
        body.append(line)
    return "\n".join(body)


def job_block(text: str, name: str) -> str:
    return top_level_block(text, name)


class DocsWorkflowContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.text = DOCS_WORKFLOW.read_text(encoding="utf-8")
        cls.on_section = cls.text.split("\njobs:", 1)[0]
        cls.build = job_block(cls.text, "build")
        cls.deploy = job_block(cls.text, "deploy")

    def test_pull_request_triggers_build_for_docs_changes(self):
        pull = top_level_block(self.on_section, "pull_request")
        self.assertTrue(pull, "docs.yml: missing pull_request trigger")
        self.assertIn("docs/**", pull)
        self.assertIn("zensical.toml", pull)

    def test_build_runs_zensical_clean_on_pr(self):
        # --clean --strict contains the issue's required --clean.
        self.assertRegex(
            self.build,
            r"(?m)^\s+run:\s+zensical build --clean(?:\s|$)",
            "docs.yml: build job does not run `zensical build --clean`",
        )

    def test_deploy_depends_on_build_and_only_runs_on_main_push(self):
        self.assertRegex(self.deploy, r"(?m)^\s+needs:\s*build\s*$")
        condition = re.search(r"(?m)^\s+if:\s*(.+?)\s*$", self.deploy)
        self.assertIsNotNone(condition, "docs.yml: deploy has no condition")
        expr = condition.group(1)
        self.assertIn("github.event_name == 'push'", expr)
        self.assertNotIn("pull_request", expr)
        self.assertNotIn("workflow_dispatch", expr)


if __name__ == "__main__":
    unittest.main()
