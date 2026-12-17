"""Issue #178/#181: guard the documentation workflow's PR build / main-only deploy.

The code-to-doc reconciliation requested by issue #178 (CLI flags, design.toml
keys/emitters, SVA operators, version/Lean pins, command examples and doc
numbers) is already implemented in ``tests/test_issue126.py`` by #126, and
``docs.yml`` already builds on pull requests.  This file guards the workflow
contract so the PR build cannot be dropped, deployment cannot accidentally run
on a PR or manual dispatch, and deployment stays restricted to pushes to main.

Issue #181 strengthens the guard so it actually checks the deploy condition's
``github.ref == 'refs/heads/main'``, the ``on.push.branches`` main-only
constraint, and both ``--clean`` and ``--strict`` on the build command.  The
same effective checker is exercised against mutated copies of the workflow in
temporary files to prove that each regression makes it fail.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_docs_sync -v
"""

from __future__ import annotations

import re
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS_WORKFLOW = ROOT / ".github" / "workflows" / "docs.yml"


def top_level_block(text: str, key: str) -> str:
    """Return the indented YAML block under a two-space top-level key."""
    lines = text.splitlines()
    marker = f"  {key}:"
    if marker not in lines:
        return ""
    start = lines.index(marker)
    body: list[str] = []
    for line in lines[start + 1:]:
        if line and not line.startswith("    "):
            break
        body.append(line)
    return "\n".join(body)


def job_block(text: str, name: str) -> str:
    return top_level_block(text, name)


def push_branches(on_section: str) -> list[str]:
    """Return the branch list under ``on.push.branches`` (supports block lists)."""
    push = top_level_block(on_section, "push")
    if not push:
        return []
    branches: list[str] = []
    in_branches = False
    branches_indent = 0
    for line in push.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        indent = len(line) - len(line.lstrip(" "))
        if stripped.startswith("branches:"):
            inline = stripped[len("branches:"):].strip()
            if inline:
                if inline.startswith("[") and inline.endswith("]"):
                    values = inline[1:-1].split(",")
                    return [
                        value.strip().strip("'\"")
                        for value in values
                        if value.strip()
                    ]
                return []
            in_branches = True
            branches_indent = indent
            continue
        if in_branches:
            if indent <= branches_indent:
                in_branches = False
                continue
            if stripped.startswith("-"):
                value = stripped[1:].strip()
                if len(value) >= 2 and value[0] == value[-1] \
                        and value[0] in "'\"":
                    value = value[1:-1]
                branches.append(value)
    return branches


def build_run_commands(build: str) -> list[str]:
    commands: list[str] = []
    for line in build.splitlines():
        match = re.match(r"^\s+run:\s*(.+?)\s*$", line)
        if match:
            commands.append(match.group(1))
    return commands


def docs_workflow_violations(text: str) -> list[str]:
    """Return every violated docs-workflow contract, with actionable messages."""
    violations: list[str] = []
    on_section = text.split("\njobs:", 1)[0]

    pull = top_level_block(on_section, "pull_request")
    if not pull:
        violations.append("docs.yml: missing pull_request trigger")
    else:
        if "docs/**" not in pull:
            violations.append(
                "docs.yml: pull_request trigger must include docs/** paths")
        if "zensical.toml" not in pull:
            violations.append(
                "docs.yml: pull_request trigger must include "
                "zensical.toml paths")

    push = top_level_block(on_section, "push")
    if not push:
        violations.append("docs.yml: missing push trigger")
    else:
        branches = push_branches(on_section)
        if branches != ["main"]:
            violations.append(
                "docs.yml: on.push.branches must be exactly ['main'] "
                f"(found {branches!r})")

    build = job_block(text, "build")
    if not build:
        violations.append("docs.yml: missing build job")
    else:
        commands = build_run_commands(build)
        zensical_commands = [
            command for command in commands
            if command.split()[:2] == ["zensical", "build"]
        ]
        valid = [
            command for command in zensical_commands
            if "--clean" in command.split() and "--strict" in command.split()
        ]
        if not zensical_commands:
            violations.append(
                "docs.yml: build job must run `zensical build --clean --strict`")
        elif not valid:
            missing = [
                flag for flag in ("--clean", "--strict")
                if not any(flag in command.split()
                           for command in zensical_commands)
            ]
            if not missing:
                missing = ["--clean --strict on the same run line"]
            violations.append(
                "docs.yml: build command `zensical build` is missing required "
                f"flag(s) {', '.join(missing)} "
                "(expected `zensical build --clean --strict`)")

    deploy = job_block(text, "deploy")
    if not deploy:
        violations.append("docs.yml: missing deploy job")
    else:
        if not re.search(r"(?m)^\s+needs:\s*build\s*$", deploy):
            violations.append(
                "docs.yml: deploy job must declare `needs: build`")
        condition = re.search(r"(?m)^\s+if:\s*(.+?)\s*$", deploy)
        if condition is None:
            violations.append("docs.yml: deploy job has no `if:` condition")
        else:
            expr = condition.group(1)
            if "github.event_name == 'push'" not in expr:
                violations.append(
                    "docs.yml: deploy if condition must include "
                    "`github.event_name == 'push'`")
            if "github.ref == 'refs/heads/main'" not in expr:
                violations.append(
                    "docs.yml: deploy if condition must include "
                    "`github.ref == 'refs/heads/main'` to restrict deploy "
                    "to main pushes")
            if "pull_request" in expr:
                violations.append(
                    "docs.yml: deploy if condition must not reference "
                    "pull_request")
            if "workflow_dispatch" in expr:
                violations.append(
                    "docs.yml: deploy if condition must not reference "
                    "workflow_dispatch")
    return violations


def check_docs_workflow_text(text: str, source: str = "docs.yml") -> None:
    """Fail with all violated contracts when *text* is not a valid workflow."""
    violations = docs_workflow_violations(text)
    if violations:
        details = "\n".join(f"  - {violation}" for violation in violations)
        raise AssertionError(
            f"{source}: documentation workflow contract violated:\n{details}")


def check_docs_workflow_file(path: Path) -> None:
    """Read *path* and apply the same effective workflow contract checker."""
    check_docs_workflow_text(path.read_text(encoding="utf-8"), source=str(path))


class DocsWorkflowContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.text = DOCS_WORKFLOW.read_text(encoding="utf-8")

    def test_workflow_satisfies_contract(self):
        check_docs_workflow_file(DOCS_WORKFLOW)

    def test_pull_request_triggers_build_for_docs_changes(self):
        check_docs_workflow_file(DOCS_WORKFLOW)
        on_section = self.text.split("\njobs:", 1)[0]
        pull = top_level_block(on_section, "pull_request")
        self.assertTrue(pull, "docs.yml: missing pull_request trigger")
        self.assertIn("docs/**", pull)
        self.assertIn("zensical.toml", pull)

    def test_build_runs_zensical_clean_and_strict_on_pr(self):
        check_docs_workflow_file(DOCS_WORKFLOW)
        build = job_block(self.text, "build")
        self.assertTrue(
            any(
                command.split()[:2] == ["zensical", "build"]
                and "--clean" in command.split()
                and "--strict" in command.split()
                for command in build_run_commands(build)
            ),
            "docs.yml: build job does not run "
            "`zensical build --clean --strict`",
        )

    def test_deploy_depends_on_build_and_only_runs_on_main_push(self):
        check_docs_workflow_file(DOCS_WORKFLOW)
        deploy = job_block(self.text, "deploy")
        self.assertRegex(deploy, r"(?m)^\s+needs:\s*build\s*$")
        condition = re.search(r"(?m)^\s+if:\s*(.+?)\s*$", deploy)
        self.assertIsNotNone(condition, "docs.yml: deploy has no condition")
        expr = condition.group(1)
        self.assertIn("github.event_name == 'push'", expr)
        self.assertIn("github.ref == 'refs/heads/main'", expr)
        self.assertNotIn("pull_request", expr)
        self.assertNotIn("workflow_dispatch", expr)

    def test_push_trigger_is_main_only(self):
        check_docs_workflow_file(DOCS_WORKFLOW)
        on_section = self.text.split("\njobs:", 1)[0]
        self.assertEqual(push_branches(on_section), ["main"])


class DocsWorkflowMutationTests(unittest.TestCase):
    """Prove the effective checker rejects regressions in temporary files."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.original = DOCS_WORKFLOW.read_text(encoding="utf-8")

    def _mutate(self, old: str, new: str) -> str:
        self.assertEqual(
            self.original.count(old), 1,
            f"mutation source must occur exactly once: {old!r}",
        )
        mutated = self.original.replace(old, new, 1)
        self.assertNotEqual(mutated, self.original)
        return mutated

    def assert_workflow_rejected(self, mutated: str,
                                 expected_fragment: str) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "docs.yml"
            path.write_text(mutated, encoding="utf-8")
            with self.assertRaises(AssertionError) as ctx:
                check_docs_workflow_file(path)
        self.assertIn(expected_fragment, str(ctx.exception))

    def test_deploy_refs_heads_main_removal_is_rejected(self):
        mutated = self._mutate(
            " && github.ref == 'refs/heads/main'",
            "",
        )
        self.assert_workflow_rejected(
            mutated, "github.ref == 'refs/heads/main'")

    def test_build_strict_removal_is_rejected(self):
        mutated = self._mutate(
            "run: zensical build --clean --strict",
            "run: zensical build --clean",
        )
        self.assert_workflow_rejected(mutated, "--strict")

    def test_build_clean_removal_is_rejected(self):
        mutated = self._mutate(
            "run: zensical build --clean --strict",
            "run: zensical build --strict",
        )
        self.assert_workflow_rejected(mutated, "--clean")

    def test_push_branch_changed_from_main_is_rejected(self):
        mutated = self._mutate(
            "  push:\n    branches:\n      - main\n",
            "  push:\n    branches:\n      - develop\n",
        )
        self.assert_workflow_rejected(mutated, "on.push.branches")

    def test_push_branches_with_extra_branch_is_rejected(self):
        mutated = self._mutate(
            "  push:\n    branches:\n      - main\n",
            "  push:\n    branches:\n      - main\n      - develop\n",
        )
        self.assert_workflow_rejected(mutated, "on.push.branches")


if __name__ == "__main__":
    unittest.main()
