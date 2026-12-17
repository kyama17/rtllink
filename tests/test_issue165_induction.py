"""Issue #165 item 2: reusable induction / parameter-generalization templates.

Pins the additive Lean modules, their axiom declarations, the lightweight
bare-`lean` typecheck chain (template + issue101_counter application), CI
wiring, and the non-modification of existing contract frozen hashes and the
v0.5.12 version.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue165_induction -v
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TEMPLATE = ROOT / "lean" / "RTLLink" / "Spec" / "InductionTemplate.lean"
APPLICATIONS = ROOT / "lean" / "RTLLink" / "Spec" / "InductionApplications.lean"
CI = ROOT / ".github" / "workflows" / "ci.yml"

WHITELIST = ("propext", "Classical.choice", "Quot.sound")

TEMPLATE_THEOREMS = (
    "RTLLink.Spec.InductionTemplate.Transition.run_zero",
    "RTLLink.Spec.InductionTemplate.Transition.run_succ",
    "RTLLink.Spec.InductionTemplate.Transition.runList_nil",
    "RTLLink.Spec.InductionTemplate.Transition.runList_cons",
    "RTLLink.Spec.InductionTemplate.Transition.foldl_append",
    "RTLLink.Spec.InductionTemplate.Transition.runList_append",
    "RTLLink.Spec.InductionTemplate.Transition.foldl_invariant",
    "RTLLink.Spec.InductionTemplate.invariant_induction",
    "RTLLink.Spec.InductionTemplate.invariant_induction_list",
    "RTLLink.Spec.InductionTemplate.InvariantTemplate.holds",
    "RTLLink.Spec.InductionTemplate.InvariantTemplate.holdsList",
    "RTLLink.Spec.InductionTemplate.System.run_zero",
    "RTLLink.Spec.InductionTemplate.System.run_succ",
    "RTLLink.Spec.InductionTemplate.System.toTransition_run",
    "RTLLink.Spec.InductionTemplate.System.toTransition_runList",
    "RTLLink.Spec.InductionTemplate.Refinement.run",
    "RTLLink.Spec.InductionTemplate.Refinement.runList",
    "RTLLink.Spec.InductionTemplate.Refinement.eval_eq",
    "RTLLink.Spec.InductionTemplate.Refinement.evalList_eq",
    "RTLLink.Spec.InductionTemplate.Count.boundedInc_le",
    "RTLLink.Spec.InductionTemplate.Count.boundedInc_eq_min",
    "RTLLink.Spec.InductionTemplate.Count.iterateBoundedInc_le",
    "RTLLink.Spec.InductionTemplate.Count.iterateBoundedInc_eq_min",
    "RTLLink.Spec.InductionTemplate.Count.iterateBoundedInc_from_zero",
    "RTLLink.Spec.InductionTemplate.Count.countStep_le",
    "RTLLink.Spec.InductionTemplate.Count.wrapNext_lt",
    "RTLLink.Spec.InductionTemplate.Count.wrapNext_eq_mod",
    "RTLLink.Spec.InductionTemplate.Count.iterateWrap_lt",
    "RTLLink.Spec.InductionTemplate.Count.iterateWrap_eq_mod",
    "RTLLink.Spec.InductionTemplate.saturatingCounter_step_bound",
    "RTLLink.Spec.InductionTemplate.saturatingCounter_invariant",
    "RTLLink.Spec.InductionTemplate.saturatingCounter_all_push",
    "RTLLink.Spec.InductionTemplate.saturatingCounter_all_push_saturates",
)

APPLICATION_THEOREMS = (
    "RTLLink.Spec.InductionApplications.counter_refinement",
    "RTLLink.Spec.InductionApplications.counter_run_refinement",
    "RTLLink.Spec.InductionApplications.counter_trace_refinement",
    "RTLLink.Spec.InductionApplications.counter_finite_trace_refinement",
    "RTLLink.Spec.InductionApplications.counter_eval_eq",
)


def sha256(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def lean_bin() -> str | None:
    found = shutil.which("lean")
    if found:
        return found
    candidate = Path.home() / ".elan" / "bin" / "lean"
    return str(candidate) if candidate.exists() else None


def strip_lean_comments(text: str) -> str:
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return "\n".join(line for line in code.splitlines()
                     if not line.lstrip().startswith("--"))


def flattened(text: str) -> str:
    return " ".join(text.split())


class InductionTemplateStaticTests(unittest.TestCase):
    def test_template_and_application_define_expected_theorems(self):
        template = TEMPLATE.read_text(encoding="utf-8")
        apps = APPLICATIONS.read_text(encoding="utf-8")
        for token in (
            "theorem invariant_induction ",
            "theorem invariant_induction_list ",
            "namespace Refinement",
            "def iterateBoundedInc ",
            "theorem iterateBoundedInc_eq_min ",
            "theorem countStep_le ",
            "def wrapNext ",
            "theorem iterateWrap_eq_mod ",
        ):
            self.assertIn(token, template, token)
        for token in (
            "theorem counter_refinement ",
            "theorem counter_run_refinement ",
            "theorem counter_finite_trace_refinement ",
            "theorem counter_eval_eq ",
        ):
            self.assertIn(token, apps, token)
        for name in TEMPLATE_THEOREMS:
            self.assertIn(f"#print axioms {name}", template, name)
        for name in APPLICATION_THEOREMS:
            self.assertIn(f"#print axioms {name}", apps, name)

    def test_no_forbidden_constructs(self):
        for path in (TEMPLATE, APPLICATIONS):
            code = strip_lean_comments(path.read_text(encoding="utf-8"))
            for token in ("sorry", "native_decide", "bv_decide", "axiom "):
                self.assertNotIn(token, code, f"{path.name}: {token}")

    def test_ci_wires_lightweight_lean_chain(self):
        ci = CI.read_text(encoding="utf-8")
        self.assertIn("Typecheck reusable induction templates (issue #165 item 2)",
                      ci)
        self.assertIn("lean/RTLLink/Spec/InductionTemplate.lean", ci)
        self.assertIn("lean/RTLLink/Spec/InductionApplications.lean", ci)
        self.assertIn("RTLLink.Spec.InductionTemplate.Count.iterateWrap_eq_mod", ci)
        self.assertIn("counter_finite_trace_refinement", ci)
        library = (ROOT / "lean" / "RTLLink.lean").read_text(encoding="utf-8")
        self.assertIn("import RTLLink.Spec.InductionTemplate", library)
        self.assertIn("import RTLLink.Spec.InductionApplications", library)

    def test_existing_version_and_frozen_contract_hashes_unchanged(self):
        pyproject = (ROOT / "pyproject.toml").read_text(encoding="utf-8")
        lakefile = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
        init = (ROOT / "cli" / "rtllink" / "__init__.py").read_text(
            encoding="utf-8")
        self.assertRegex(pyproject, r'(?m)^version = "0\.5\.12"$')
        self.assertRegex(lakefile, r'(?m)^version = "0\.5\.12"$')
        self.assertIn('__version__ = "0.5.12"', init)
        contract = json.loads(
            (ROOT / "examples" / "prim_fifo_sync" / "contract.json")
            .read_text(encoding="utf-8"))
        frozen = contract.get("frozen_hashes") or {}
        self.assertTrue(frozen)
        for rel, expected in frozen.items():
            self.assertEqual(sha256(ROOT / rel), expected, rel)
        # The existing issue101_counter proof/evidence files are not edited.
        independent = json.loads(
            (ROOT / "examples" / "issue101_counter" / "evidence" / "lean"
             / "independent.json").read_text(encoding="utf-8"))
        self.assertEqual(
            independent["lean_sha256"],
            sha256(ROOT / "lean" / "RTLLink" / "Spec" / "Gen"
                   / "Issue101CounterEquiv.lean"))


class InductionTemplateLeanTests(unittest.TestCase):
    def _run(self, args, *, env=None, timeout=120):
        lean = lean_bin()
        if lean is None:
            self.skipTest("lean unavailable")
        proc = subprocess.run(
            [lean, *args], cwd=ROOT, env=env, capture_output=True, text=True,
            timeout=timeout)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        return proc.stdout

    def _assert_whitelist_only(self, output: str):
        flat = flattened(output)
        self.assertNotIn("sorryAx", flat)
        self.assertNotIn("_native.bv_decide", flat)
        for group in re.findall(r"depends on axioms: \[([^\]]*)\]", flat):
            used = {item.strip() for item in group.split(",") if item.strip()}
            self.assertTrue(used <= set(WHITELIST), sorted(used))

    def test_template_and_application_typecheck_with_deterministic_axioms(self):
        first = self._run([str(TEMPLATE)])
        second = self._run([str(TEMPLATE)])
        self.assertEqual(first, second)
        self._assert_whitelist_only(first)
        flat = flattened(first)
        for name, tail in (
            ("RTLLink.Spec.InductionTemplate.invariant_induction",
             "does not depend on any axioms"),
            ("RTLLink.Spec.InductionTemplate.invariant_induction_list",
             "does not depend on any axioms"),
            ("RTLLink.Spec.InductionTemplate.Refinement.run",
             "does not depend on any axioms"),
            ("RTLLink.Spec.InductionTemplate.Refinement.runList",
             "does not depend on any axioms"),
            ("RTLLink.Spec.InductionTemplate.Refinement.eval_eq",
             "does not depend on any axioms"),
            ("RTLLink.Spec.InductionTemplate.Count.iterateBoundedInc_eq_min",
             "depends on axioms: [propext, Quot.sound]"),
            ("RTLLink.Spec.InductionTemplate.Count.iterateWrap_eq_mod",
             "depends on axioms: [propext, Quot.sound]"),
            ("RTLLink.Spec.InductionTemplate.saturatingCounter_invariant",
             "depends on axioms: [propext, Quot.sound]"),
        ):
            self.assertIn(f"'{name}' {tail}", flat, name)
        for name in TEMPLATE_THEOREMS:
            self.assertIn(f"'{name}'", flat, name)

        lean = lean_bin()
        with tempfile.TemporaryDirectory(prefix="rtllink-induction-") as tmp:
            root = Path(tmp)
            (root / "RTLLink" / "Spec" / "Gen").mkdir(parents=True)
            env = dict(os.environ, LEAN_PATH=tmp)
            base = self._run(
                ["-o", str(root / "RTLLink" / "Spec" / "InductionTemplate.olean"),
                 str(TEMPLATE)])
            self._assert_whitelist_only(base)
            for source, target in (
                (ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "CounterYosys.lean",
                 root / "RTLLink" / "Spec" / "Gen" / "CounterYosys.olean"),
                (ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "CounterSlang.lean",
                 root / "RTLLink" / "Spec" / "Gen" / "CounterSlang.olean"),
                (ROOT / "lean" / "RTLLink" / "Spec" / "Gen"
                 / "Issue101CounterEquiv.lean",
                 root / "RTLLink" / "Spec" / "Gen" / "Issue101CounterEquiv.olean"),
            ):
                self._run(["-o", str(target), str(source)], env=env)
            apps = self._run(
                ["-o", str(root / "RTLLink" / "Spec"
                           / "InductionApplications.olean"),
                 str(APPLICATIONS)], env=env)
        self._assert_whitelist_only(apps)
        app_flat = flattened(apps)
        for name in APPLICATION_THEOREMS:
            self.assertIn(
                f"'{name}' depends on axioms: "
                "[propext, Classical.choice, Quot.sound]",
                app_flat, name)
        self.assertIsNotNone(lean)


if __name__ == "__main__":
    unittest.main()
