"""Issue #175: post-v0.5.9 docs/contract consistency for CI gates and issue101.

Static, Lean-free checks that pin the current four independent-image
examples against the real ``.github/workflows/ci.yml`` and the bundled
examples' checked-in evidence.  The issue101 contract's non-claims must not
claim that the other five examples remain fixtures, and the SIGNOFF gate table
must quote the current two-fixture state.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue175_docs_contract -v
"""

from __future__ import annotations

import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CI = ROOT / ".github" / "workflows" / "ci.yml"
SIGNOFF_DOC = ROOT / "docs" / "SIGNOFF.md"
EXAMPLES = {
    "prim_fifo_sync",
    "issue101_counter",
    "prim_arbiter_ppc",
    "prim_arbiter_wide",
    "prim_fifo_async",
    "skid_buffer_x",
}
GRADUATED = {
    "prim_fifo_sync",
    "issue101_counter",
    "prim_arbiter_ppc",
    "prim_arbiter_wide",
}
FIXTURES = {"prim_fifo_async", "skid_buffer_x"}


def ci_two_stage_section(text: str) -> str:
    start = text.index("### CI の 2 段ゲート")
    end = text.index("\n## ", start)
    return text[start:end]


def graduation_evidence() -> dict[str, str]:
    """Map example name to its lean-equivalence proof_kind (or absent)."""
    kinds: dict[str, str] = {}
    for example in sorted(EXAMPLES):
        evidence = ROOT / "examples" / example / "evidence" / "lean" / "independent.json"
        if evidence.is_file():
            document = json.loads(evidence.read_text(encoding="utf-8"))
            kinds[example] = str(document.get("proof_kind"))
    return kinds


class CiGateDocumentationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.ci = CI.read_text(encoding="utf-8")
        cls.doc = SIGNOFF_DOC.read_text(encoding="utf-8")
        cls.section = ci_two_stage_section(cls.doc)

    def test_ci_and_docs_agree_on_four_examples_artifacts_and_verifies(self):
        stage1 = re.findall(
            r"signoff examples/([^/]+)/design\.toml --from - --gate", self.ci)
        self.assertEqual(set(stage1), GRADUATED)

        upload_artifacts = set(re.findall(
            r"name:\s*(signoff-artifacts[\w-]*)", self.ci))
        self.assertEqual(len(upload_artifacts), 4, upload_artifacts)

        verifies = set(re.findall(
            r"verify-signoff (examples/[^/\s]+/signoff\.json)", self.ci))
        self.assertEqual(
            verifies,
            {f"examples/{name}/signoff.json" for name in GRADUATED},
        )

        for example in sorted(GRADUATED):
            with self.subTest(example=example):
                self.assertIn(example, self.section)
                self.assertIn(
                    f"examples/{example}/signoff.json", self.section)
        for artifact in sorted(upload_artifacts):
            with self.subTest(artifact=artifact):
                self.assertIn(artifact, self.section)
        # The old single-artifact description must not survive as current text.
        self.assertNotIn("signoff.json` 1 枚だけ", self.section)
        self.assertNotIn("引き続き `prim_fifo_sync` 1 枚", self.section)

    def test_prim_fifo_sync_additive_evidence_flags_are_documented(self):
        for flag in ("--frontend-equiv", "--clr-condition", "--spec-connection"):
            with self.subTest(flag=flag):
                self.assertIn(flag, self.ci)
                self.assertIn(flag, self.section)

    def test_remaining_fixture_examples_are_derived_from_evidence(self):
        kinds = graduation_evidence()
        graduated = {
            name for name, kind in kinds.items()
            if kind == "independent-image"
        }
        self.assertEqual(graduated, GRADUATED)
        self.assertEqual(EXAMPLES - graduated, FIXTURES)
        for fixture in sorted(FIXTURES):
            with self.subTest(fixture=fixture):
                self.assertIn(fixture, self.section)
        for graduated_name in sorted(GRADUATED):
            with self.subTest(graduated=graduated_name):
                self.assertEqual(
                    kinds[graduated_name], "independent-image")

    def test_command_comment_names_all_three_independent_image_examples(self):
        comment = next(
            line for line in self.doc.splitlines()
            if line.startswith("# Lean 等価性証明の証跡")
        )
        for example in ("prim_fifo_sync", "prim_arbiter_ppc",
                        "prim_arbiter_wide"):
            with self.subTest(example=example):
                self.assertIn(example, comment)
        self.assertIn("independent-image", comment)


class Issue101ContractConsistencyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.contract = json.loads(
            (ROOT / "examples" / "issue101_counter" / "contract.json")
            .read_text(encoding="utf-8"))
        cls.doc = SIGNOFF_DOC.read_text(encoding="utf-8")

    def test_non_claims_reflect_current_graduation_status(self):
        claims = self.contract["non_claims"]
        self.assertTrue(claims)
        joined = " ".join(claims)
        self.assertNotRegex(
            joined, r"(?i)other five bundled|remaining five bundled|"
                    r"all five bundled.*fixture")
        for fixture in sorted(FIXTURES):
            with self.subTest(fixture=fixture):
                self.assertIn(fixture, joined)
        self.assertIn("two examples", joined)
        self.assertIn("v0.5.9", joined)
        self.assertTrue(
            self.contract["signoff"].get("lean_equivalence_independent_image_required"))
        evidence = json.loads(
            (ROOT / "examples" / "issue101_counter" / "evidence" / "lean"
             / "independent.json").read_text(encoding="utf-8"))
        self.assertEqual(evidence["proof_kind"], "independent-image")

    def test_gate_table_quote_matches_current_fixture_state(self):
        row = next(
            line for line in self.doc.splitlines()
            if line.startswith("| issue101_counter")
        )
        self.assertIn("`contract.non_claims` 5 件", row)
        self.assertIn("2 例", row)
        for fixture in sorted(FIXTURES):
            with self.subTest(fixture=fixture):
                self.assertIn(fixture, row)
        self.assertNotIn("他 5 example は fixture", row)


if __name__ == "__main__":
    unittest.main()
