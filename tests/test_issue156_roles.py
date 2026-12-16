"""Issue #156 Task 3: X/Z xcheck and external STA timing role boundaries.

Pins the documentation/CLI-help role split:

* X/Z (four-valued stateful X) belongs to ``xcheck`` (finite
  ``skid_buffer_x`` contract, conservative false positive, ``--sabotage``
  sensitivity, ``--triage`` review for signoff), not the two-valued Lean
  model/equivalence proofs;
* timing/synthesis is outside rtllink's Lean/check scope: there is no timing /
  STA evidence schema, CLI flag or contract gate yet, and ``--sva-evidence`` is
  strictly SVA evidence (must not document it as timing/STA support).

It also measures the current xcheck check/failure counts via the library
entry point (no VCD or report.json writes) so the documented numbers cannot
drift from behavior.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue156_roles -v
"""

from __future__ import annotations

import io
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod          # noqa: E402
from rtllink import signoff as signoff_mod  # noqa: E402
from rtllink import xcheck as xcheck_mod    # noqa: E402


class XcheckMeasuredBehaviorTests(unittest.TestCase):
    """Measured M2 behavior: 7,344 checks and 19 sabotage failures."""

    def config(self) -> dict:
        return {
            "test": True,
            "example_dir": ROOT / "examples" / "skid_buffer_x",
            "emit_vcd": False,
        }

    def test_normal_run_passes_with_conservative_false_positive(self):
        result = xcheck_mod.run(self.config())
        self.assertTrue(result["pass"])
        self.assertEqual(result["checks"], 7344)
        self.assertEqual(result["failures"], [])
        witness = result["counterexample"]
        self.assertIsNotNone(witness)
        self.assertEqual(witness["detector"], "top")
        self.assertTrue(witness["xfree"])
        self.assertIn("conservative", witness["kind"])

    def test_sabotage_fails_nineteen_of_7344_checks(self):
        result = xcheck_mod.run(self.config(), sabotage=True)
        self.assertFalse(result["pass"])
        self.assertEqual(result["checks"], 7344)
        self.assertEqual(len(result["failures"]), 19)
        self.assertIn("[sabotaged mux4 table]", result["message"])


class CliHelpRoleTests(unittest.TestCase):
    def help_text(self, argv: list[str]) -> str:
        out = io.StringIO()
        with redirect_stdout(out):
            with self.assertRaises(SystemExit) as caught:
                cli_mod.build_parser().parse_args(argv)
        self.assertEqual(caught.exception.code, 0)
        return " ".join(out.getvalue().split())

    def test_xcheck_help_names_bounded_4valued_role(self):
        top = self.help_text(["--help"])
        xhelp = self.help_text(["xcheck", "--help"])
        self.assertIn("4-valued Stateful X check", top)
        self.assertIn("outside two-valued Lean", top)
        self.assertIn("not a general RTL X/Z checker", top)
        self.assertIn("mux4 X/Z-select", xhelp)
        self.assertIn("not vacuous", xhelp)

    def test_sva_evidence_help_is_sva_only(self):
        help_text = self.help_text(["signoff", "--help"])
        self.assertIn("rtllink.sva-evidence", help_text)
        self.assertIn("for SVA only", help_text)
        self.assertIn("timing/STA is external", help_text)
        self.assertIn("no evidence schema yet", help_text)

    def test_no_timing_or_sta_evidence_flag_exists(self):
        parser = cli_mod.build_parser()
        flags: set[str] = set()
        for action in parser._actions:
            flags.update(action.option_strings)
            if hasattr(action, "choices") and action.choices:
                for sub in action.choices.values():
                    for subaction in sub._actions:
                        flags.update(subaction.option_strings)
        self.assertIn("--sva-evidence", flags)
        self.assertIn("--triage", flags)
        for unexpected in ("--sta-evidence", "--timing-evidence",
                           "--sta", "--timing"):
            self.assertNotIn(unexpected, flags)
        self.assertEqual(signoff_mod.SVA_EVIDENCE_KIND,
                         "rtllink.sva-evidence")


class DocsRoleBoundaryTests(unittest.TestCase):
    def read(self, rel: str) -> str:
        text = (ROOT / rel).read_text(encoding="utf-8")
        return " ".join(text.split())

    def assertContainsAll(self, text: str, needles: tuple[str, ...]) -> None:
        for needle in needles:
            self.assertIn(" ".join(needle.split()), text)

    def test_xcheck_guide_states_scope_limits_and_measured_counts(self):
        text = self.read("docs/guides/xcheck-stateful-x.md")
        self.assertContainsAll(text, (
                "## Role and limits (read this first)",
                "not a general-purpose RTL X/Z model checker",
                "stateful-x-detector",
                "7,344 checks",
                "two-valued Lean model",
                "19 failures",
                "counterexample.vcd",
                "xcheck_counterexample.vcd",
                "--triage",
                "not prove that arbitrary RTL is X-free",
        ))

    def test_signoff_doc_role_split_and_missing_timing_schema(self):
        text = self.read("docs/SIGNOFF.md")
        self.assertContainsAll(text, (
                "### X/Z と timing の役割分担（#156 Task 3）",
                "`xcheck` が",
                "7,344 checks",
                "timing 用の証跡 kind / schema / CLI flag",
                "contract gate はまだ無い",
                "`--sva-evidence` は `rtllink.sva-evidence` の",
                "SVA 専用",
                "`rtllink.sta-evidence`",
                "外部成果物として別途 hash / レビューで管理する",
                "未実装",
        ))

    def test_readme_and_guides_state_role_split(self):
        readme = self.read("README.md")
        self.assertContainsAll(readme, (
                "not a general-purpose RTL X/Z checker",
                "no timing-specific evidence schema",
                "`--sva-evidence` is SVA-only",
                "`rtllink.sta-evidence` route would be future work",
                "19 failures, exit 1",
        ))
        sva = self.read("docs/guides/sva-specifications.md")
        self.assertContainsAll(sva, (
                "### Role split: X/Z, SVA and timing",
                "outside the two-valued Lean model/equivalence proofs",
                "no** timing-specific",
                "must not be used for STA results",
                "`rtllink.sta-evidence`",
                "future work, not a current claim",
        ))
        ci = self.read("docs/guides/signoff-and-ci.md")
        self.assertContainsAll(ci, (
                "SVA-only (`rtllink.sva-evidence`)",
                "timing/STA has no evidence schema or flag",
                "X/Z counterexamples use `xcheck` + `--triage`",
        ))

    def test_cli_reference_documents_xcheck_scope_and_sva_only_evidence(self):
        cli_doc = self.read("docs/reference/cli.md")
        self.assertContainsAll(cli_doc, (
                "4-valued Stateful X check",
                "skid_buffer_x",
                "not a general RTL X/Z checker",
                "This flag is SVA-only",
                "timing/STA is external to rtllink",
                "no timing evidence schema or flag yet",
                "X/CDC triage, not timing/STA evidence",
                "no timing evidence schema/binding is implemented yet",
        ))


if __name__ == "__main__":
    unittest.main()
