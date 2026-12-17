"""Issue #165 item 5: human-readable Assurance summary in ``report.md``.

The summary is additive and display-only: it is derived from existing
``StepResult`` statuses and optional contract context, never adds keys to
``report.json``, never changes sign-off digests, and never upgrades a SKIP /
absent / FAIL / TIMEOUT / UNKNOWN step to verified.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue165_summary -v
"""

from __future__ import annotations

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))
sys.path.insert(0, str(ROOT))

from rtllink import audit as audit_mod          # noqa: E402
from rtllink import cli as cli_mod              # noqa: E402
from rtllink import crosscheck as crosscheck_mod  # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from rtllink import xcheck as xcheck_mod        # noqa: E402
from rtllink.config import load_config          # noqa: E402

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
DESIGN = EXAMPLE / "design.toml"


def _cfg(**overrides):
    base = {
        "name": "prim_fifo_sync",
        "top": "prim_fifo_sync",
        "warnings": (),
        "example_dir": EXAMPLE,
        "contract": EXAMPLE / "contract.json",
        "emitter": "fifo_d2",
        "backend": "decide",
        "params": {"Depth": 2, "Width": 8},
        "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
    }
    base.update(overrides)
    return SimpleNamespace(**base)


def _full_audit(**overrides):
    detail = {
        "vacuity_status": "OK",
        "vacuity_ok": True,
        "mutants_killed": 5,
        "mutants_evaluated": 5,
        "mutants_total": 5,
        "mutants_survived": 0,
        "mutants_unknown": 0,
        "mutants_capped": False,
        "axioms": {
            "ok": True,
            "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "custom_axioms": [],
            "native_decide": False,
            "bv_decide": False,
            "bv_decide_allowed": False,
        },
    }
    detail.update(overrides)
    return detail


def _all_pass_steps():
    return [
        report_mod.StepResult("inventory", report_mod.PASS,
                              detail={"cells": 49, "sha256": "a" * 64}),
        report_mod.StepResult("gen", report_mod.PASS,
                              detail={"checks": 128, "sha256": "b" * 64}),
        report_mod.StepResult("crosscheck", report_mod.PASS,
                              detail={"checks": 3884, "ran": True, "pass": True}),
        report_mod.StepResult("audit", report_mod.PASS, detail=_full_audit()),
        report_mod.StepResult("xcheck", report_mod.SKIP,
                              message="disabled by xcheck.enabled = false",
                              detail={"status": "SKIP"}),
    ]


def _render(steps, cfg=None):
    report = report_mod.build_report(cfg or _cfg(), steps)
    return report, report_mod.markdown(report, cfg=cfg or _cfg())


class AssuranceSummaryTests(unittest.TestCase):
    def test_all_pass_shows_checked_and_unverified_categories_honestly(self):
        _, md = _render(_all_pass_steps())
        self.assertIn("## Assurance summary", md)
        self.assertIn("Netlist pin & model generation | ✅ PASS", md)
        self.assertIn("cells=49", md)
        self.assertIn("checks=128", md)
        self.assertIn("Independent Python crosscheck | ✅ PASS", md)
        self.assertIn("checks=3884", md)
        self.assertIn("Lean/model audit (vacuity, mutants, axioms) | ✅ PASS", md)
        self.assertIn("vacuity=OK", md)
        self.assertIn("mutants=5/5 killed", md)
        self.assertIn("axioms=OK", md)
        self.assertIn("custom=none", md)
        self.assertIn("native_decide=False", md)
        # X is disabled in the fixture -> explicitly NOT verified, no X-free claim.
        self.assertIn("X / 4-valued behavior | ⏭️ SKIP — NOT verified", md)
        self.assertIn("no X-free claim", md)
        # check does not cover SVA / Frame / Liveness / external evidence.
        self.assertIn("NOT CHECKED by rtllink check", md)
        self.assertIn("does not prove them", md)
        self.assertIn("Safety / property scope", md)
        self.assertIn("NOT ENUMERATED", md)
        # Contract scope is read for display, with non-claims verbatim.
        self.assertIn("Contract required_steps", md)
        self.assertIn("`inventory`, `gen`, `crosscheck`, `audit`", md)
        self.assertIn("Contract skipped_steps: `xcheck` (SKIP)", md)
        self.assertIn("Contract non_claims", md)
        self.assertIn("the adapted netlist", md)
        self.assertIn("not re-verified by this summary", md)
        self.assertNotIn("Safety ... verified", md)

    def test_xcheck_pass_does_not_claim_general_x_free(self):
        steps = _all_pass_steps()
        steps[-1] = report_mod.StepResult(
            "xcheck", report_mod.PASS, detail={"checks": 7344, "pass": True},
            message="stateful-x-detector: PASS (7344 checks)")
        _, md = _render(steps)
        self.assertIn("X / 4-valued behavior | ✅ PASS", md)
        self.assertIn("checks=7344", md)
        self.assertIn("not a general X-free proof", md)

    def test_disabled_audit_and_skipped_crosscheck_are_not_verified(self):
        steps = [
            report_mod.StepResult("inventory", report_mod.PASS,
                                  detail={"cells": 49}),
            report_mod.StepResult("gen", report_mod.PASS,
                                  detail={"checks": 128}),
            report_mod.StepResult("crosscheck", report_mod.SKIP,
                                  message="skipped with --skip-crosscheck",
                                  detail={"status": "SKIP", "ran": False,
                                          "pass": None}),
            report_mod.StepResult("audit", report_mod.SKIP,
                                  message="disabled by audit.enabled = false"),
            report_mod.StepResult("xcheck", report_mod.SKIP,
                                  message="disabled by xcheck.enabled = false"),
        ]
        report, md = _render(steps)
        self.assertIn("Independent Python crosscheck | ⏭️ SKIP — NOT verified", md)
        self.assertIn("NOT verified: skipped with --skip-crosscheck", md)
        self.assertIn("Lean/model audit (vacuity, mutants, axioms) | ⏭️ SKIP — NOT verified", md)
        self.assertIn("NOT verified: disabled by audit.enabled = false", md)
        # A silent empty detail is never invented as a PASS.
        self.assertNotIn("mutants=0/0 killed", md)
        self.assertEqual(report["exit_code"], 0)

    def test_audit_pass_with_missing_subfields_does_not_invent_confirmation(self):
        steps = _all_pass_steps()
        steps[3] = report_mod.StepResult("audit", report_mod.PASS,
                                         detail={"mutants_killed": 2,
                                                 "mutants_evaluated": 2})
        _, md = _render(steps)
        self.assertIn("vacuity: not reported (not confirmed by this summary)", md)
        self.assertIn("axioms: not reported (not confirmed by this summary)", md)
        self.assertIn("mutants=2/2 killed", md)

    def test_fail_error_timeout_unknown_and_missing_states_are_exact(self):
        cases = [
            (report_mod.FAIL, "❌ FAIL", {"failures": ["bit mismatch"]},
             "bit mismatch"),
            (report_mod.ERROR, "⚠️ ERROR — NOT verified", {},
             "error: RuntimeError: boom"),
            (report_mod.TIMEOUT, "⏳ TIMEOUT — unresolved (not PASS)", {},
             "timed out"),
            (report_mod.UNKNOWN, "❓ UNKNOWN — unresolved (not PASS)", {},
             "unknown result"),
        ]
        for status, label, detail, message in cases:
            with self.subTest(status=status):
                steps = [
                    report_mod.StepResult("inventory", report_mod.PASS,
                                          detail={"cells": 49}),
                    report_mod.StepResult("gen", report_mod.PASS,
                                          detail={"checks": 128}),
                    report_mod.StepResult("crosscheck", status, detail=detail,
                                          message=message),
                    report_mod.StepResult("audit", report_mod.SKIP,
                                          message="disabled"),
                    report_mod.StepResult("xcheck", report_mod.SKIP,
                                          message="disabled"),
                ]
                report, md = _render(steps)
                self.assertIn(f"Independent Python crosscheck | {label}",
                              md)
                self.assertIn(message, md)
                self.assertIn("Failure/unresolved details are in the `## Diagnostics` section",
                              md)
                if status in (report_mod.FAIL, report_mod.ERROR):
                    self.assertEqual(report["exit_code"], 1)
                else:
                    self.assertEqual(report["exit_code"], 3)

    def test_missing_steps_are_explicitly_unverified(self):
        report, md = _render([
            report_mod.StepResult("inventory", report_mod.PASS,
                                  detail={"cells": 49}),
        ])
        self.assertIn("— NOT PRESENT (unverified)", md)
        for name in ("gen", "crosscheck", "audit", "xcheck"):
            self.assertIn(name, md)
        self.assertEqual(report["exit_code"], 0)

    def test_hybrid_crosscheck_note_and_capped_mutants_are_visible(self):
        steps = _all_pass_steps()
        steps[2] = report_mod.StepResult(
            "crosscheck", report_mod.PASS,
            detail={"checks": 120, "ran": True, "pass": True, "mode": "hybrid"})
        steps[3] = report_mod.StepResult(
            "audit", report_mod.PASS,
            detail=_full_audit(mutants_capped=True, mutants_limit=4,
                               mutants_total_on_disk=9, mutants_total=4,
                               mutants_evaluated=4, mutants_killed=4))
        _, md = _render(steps)
        self.assertIn("hybrid selection covers only the selected vectors", md)
        self.assertIn("capped 4/9 (scope-reduced)", md)

    def test_contract_unavailable_is_explicit_and_graceful(self):
        _, md = _render(_all_pass_steps(), cfg=_cfg(contract=None))
        self.assertIn("Contract scope unavailable", md)
        # A corrupt contract file must not break report.md generation.
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "contract.json"
            bad.write_text("{not json", encoding="utf-8")
            _, md_bad = _render(_all_pass_steps(), cfg=_cfg(contract=bad))
        self.assertIn("Contract scope unavailable", md_bad)
        self.assertIn("Display-only projection", md_bad)

    def test_summary_is_deterministic(self):
        def render():
            return _render(_all_pass_steps())[1]
        self.assertEqual(render(), render())


class CompatibilityTests(unittest.TestCase):
    def test_report_json_schema_is_unchanged_and_summary_is_not_in_json(self):
        report = report_mod.build_report(_cfg(), _all_pass_steps())
        self.assertEqual(
            set(report),
            {"schema_version", "tool", "design", "top", "timestamp",
             "exit_code", "summary", "steps", "warnings"},
        )
        self.assertNotIn("assurance", report)
        self.assertNotIn("Assurance summary", json.dumps(report))

    def test_existing_markdown_call_without_cfg_still_works(self):
        report = report_mod.build_report(_cfg(), _all_pass_steps())
        md = report_mod.markdown(report)
        self.assertIn("## Assurance summary", md)
        self.assertIn("Contract scope unavailable", md)
        self.assertIn("## Notes", md)

    def test_markdown_does_not_mutate_report_or_signoff_digest(self):
        from tests.test_signoff import default_lean_equiv, fixture_report

        cfg = load_config(DESIGN)
        report = fixture_report(cfg)
        before = json.dumps(report, sort_keys=True)
        canonical_before = signoff_mod.canonical_report(report)
        sha = signoff_mod.bytes_sha256(
            (json.dumps(report, indent=2) + "\n").encode("utf-8"))
        manifest_before = signoff_mod.build_manifest(
            cfg, report, report_sha256=sha, report_path="report.json",
            lean_equiv=default_lean_equiv(cfg))
        md = report_mod.markdown(report, cfg=cfg)
        self.assertIn("## Assurance summary", md)
        self.assertEqual(json.dumps(report, sort_keys=True), before)
        self.assertEqual(signoff_mod.canonical_report(report), canonical_before)
        manifest_after = signoff_mod.build_manifest(
            cfg, report, report_sha256=sha, report_path="report.json",
            lean_equiv=default_lean_equiv(cfg))
        self.assertEqual(manifest_before["digest"], manifest_after["digest"])

    def test_write_report_writes_summary_and_check_json_is_one_object(self):
        cfg = load_config(DESIGN)
        with tempfile.TemporaryDirectory(prefix="rtllink-165-summary-") as tmp:
            out = Path(tmp)
            report = report_mod.write_report(cfg, _all_pass_steps(), out_dir=out)
            md = (out / "report.md").read_text(encoding="utf-8")
            self.assertIn("## Assurance summary", md)
            self.assertIn("Contract required_steps", md)
            saved = json.loads((out / "report.json").read_text(encoding="utf-8"))
            self.assertEqual(set(saved), set(report))
            self.assertNotIn("assurance", saved)

        args = SimpleNamespace(config=DESIGN, json=True, no_write=True,
                               no_report=True, skip_crosscheck=False,
                               audit_backend=None, lean_timeout=None,
                               audit_jobs=None)
        with patch.object(cli_mod, "_load", return_value=cfg), \
                patch.object(cli_mod, "_run_gen", return_value={
                    "ok": True, "pass": True, "checks": 128}), \
                patch.object(crosscheck_mod, "run", return_value={
                    "pass": True, "checks": 3}), \
                patch.object(audit_mod, "run", return_value={
                    "pass": True, "ok": True, **_full_audit()}), \
                patch.object(xcheck_mod, "run", return_value={
                    "pass": True, "checks": 1}):
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.cmd_check(args)
        self.assertEqual(code, 0)
        payload = json.loads(out.getvalue())
        self.assertNotIn("assurance", payload)
        self.assertEqual(err.getvalue(), "")

    def test_no_report_preserves_existing_assurance_report(self):
        cfg = load_config(DESIGN)
        with tempfile.TemporaryDirectory(prefix="rtllink-165-no-report-") as tmp:
            example_dir = Path(tmp)
            existing_md = example_dir / "report.md"
            existing_json = example_dir / "report.json"
            existing_md.write_text("sentinel report\n", encoding="utf-8")
            existing_json.write_text('{"sentinel": true}\n', encoding="utf-8")
            from dataclasses import replace
            temp_cfg = replace(cfg, example_dir=example_dir)
            args = SimpleNamespace(config=DESIGN, json=False, no_write=True,
                                   no_report=True, skip_crosscheck=False,
                                   audit_backend=None, lean_timeout=None,
                                   audit_jobs=None)
            with patch.object(cli_mod, "_load", return_value=temp_cfg), \
                    patch.object(cli_mod, "_run_gen", return_value={
                        "ok": True, "pass": True, "checks": 128}), \
                    patch.object(crosscheck_mod, "run", return_value={
                        "pass": True, "checks": 3}), \
                    patch.object(audit_mod, "run", return_value={
                        "pass": True, "ok": True, **_full_audit()}), \
                    patch.object(xcheck_mod, "run", return_value={
                        "pass": True, "checks": 1}):
                out, err = io.StringIO(), io.StringIO()
                with redirect_stdout(out), redirect_stderr(err):
                    code = cli_mod.cmd_check(args)
            self.assertEqual(code, 0)
            self.assertEqual(existing_md.read_text(encoding="utf-8"),
                             "sentinel report\n")
            self.assertEqual(existing_json.read_text(encoding="utf-8"),
                             '{"sentinel": true}\n')


if __name__ == "__main__":
    unittest.main()
