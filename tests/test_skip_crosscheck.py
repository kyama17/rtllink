"""Issue #9 (P1): `check --skip-crosscheck` skips crosscheck completely.

Lean is heavy here: the CLI wiring tests patch the step implementations and the
audit tests patch the same Lean seams as test_audit_status.py.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_skip_crosscheck -v
"""

from __future__ import annotations

import io
import json
import sys
import tempfile
import unittest
from contextlib import ExitStack, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import audit as audit_mod            # noqa: E402
from rtllink import cli as cli_mod                # noqa: E402
from rtllink import crosscheck as crosscheck_mod  # noqa: E402
from rtllink import ir as ir_mod                  # noqa: E402
from rtllink import report as report_mod          # noqa: E402
from rtllink import xcheck as xcheck_mod          # noqa: E402

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
DESIGN = EXAMPLE / "design.toml"
OK = (0, 0.2, "")
TYPE_ERROR = (1, 0.2, "error: type mismatch")
AXIOMS = {"ok": True}


def _args(skip: bool) -> SimpleNamespace:
    return SimpleNamespace(config=DESIGN, json=False, no_write=True,
                           skip_crosscheck=skip, audit_backend=None,
                           lean_timeout=None)


def _fake_audit(captured: dict):
    """An audit step that records exactly what cmd_check passed to audit.run."""
    def fake(cfg, *, crosscheck_result=None):
        captured["crosscheck"] = crosscheck_result
        message = "audit PASS"
        if crosscheck_result and (crosscheck_result.get("status") == "SKIP"
                                  or crosscheck_result.get("skipped") is True):
            message += (f"; crosscheck=SKIP ({crosscheck_result['message']}; "
                        "excluded from PASS)")
        return {
            "status": report_mod.PASS, "pass": True, "ok": True,
            "message": message, "crosscheck": crosscheck_result,
        }
    return fake


def _patch_steps(stack: ExitStack, captured: dict):
    """Replace every real step except crosscheck (the one under test)."""
    stack.enter_context(patch.object(ir_mod, "inventory", return_value={"cells": 1}))
    stack.enter_context(patch.object(cli_mod, "_run_gen", return_value={"cells": 1}))
    stack.enter_context(patch.object(xcheck_mod, "run",
                                     return_value={"pass": True, "checks": 1}))
    stack.enter_context(patch.object(audit_mod, "run", _fake_audit(captured)))
    stack.enter_context(patch.object(report_mod, "print_summary"))


def _cfg(tmp: Path, n_mutants: int = 2) -> dict:
    vacuity = tmp / "vacuity.lean"
    vacuity.write_text("-- vacuity\n", encoding="utf-8")
    mutants_dir = tmp / "mutants"
    mutants_dir.mkdir()
    for i in range(n_mutants):
        (mutants_dir / f"m{i}.lean").write_text("-- mutant\n", encoding="utf-8")
    return {
        "repo_root": ROOT,
        "example_dir": tmp,
        "contract": EXAMPLE / "contract.json",
        "vacuity": vacuity,
        "mutants_dir": mutants_dir,
        "lean_timeout_s": 2,
        "lean_timeout_source": "cli",
    }


def _audit_run(cfg: dict, crosscheck_result: dict | None = None) -> dict:
    """Run audit with Lean and axioms mocked; return (result, crosscheck mock)."""
    ctx = SimpleNamespace(lean_bin="lean", env={}, wall_s=0.0, error=None, cwd="")
    with patch.object(audit_mod, "resolve_lean_env", return_value=ctx), \
         patch.object(audit_mod, "run_lean_many",
                      return_value=[OK, TYPE_ERROR, TYPE_ERROR]), \
         patch.object(audit_mod, "scan_axioms", return_value=dict(AXIOMS)), \
         patch.object(audit_mod, "lint_contract", return_value=[]), \
         patch.object(crosscheck_mod, "run",
                      return_value={"pass": True, "checks": 1}) as mocked_cc:
        result = audit_mod.run(cfg, crosscheck_result=crosscheck_result)
    return result, mocked_cc


class SkipCrosscheckCliTests(unittest.TestCase):
    def test_check_skip_crosscheck_never_calls_crosscheck_run(self):
        captured: dict = {}
        with ExitStack() as stack:
            _patch_steps(stack, captured)
            stack.enter_context(patch.object(report_mod, "write_report",
                                             return_value={"exit_code": 0}))
            cc_run = stack.enter_context(patch.object(crosscheck_mod, "run"))
            with redirect_stdout(io.StringIO()):
                code = cli_mod.cmd_check(_args(skip=True))
        self.assertEqual(cc_run.call_count, 0)
        self.assertEqual(code, 0)
        cc = captured["crosscheck"]
        self.assertEqual(cc["status"], "SKIP")
        self.assertIs(cc["skipped"], True)
        self.assertIs(cc["ran"], False)
        self.assertIsNone(cc["pass"])
        self.assertIsNone(cc["ok"])
        self.assertIs(cc["excluded_from_pass"], True)

    def test_check_report_reflects_skip(self):
        captured: dict = {}
        with ExitStack() as stack:
            _patch_steps(stack, captured)
            cc_run = stack.enter_context(patch.object(crosscheck_mod, "run"))
            generated: dict = {}
            write_report = report_mod.write_report

            def real_write(cfg, steps, out_dir=None):
                generated["report"] = write_report(cfg, steps, out_dir=Path(tmp))
                return generated["report"]

            stack.enter_context(patch.object(report_mod, "write_report", real_write))
            with tempfile.TemporaryDirectory(prefix="rtllink-skip-") as tmp:
                with redirect_stdout(io.StringIO()):
                    code = cli_mod.cmd_check(_args(skip=True))
                report = generated["report"]
                written = json.loads((Path(tmp) / "report.json").read_text(
                    encoding="utf-8"))
                md = (Path(tmp) / "report.md").read_text(encoding="utf-8")
        self.assertEqual(cc_run.call_count, 0)
        self.assertEqual(code, 0)
        self.assertEqual(written, report)
        steps = {s["name"]: s for s in report["steps"]}
        cc_step = steps["crosscheck"]
        self.assertEqual(cc_step["status"], "SKIP")
        self.assertIs(cc_step["detail"]["skipped"], True)
        self.assertIs(cc_step["detail"]["ran"], False)
        self.assertIsNone(cc_step["detail"]["pass"])
        self.assertEqual(cc_step["detail"]["script"], "crosscheck/skip")
        cc_in_audit = steps["audit"]["detail"]["crosscheck"]
        self.assertIs(cc_in_audit["ran"], False)
        self.assertIs(cc_in_audit["excluded_from_pass"], True)
        self.assertEqual(report["summary"]["TIMEOUT"], 0)
        self.assertEqual(report["summary"]["UNKNOWN"], 0)
        self.assertEqual(report["exit_code"], 0)
        self.assertIn("`crosscheck` | ⏭️ SKIP", md)
        self.assertIn("ran=False", md)
        self.assertIn("crosscheck=SKIP", md)

    def test_check_without_flag_still_runs_crosscheck_once(self):
        captured: dict = {}
        with ExitStack() as stack:
            _patch_steps(stack, captured)
            stack.enter_context(patch.object(report_mod, "write_report",
                                             return_value={"exit_code": 0}))
            cc_run = stack.enter_context(patch.object(
                crosscheck_mod, "run", return_value={"pass": True, "checks": 1}))
            with redirect_stdout(io.StringIO()):
                code = cli_mod.cmd_check(_args(skip=False))
        self.assertEqual(cc_run.call_count, 1)
        cc = captured["crosscheck"]
        self.assertIs(cc["ran"], True)
        self.assertIs(cc["pass"], True)
        self.assertEqual(code, 0)

    def test_cli_help_documents_full_skip(self):
        buf = io.StringIO()
        with redirect_stdout(buf), self.assertRaises(SystemExit) as caught:
            cli_mod.build_parser().parse_args(["check", "--help"])
        self.assertEqual(caught.exception.code, 0)
        help_text = buf.getvalue()
        self.assertIn("--skip-crosscheck", help_text)
        self.assertIn("including the copy inside audit", help_text)


class SkipCrosscheckAuditTests(unittest.TestCase):
    def test_audit_run_with_skip_marker_does_not_rerun(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-skip-audit-") as tmp:
            result, cc_run = _audit_run(
                _cfg(Path(tmp)), crosscheck_mod.skipped_result())
        self.assertEqual(cc_run.call_count, 0)
        self.assertEqual(result["status"], "PASS")
        self.assertTrue(result["pass"])
        self.assertIs(result["crosscheck"]["ran"], False)
        self.assertIn("crosscheck=SKIP", result["message"])
        self.assertIn("excluded from PASS", result["message"])
        self.assertEqual(report_mod.exit_code(
            [report_mod.StepResult("audit", result["status"])]), 0)

    def test_skip_does_not_mask_real_failures(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-skip-fail-") as tmp:
            ctx = SimpleNamespace(lean_bin="lean", env={}, wall_s=0.0,
                                  error=None, cwd="")
            with patch.object(audit_mod, "resolve_lean_env", return_value=ctx), \
                 patch.object(audit_mod, "run_lean_many",
                              return_value=[OK, TYPE_ERROR, TYPE_ERROR]), \
                 patch.object(audit_mod, "scan_axioms", return_value=dict(AXIOMS)), \
                 patch.object(audit_mod, "lint_contract",
                              return_value=["bad contract"]), \
                 patch.object(crosscheck_mod, "run") as cc_run:
                result = audit_mod.run(
                    _cfg(Path(tmp)),
                    crosscheck_result=crosscheck_mod.skipped_result())
        self.assertEqual(cc_run.call_count, 0)
        self.assertEqual(result["status"], "FAIL")
        self.assertEqual(result["contract_errors"], ["bad contract"])

    def test_audit_standalone_still_runs_crosscheck(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-audit-standalone-") as tmp:
            result, cc_run = _audit_run(_cfg(Path(tmp)))
        self.assertEqual(cc_run.call_count, 1)
        self.assertIs(result["crosscheck"]["ran"], True)

        with patch.object(audit_mod, "run") as mocked:
            mocked.return_value = {
                "status": "PASS", "pass": True, "mutants_total": 0,
                "mutants_killed": 0,
            }
            with redirect_stdout(io.StringIO()):
                self.assertEqual(cli_mod.cmd_audit(_args(skip=False)), 0)
        mocked.assert_called_once()
        self.assertEqual(len(mocked.call_args.args), 1)
        self.assertEqual(mocked.call_args.kwargs, {})

    def test_legacy_pass_none_is_still_rerun(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-skip-legacy-") as tmp:
            result, cc_run = _audit_run(_cfg(Path(tmp)),
                                        {"pass": None, "ran": False})
        self.assertEqual(cc_run.call_count, 1)
        self.assertEqual(result["status"], "PASS")
        self.assertIs(result["crosscheck"]["ran"], True)


if __name__ == "__main__":
    unittest.main()
