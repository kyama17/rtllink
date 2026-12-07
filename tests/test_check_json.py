"""Issue #10 (P1): `check --json` is one JSON object; `--no-report` is opt-in.

Lean is heavy here: the CLI wiring tests patch the step implementations and
keep report writing in-memory (except where the contract is that files *are*
written). The final smoke test uses a lightweight design that needs no Lean.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_check_json -v
"""

from __future__ import annotations

import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from contextlib import ExitStack, redirect_stderr, redirect_stdout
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
from rtllink.config import ConfigError             # noqa: E402
from tests.test_issue7 import sandbox              # noqa: E402

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
DESIGN = EXAMPLE / "design.toml"


def _args(*, json_: bool = False, no_write: bool = False, no_report: bool = False,
          with_no_report: bool = True) -> SimpleNamespace:
    args = SimpleNamespace(config=DESIGN, json=json_, no_write=no_write,
                           skip_crosscheck=False, audit_backend=None,
                           lean_timeout=None)
    if with_no_report:
        args.no_report = no_report
    return args


def _patch_steps(stack: ExitStack) -> dict:
    """Replace every real pipeline step; return the mocks for assertions."""
    mocks = {
        "inventory": stack.enter_context(
            patch.object(ir_mod, "inventory", return_value={"cells": 1})),
        "gen": stack.enter_context(
            patch.object(cli_mod, "_run_gen", return_value={"cells": 1})),
        "crosscheck": stack.enter_context(
            patch.object(crosscheck_mod, "run", return_value={"pass": True, "checks": 1})),
        "audit": stack.enter_context(
            patch.object(audit_mod, "run",
                         return_value={"pass": True, "ok": True, "checks": 1})),
        "xcheck": stack.enter_context(
            patch.object(xcheck_mod, "run", return_value={"pass": True, "checks": 1})),
    }
    return mocks


def _in_memory_report(stack: ExitStack) -> None:
    """Keep report generation pure: no report.json / report.md on disk."""
    stack.enter_context(patch.object(
        report_mod, "write_report", side_effect=report_mod.build_report))


class CheckJsonTests(unittest.TestCase):
    def test_check_json_stdout_is_one_json_object(self):
        with ExitStack() as stack:
            _patch_steps(stack)
            _in_memory_report(stack)
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.cmd_check(_args(json_=True))
        text = out.getvalue()
        report = json.loads(text)  # fails if a summary line leaked into stdout
        self.assertEqual(code, 0)
        self.assertEqual(report["schema_version"], 2)
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(report["design"], "prim_fifo_sync")
        self.assertIn("summary", report)
        self.assertEqual(len(report["steps"]), 5)
        self.assertNotIn("rtllink prim_fifo_sync: exit=", text)
        self.assertNotIn("reports:", text)

    def test_check_json_keeps_stderr_clean_on_success(self):
        with ExitStack() as stack:
            _patch_steps(stack)
            _in_memory_report(stack)
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                cli_mod.cmd_check(_args(json_=True))
        self.assertEqual(err.getvalue(), "")
        self.assertEqual(json.loads(out.getvalue())["summary"]["SKIP"], 1)

    def test_check_human_output_unchanged(self):
        with ExitStack() as stack:
            _patch_steps(stack)
            _in_memory_report(stack)
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.cmd_check(_args(no_write=True))
        lines = out.getvalue().splitlines()
        self.assertEqual(code, 0)
        self.assertEqual(err.getvalue(), "")
        self.assertEqual(
            lines[0],
            "rtllink prim_fifo_sync: exit=0 PASS=4 FAIL=0 SKIP=1 ERROR=0 "
            "TIMEOUT=0 UNKNOWN=0",
        )
        for i, name in enumerate(("inventory", "gen", "crosscheck", "audit", "xcheck"), 1):
            self.assertTrue(lines[i].startswith(f"  {name:<12}"), lines[i])
        self.assertEqual(lines[6], f"reports: {EXAMPLE / 'report.json'}")
        self.assertEqual(lines[7], f"         {EXAMPLE / 'report.md'}")
        self.assertEqual(len(lines), 8)

    def test_no_write_keeps_gen_check_and_report(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue10-") as tmp:
            out_dir = Path(tmp)
            with ExitStack() as stack:
                mocks = _patch_steps(stack)
                real_write = report_mod.write_report
                stack.enter_context(patch.object(
                    report_mod, "write_report",
                    side_effect=lambda cfg, steps: real_write(cfg, steps, out_dir=out_dir)))
                with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                    code = cli_mod.cmd_check(_args(no_write=True))
            self.assertEqual(code, 0)
            self.assertIs(mocks["gen"].call_args.kwargs["check"], True)
            self.assertTrue((out_dir / "report.json").is_file())
            self.assertTrue((out_dir / "report.md").is_file())
            written = json.loads((out_dir / "report.json").read_text(encoding="utf-8"))
            self.assertEqual(written["exit_code"], 0)
            self.assertEqual(written["schema_version"], 2)

    def test_no_report_does_not_call_write_report(self):
        captured: dict = {}
        real_build = report_mod.build_report

        def fake_build(cfg, steps):
            captured["steps"] = steps
            return real_build(cfg, steps)

        with ExitStack() as stack:
            mocks = _patch_steps(stack)
            mocks["gen"].return_value = {"pass": False, "ok": False, "message": "gen FAIL"}
            write = stack.enter_context(patch.object(report_mod, "write_report"))
            stack.enter_context(patch.object(report_mod, "build_report", fake_build))
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.cmd_check(_args(no_report=True))
        self.assertEqual(code, 1)
        self.assertEqual(write.call_count, 0)
        self.assertEqual(captured["steps"][1].status, report_mod.FAIL)
        report = real_build(_load_design(), captured["steps"])
        self.assertEqual(report["exit_code"], 1)
        self.assertEqual(report["summary"]["FAIL"], 1)
        self.assertIn("FAIL=1", out.getvalue().splitlines()[0])
        self.assertNotIn("reports:", out.getvalue())
        self.assertEqual(err.getvalue(), "")

    def test_no_report_json_has_no_files(self):
        with ExitStack() as stack:
            mocks = _patch_steps(stack)
            write = stack.enter_context(patch.object(report_mod, "write_report"))
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.cmd_check(
                    _args(json_=True, no_write=True, no_report=True))
        self.assertEqual(code, 0)
        report = json.loads(out.getvalue())
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(write.call_count, 0)
        self.assertIs(mocks["gen"].call_args.kwargs["check"], True)
        self.assertNotIn("reports:", out.getvalue())
        self.assertEqual(err.getvalue(), "")

    def test_no_report_attribute_omitted_keeps_legacy_behavior(self):
        with ExitStack() as stack:
            _patch_steps(stack)
            write = stack.enter_context(patch.object(
                report_mod, "write_report", side_effect=report_mod.build_report))
            with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                code = cli_mod.cmd_check(_args(with_no_report=False))
        self.assertEqual(code, 0)
        self.assertEqual(write.call_count, 1)

    def test_error_line_coexists_with_json(self):
        for debug in (False, True):
            with self.subTest(debug=debug):
                with ExitStack() as stack:
                    stack.enter_context(patch.object(
                        ir_mod, "inventory", side_effect=RuntimeError("boom")))
                    _patch_steps_rest(stack)
                    _in_memory_report(stack)
                    out, err = io.StringIO(), io.StringIO()
                    with patch.dict(os.environ, {"RTLLINK_DEBUG": "1" if debug else "0"}), \
                         redirect_stdout(out), redirect_stderr(err):
                        code = cli_mod.cmd_check(_args(json_=True, no_report=True))
                report = json.loads(out.getvalue())
                self.assertEqual(code, 1)
                self.assertEqual(report["exit_code"], 1)
                step = report["steps"][0]
                self.assertEqual(step["status"], report_mod.ERROR)
                self.assertEqual(step["error_kind"], "runtime")
                self.assertEqual(step["message"], "error: RuntimeError: boom")
                lines = err.getvalue().splitlines()
                self.assertEqual(lines[0], "error: RuntimeError: boom")
                if debug:
                    self.assertIn("Traceback (most recent call last):", err.getvalue())
                else:
                    self.assertEqual(len(lines), 1)

    def test_exit_code_independent_of_report_file(self):
        cases = {
            "resolved": (None, None, 0),
            "fail": ("gen_fail", None, 1),
            "config": ("config_error", None, 2),
            "timeout": (None, "timeout", 3),
        }
        real_build = report_mod.build_report
        for label, (step_case, audit_case, expected) in cases.items():
            with self.subTest(case=label):
                captured: dict = {}

                def fake_build(cfg, steps, _real=real_build, _out=captured):
                    _out["steps"] = steps
                    return _real(cfg, steps)

                with ExitStack() as stack:
                    mocks = _patch_steps(stack)
                    if step_case == "gen_fail":
                        mocks["gen"].return_value = {"pass": False, "ok": False}
                    if step_case == "config_error":
                        mocks["inventory"].side_effect = ConfigError("bad input")
                    if audit_case == "timeout":
                        mocks["audit"].return_value = {
                            "status": report_mod.TIMEOUT, "pass": False,
                            "message": "audit TIMEOUT"}
                    write = stack.enter_context(patch.object(report_mod, "write_report"))
                    stack.enter_context(patch.object(report_mod, "build_report", fake_build))
                    out, err = io.StringIO(), io.StringIO()
                    with redirect_stdout(out), redirect_stderr(err):
                        code = cli_mod.cmd_check(_args(json_=True, no_report=True))
                report = json.loads(out.getvalue())
                self.assertEqual(write.call_count, 0)
                self.assertEqual(code, expected)
                self.assertEqual(report["exit_code"], expected)
                self.assertEqual(code, report_mod.exit_code(captured["steps"]))

    def test_cli_help_documents_flags(self):
        out = io.StringIO()
        with redirect_stdout(out):
            with self.assertRaises(SystemExit) as caught:
                cli_mod.build_parser().parse_args(["check", "--help"])
        self.assertEqual(caught.exception.code, 0)
        help_text = out.getvalue()
        self.assertIn("--no-write", help_text)
        self.assertIn("--no-report", help_text)
        self.assertIn("report.json / report.md are still written", help_text)
        self.assertIn("do not write report.json / report.md", help_text)
        self.assertIn("exit code unchanged", help_text)
        self.assertIn("stdout only", help_text)


class CheckJsonSmokeTests(unittest.TestCase):
    def test_subprocess_json_no_report_writes_nothing(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue10-smoke-") as tmp:
            design = sandbox(Path(tmp), emitter="none",
                             extra='[crosscheck]\ntarget = "none"\nsimulator = "python"\n')
            text = (design / "design.toml").read_text(encoding="utf-8")
            self.assertEqual(text.count("enabled = true"), 1)  # audit only
            text = text.replace("enabled = true", "enabled = false")
            (design / "design.toml").write_text(text, encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, str(ROOT / "rtllink"), "check",
                 str(design / "design.toml"), "--json", "--no-report"],
                cwd=ROOT, env={**os.environ, "PYTHONPATH": str(ROOT / "cli")},
                capture_output=True, text=True, timeout=120,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            report = json.loads(proc.stdout)
            self.assertEqual(report["exit_code"], 0)
            self.assertEqual(report["schema_version"], 2)
            self.assertEqual(report["summary"]["SKIP"], 4)
            self.assertEqual(proc.stderr, "")
            self.assertFalse((design / "report.json").exists())
            self.assertFalse((design / "report.md").exists())


def _load_design():
    return cli_mod._load(DESIGN)


def _patch_steps_rest(stack: ExitStack) -> None:
    """Patch all steps except inventory (which the caller controls)."""
    stack.enter_context(
        patch.object(cli_mod, "_run_gen", return_value={"cells": 1}))
    stack.enter_context(
        patch.object(crosscheck_mod, "run", return_value={"pass": True, "checks": 1}))
    stack.enter_context(
        patch.object(audit_mod, "run",
                     return_value={"pass": True, "ok": True, "checks": 1}))
    stack.enter_context(
        patch.object(xcheck_mod, "run", return_value={"pass": True, "checks": 1}))


if __name__ == "__main__":
    unittest.main()
