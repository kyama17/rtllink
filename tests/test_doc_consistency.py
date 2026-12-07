"""issue #13 (P2): failure-count display, crosscheck help, docs consistency.

Lean is not needed: the crosscheck/xcheck implementations are patched and only
the CLI human/JSON output is exercised.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_doc_consistency -v
"""

from __future__ import annotations

import io
import json
import sys
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod              # noqa: E402
from rtllink import crosscheck as crosscheck_mod  # noqa: E402
from rtllink import xcheck as xcheck_mod        # noqa: E402

M0 = ROOT / "examples" / "prim_fifo_sync" / "design.toml"
XCHECK = ROOT / "examples" / "skid_buffer_x" / "design.toml"


def failures(n: int) -> list[str]:
    return [f"mux4 .x .case{i}: got 'one', want 'x'" for i in range(1, n + 1)]


def run_cmd(func, config: Path, *, json_: bool = False, sabotage: bool = False):
    """Run one CLI command in-process; return (exit code, stdout, stderr)."""
    args = SimpleNamespace(config=config, json=json_, sabotage=sabotage)
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        code = func(args)
    return code, out.getvalue(), err.getvalue()


class FailureSummaryTests(unittest.TestCase):
    def test_xcheck_failure_count_header(self):
        recorded = failures(19)
        with patch.object(xcheck_mod, "run", return_value={
                "pass": False, "checks": 7344, "failures": recorded}):
            code, out, err = run_cmd(cli_mod.cmd_xcheck, XCHECK, sabotage=True)
        self.assertEqual(code, 1)
        self.assertEqual(err, "")
        lines = out.splitlines()
        self.assertEqual(
            lines[0], "xcheck skid_buffer_x: FAIL (7344 checks)")
        self.assertEqual(lines[1], "  19 failures (showing first 5):")
        self.assertEqual(out.count("  19 failures (showing first 5):"), 1)
        self.assertEqual(sum(line.startswith("  FAIL ") for line in lines), 5)
        self.assertNotIn(recorded[5], out)  # sixth failure stays out of stdout
        self.assertLess(lines.index(lines[1]),
                        next(i for i, line in enumerate(lines)
                             if line.startswith("  FAIL ")))

    def test_crosscheck_failure_count_header(self):
        recorded = failures(7)
        with patch.object(crosscheck_mod, "run", return_value={
                "pass": False, "checks": 3884, "failures": recorded}):
            code, out, err = run_cmd(cli_mod.cmd_crosscheck, M0)
        self.assertEqual(code, 1)
        self.assertEqual(err, "")
        lines = out.splitlines()
        self.assertEqual(
            lines[0], "crosscheck prim_fifo_sync: FAIL (3884 checks)")
        self.assertEqual(lines[1], "  7 failures (showing first 5):")
        self.assertEqual(sum(line.startswith("  FAIL ") for line in lines), 5)
        self.assertNotIn(recorded[5], out)
        self.assertLess(lines.index(lines[1]),
                        next(i for i, line in enumerate(lines)
                             if line.startswith("  FAIL ")))

    def test_short_list_has_no_truncation_notice(self):
        recorded = failures(2)
        for func, config in ((cli_mod.cmd_xcheck, XCHECK),
                             (cli_mod.cmd_crosscheck, M0)):
            with self.subTest(command=func.__name__):
                target = xcheck_mod if func is cli_mod.cmd_xcheck else crosscheck_mod
                with patch.object(target, "run", return_value={
                        "pass": False, "checks": 10, "failures": recorded}):
                    code, out, err = run_cmd(func, config)
                self.assertEqual(code, 1)
                self.assertIn("  2 failures:\n", out)
                self.assertNotIn("showing first", out)
                self.assertEqual(sum(line.startswith("  FAIL ") for line in
                                     out.splitlines()), 2)

    def test_empty_and_single_failure(self):
        out = io.StringIO()
        with redirect_stdout(out):
            cli_mod.print_failure_summary([])
        self.assertEqual(out.getvalue(), "")
        out = io.StringIO()
        with redirect_stdout(out):
            cli_mod.print_failure_summary(failures(1))
        self.assertEqual(out.getvalue().splitlines(),
                         ["  1 failure:", "  FAIL mux4 .x .case1: got 'one', want 'x'"])


class SingleJsonContractTests(unittest.TestCase):
    def test_json_unchanged(self):
        recorded = failures(19)
        cases = ((cli_mod.cmd_xcheck, XCHECK, xcheck_mod),
                 (cli_mod.cmd_crosscheck, M0, crosscheck_mod))
        for func, config, target in cases:
            with self.subTest(command=func.__name__):
                with patch.object(target, "run", return_value={
                        "pass": False, "checks": 7344, "failures": recorded}):
                    code, out, err = run_cmd(func, config, json_=True)
                self.assertEqual(code, 1)
                self.assertEqual(err, "")  # #8: no human line on stderr
                payload = json.loads(out)  # #10: one JSON object, nothing else
                self.assertEqual(payload["failures"], recorded)
                self.assertIn("warnings", payload)
                self.assertNotIn("FAIL", out)
                self.assertNotIn("failures (showing", out)


class HelpAndDocsTests(unittest.TestCase):
    def test_crosscheck_help_terminology(self):
        out = io.StringIO()
        for argv in (["--help"], ["crosscheck", "--help"]):
            with self.subTest(argv=argv):
                out = io.StringIO()
                with redirect_stdout(out):
                    with self.assertRaises(SystemExit) as caught:
                        cli_mod.build_parser().parse_args(argv)
                self.assertEqual(caught.exception.code, 0)
                help_text = " ".join(out.getvalue().split())  # argparse wraps
                self.assertNotIn("independent simulator", help_text)
                if argv == ["--help"]:  # argparse lists subcommand help here
                    self.assertIn("independent Python model", help_text)

    def test_docs_consistency(self):
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        notes = (ROOT / "docs" / "RELEASE_NOTES.md").read_text(encoding="utf-8")
        makefile = (ROOT / "Makefile").read_text(encoding="utf-8")
        for label, text in (("README.md", readme), ("RELEASE_NOTES.md", notes)):
            with self.subTest(doc=label):
                self.assertRegex(text, r"\bfive\b")
                self.assertNotRegex(text, r"\bsix\b")
        self.assertIn(
            "> Snapshot as of v0.1.0 (five examples). See README.md for the current status.",
            notes)
        self.assertIn("check-all:", makefile)
        self.assertIn("make check-all", notes)
        self.assertIn("all five examples", notes)
        self.assertNotIn("three benchmarks currently complete", readme)
        self.assertIn("exit 3 is never a PASS", readme)


if __name__ == "__main__":
    unittest.main()
