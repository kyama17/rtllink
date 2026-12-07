"""Issue #15: audit TIMEOUT / UNKNOWN semantics (stdlib unittest).

Run with:  PYTHONPATH=cli python3 -m unittest discover -s tests -v
The real short-timeout reproduction is opt-in:
    RTLLINK_AUDIT_TIMEOUT_TEST=1 python3 -m unittest tests.test_audit_status -v
"""

from __future__ import annotations

import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import audit as audit_mod          # noqa: E402
from rtllink import cli as cli_mod              # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink.config import (ConfigError, DEFAULT_LEAN_TIMEOUT, load_config)  # noqa: E402

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
SLOW = ROOT / "examples" / "prim_fifo_async"
CC = {"pass": True, "checks": 1}
AXIOMS = {"ok": True}


def _cfg(tmp: Path, n_mutants: int = 0, *, timeout_s: int = 2) -> dict:
    """A minimal audit cfg; Lean calls are mocked, only paths need to exist."""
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
        "lean_timeout_s": timeout_s,
        "lean_timeout_source": "cli",
    }


def _run(cfg: dict, results: list[tuple], crosscheck: dict | None = None) -> dict:
    """Inject (rc, wall, output) triples, in input order, at the parallel seam.

    Issue #4 replaced per-file ``run_lean`` calls with one ``run_lean_many``
    boundary (vacuity first, mutants in sorted glob order).  Patching there
    keeps every injected result and assertion unchanged.
    """
    ctx = SimpleNamespace(lean_bin="lean", env={}, wall_s=0.0, error=None, cwd="")
    with patch.object(audit_mod, "resolve_lean_env", return_value=ctx), \
         patch.object(audit_mod, "run_lean_many", return_value=results) as mocked, \
         patch.object(audit_mod, "scan_axioms", return_value=dict(AXIOMS)):
        detail = audit_mod.run(cfg, crosscheck_result=crosscheck or CC)
    paths = mocked.call_args.args[0]
    assert len(paths) == len(results), (len(paths), len(results))
    return detail


TIMED_OUT = (None, 1.0, "timed out after 2 s")
NO_LAKE = (None, 0.0, "cannot run lake: [Errno 2] No such file or directory")
SIGNAL = (-15, 0.1, "")
TYPE_ERROR = (1, 0.2, "error: type mismatch")
OK = (0, 0.2, "")


class ClassifyLeanTests(unittest.TestCase):
    def test_all_result_shapes(self):
        cases = [
            ((None, "timed out after 2 s"), ("timeout", "timed out after 2 s")),
            ((None, "cannot run lake: nope"), ("unknown", "cannot run lake: nope")),
            ((None, ""), ("unknown", "cannot run lake")),
            ((-15, ""), ("unknown", "terminated by signal 15")),
            ((-9, "killed"), ("unknown", "terminated by signal 9")),
            ((0, ""), ("ok", "")),
            ((1, "error: type mismatch"), ("fail", "")),
        ]
        for (rc, output), expected in cases:
            with self.subTest(rc=rc, output=output):
                self.assertEqual(audit_mod.classify_lean(rc, output), expected)


class AuditStatusTests(unittest.TestCase):
    def test_timeout_is_not_a_dead_or_live_mutant(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-timeout-") as tmp:
            detail = _run(_cfg(Path(tmp), 2), [TIMED_OUT, TIMED_OUT, TIMED_OUT])
        self.assertEqual(detail["status"], "TIMEOUT")
        self.assertFalse(detail["pass"])
        self.assertEqual(detail["vacuity_status"], "TIMEOUT")
        self.assertIsNone(detail["vacuity_ok"])
        self.assertEqual(detail["vacuity_reason"], "timed out after 2 s")
        for mutant in detail["mutants"]:
            self.assertEqual(mutant["status"], "timeout")
            self.assertIsNone(mutant["killed"])
            self.assertIsNone(mutant["exit_code"])
            self.assertEqual(mutant["reason"], "timed out after 2 s")
        self.assertEqual(detail["mutants_killed"], 0)
        self.assertEqual(detail["mutants_evaluated"], 0)
        self.assertEqual(detail["mutants_unknown"], 2)
        self.assertIsNone(detail["mutants_kill_rate"])
        self.assertIsNone(detail["mutants_ok"])
        self.assertIn("0/0 killed (+2 TIMEOUT; limit=2s)", detail["message"])
        self.assertEqual(detail["timeout_s"], 2)
        self.assertEqual(detail["timeout_source"], "cli")
        self.assertEqual(report_mod.exit_code(
            [report_mod.StepResult("audit", detail["status"])]), 3)

    def test_signal_death_is_unknown_not_killed(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-signal-") as tmp:
            detail = _run(_cfg(Path(tmp), 2), [OK, SIGNAL, TYPE_ERROR])
        self.assertEqual(detail["status"], "UNKNOWN")
        dead = detail["mutants"][0]
        self.assertEqual(dead["status"], "unknown")
        self.assertEqual(dead["reason"], "terminated by signal 15")
        self.assertIsNone(dead["killed"])
        self.assertEqual(dead["exit_code"], -15)  # raw rc preserved
        self.assertEqual(detail["mutants_killed"], 1)
        self.assertEqual(detail["mutants_evaluated"], 1)
        self.assertEqual(detail["mutants_unknown"], 1)
        self.assertEqual(detail["mutants_kill_rate"], 1.0)
        self.assertIsNone(detail["mutants_ok"])

    def test_launch_failure_is_unknown(self):
        # Keep one decided mutant so the zero-mutant FAIL rule does not mask
        # the classification being tested here.
        with tempfile.TemporaryDirectory(prefix="rtllink-nolake-") as tmp:
            detail = _run(_cfg(Path(tmp), 1), [NO_LAKE, TYPE_ERROR])
        self.assertEqual(detail["status"], "UNKNOWN")
        self.assertEqual(detail["vacuity_status"], "UNKNOWN")
        self.assertIsNone(detail["vacuity_ok"])
        self.assertEqual(detail["vacuity_reason"], NO_LAKE[2])
        self.assertFalse(detail["pass"])

    def test_type_error_is_fail_and_kills_mutant(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-fail-") as tmp:
            detail = _run(_cfg(Path(tmp), 1), [TYPE_ERROR, TYPE_ERROR])
        self.assertEqual(detail["status"], "FAIL")
        self.assertEqual(detail["vacuity_status"], "FAIL")
        self.assertIs(detail["vacuity_ok"], False)
        self.assertEqual(detail["mutants"][0]["status"], "fail")
        self.assertIs(detail["mutants"][0]["killed"], True)
        self.assertEqual(detail["mutants_killed"], 1)
        self.assertEqual(report_mod.exit_code(
            [report_mod.StepResult("audit", detail["status"])]), 1)

    def test_no_mutants_is_not_pass(self):
        """No mutants means the mutation audit never ran: never sign off."""
        with tempfile.TemporaryDirectory(prefix="rtllink-nomutants-") as tmp:
            detail = _run(_cfg(Path(tmp), 0), [OK])
        self.assertEqual(detail["status"], "FAIL")
        self.assertFalse(detail["pass"])
        self.assertEqual(detail["mutants_total"], 0)
        self.assertIs(detail["mutants_ok"], False)

    def test_all_proved_is_pass(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-pass-") as tmp:
            detail = _run(_cfg(Path(tmp), 2), [OK, TYPE_ERROR, TYPE_ERROR])
        self.assertEqual(detail["status"], "PASS")
        self.assertTrue(detail["pass"])
        self.assertIs(detail["vacuity_ok"], True)
        self.assertEqual(detail["mutants_killed"], 2)
        self.assertEqual(detail["mutants_evaluated"], 2)
        self.assertEqual(detail["mutants_unknown"], 0)
        self.assertEqual(detail["mutants_kill_rate"], 1.0)
        self.assertIs(detail["mutants_ok"], True)

    def test_fail_outranks_timeout(self):
        results = [OK, TIMED_OUT, TYPE_ERROR, OK, TYPE_ERROR]
        with tempfile.TemporaryDirectory(prefix="rtllink-mixed-") as tmp:
            detail = _run(_cfg(Path(tmp), 4), results)
        self.assertEqual(detail["status"], "FAIL")
        self.assertEqual(detail["mutants_killed"], 2)
        self.assertEqual(detail["mutants_evaluated"], 3)  # timeout excluded
        self.assertEqual(detail["mutants_unknown"], 1)
        self.assertIn("2/3 killed (+1 TIMEOUT; limit=2s)", detail["message"])

    def test_timeout_outranks_unknown(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-prio-") as tmp:
            detail = _run(_cfg(Path(tmp), 3), [OK, TIMED_OUT, TYPE_ERROR, SIGNAL])
        self.assertEqual(detail["status"], "TIMEOUT")
        self.assertEqual(detail["mutants_evaluated"], 1)
        self.assertEqual(detail["mutants_unknown"], 2)

    def test_zero_denominator(self):
        results = [OK, TIMED_OUT, SIGNAL, NO_LAKE, TIMED_OUT]
        with tempfile.TemporaryDirectory(prefix="rtllink-zero-") as tmp:
            detail = _run(_cfg(Path(tmp), 4), results)
        self.assertEqual(detail["mutants_evaluated"], 0)
        self.assertIsNone(detail["mutants_kill_rate"])
        self.assertEqual(detail["mutants_unknown"], 4)
        self.assertEqual(detail["status"], "TIMEOUT")

    def test_default_timeout_is_still_300(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-default-") as tmp:
            cfg = _cfg(Path(tmp), 1)
            cfg.pop("lean_timeout_s")
            cfg.pop("lean_timeout_source")
            detail = _run(cfg, [OK, TYPE_ERROR])
        self.assertEqual(detail["timeout_s"], DEFAULT_LEAN_TIMEOUT)
        self.assertEqual(detail["timeout_source"], "default")


class ReportContractTests(unittest.TestCase):
    def test_exit_codes(self):
        def code(*statuses):
            return report_mod.exit_code(
                [report_mod.StepResult(str(i), s) for i, s in enumerate(statuses)])

        self.assertEqual(code(report_mod.PASS, report_mod.SKIP), 0)
        self.assertEqual(code(report_mod.FAIL), 1)
        self.assertEqual(code(report_mod.ERROR), 1)
        self.assertEqual(code(report_mod.TIMEOUT), 3)
        self.assertEqual(code(report_mod.UNKNOWN), 3)
        self.assertEqual(code(report_mod.TIMEOUT, report_mod.FAIL), 1)

    def test_summary_and_schema(self):
        cfg = load_config(EXAMPLE / "design.toml")
        steps = [report_mod.StepResult("audit", report_mod.TIMEOUT)]
        generated = report_mod.build_report(cfg, steps)
        self.assertEqual(generated["schema_version"], 2)
        self.assertEqual(generated["exit_code"], 3)
        for status in ("PASS", "FAIL", "SKIP", "ERROR", "TIMEOUT", "UNKNOWN"):
            self.assertIn(status, generated["summary"])
        self.assertEqual(generated["summary"]["TIMEOUT"], 1)
        self.assertEqual(generated["summary"]["UNKNOWN"], 0)
        self.assertIn("3 = TIMEOUT/UNKNOWN", report_mod.markdown(generated))
        out = io.StringIO()
        with redirect_stdout(out):
            report_mod.print_summary(generated)
        self.assertIn("TIMEOUT=1 UNKNOWN=0", out.getvalue())

    def test_exit_zero_implies_no_unresolved(self):
        cfg = load_config(EXAMPLE / "design.toml")
        steps = [report_mod.StepResult("a", report_mod.PASS),
                 report_mod.StepResult("b", report_mod.SKIP)]
        generated = report_mod.build_report(cfg, steps)
        self.assertEqual(generated["exit_code"], 0)
        self.assertEqual(generated["summary"]["TIMEOUT"], 0)
        self.assertEqual(generated["summary"]["UNKNOWN"], 0)


class TimeoutConfigTests(unittest.TestCase):
    def test_design_default_and_comment_only(self):
        cfg = load_config(EXAMPLE / "design.toml")
        self.assertEqual(cfg.lean_timeout_s, DEFAULT_LEAN_TIMEOUT)
        self.assertEqual(cfg.lean_timeout_source, "default")
        self.assertEqual(cfg.module_dict()["lean_timeout_s"], DEFAULT_LEAN_TIMEOUT)

    def _config_with(self, tmp: Path, value: str) -> Path:
        text = (EXAMPLE / "design.toml").read_text(encoding="utf-8")
        # Keep the pinned image resolvable from the temporary directory:
        # [netlist] image must stay project-relative (config.py's path guard).
        image = EXAMPLE / "data" / "prim_fifo_d2_w8.json"
        (tmp / "data").mkdir(exist_ok=True)
        shutil.copy2(image, tmp / "data" / image.name)
        text = text.replace('mutants_dir = "audit/mutants"',
                            f'mutants_dir = "audit/mutants"\nlean_timeout_s = {value}')
        path = tmp / "design.toml"
        path.write_text(text, encoding="utf-8")
        return path

    def test_design_value_and_invalid_values(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-cfg-") as tmp:
            self.assertEqual(load_config(self._config_with(Path(tmp), "30")).lean_timeout_s, 30)
            for value in ("0", "-1", "3601", '"abc"'):
                with self.subTest(value=value):
                    with self.assertRaises(ConfigError):
                        load_config(self._config_with(Path(tmp), value))

    def test_env_beats_design_toml(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-env-") as tmp:
            path = self._config_with(Path(tmp), "30")
            with patch.dict(os.environ, {"RTLLINK_LEAN_TIMEOUT": "7"}):
                cfg = load_config(path)
            self.assertEqual(cfg.lean_timeout_s, 7)
            self.assertEqual(cfg.lean_timeout_source, "env")
            with patch.dict(os.environ, {"RTLLINK_LEAN_TIMEOUT": "abc"}):
                with self.assertRaises(ConfigError):
                    load_config(path)

    def test_cli_beats_env_and_design(self):
        cfg = load_config(EXAMPLE / "design.toml")
        with patch.dict(os.environ, {"RTLLINK_LEAN_TIMEOUT": "7"}):
            cfg = load_config(EXAMPLE / "design.toml")
        module = cli_mod._audit_config(
            cfg, SimpleNamespace(lean_timeout="5"))
        self.assertEqual(module["lean_timeout_s"], 5)
        self.assertEqual(module["lean_timeout_source"], "cli")
        for bad in ("0", "3601", "abc"):
            with self.subTest(bad=bad):
                with self.assertRaises(ConfigError):
                    cli_mod._audit_config(cfg, SimpleNamespace(lean_timeout=bad))

    def test_cli_audit_passes_override_and_rejects_unresolved(self):
        cfg = load_config(EXAMPLE / "design.toml")
        args = SimpleNamespace(config=str(EXAMPLE / "design.toml"), json=False,
                               lean_timeout="5")
        result = {
            "pass": True, "status": "PASS", "vacuity_ok": True, "vacuity_status": "OK",
            "mutants_killed": 1, "mutants_total": 1, "mutants_evaluated": 1,
            "mutants_unknown": 0, "crosscheck": {"checks": 1}, "contract_errors": [],
        }
        with patch.object(audit_mod, "run", return_value=result) as mocked:
            self.assertEqual(cli_mod.cmd_audit(args), 0)
        passed = mocked.call_args.args[0]
        self.assertEqual(passed["lean_timeout_s"], 5)
        self.assertEqual(passed["lean_timeout_source"], "cli")
        result["pass"] = False
        result["status"] = "TIMEOUT"
        with patch.object(audit_mod, "run", return_value=result):
            self.assertEqual(cli_mod.cmd_audit(args), 3)


@unittest.skipUnless(os.environ.get("RTLLINK_AUDIT_TIMEOUT_TEST") == "1",
                     "opt-in real short-timeout reproduction")
class ShortTimeoutReproductionTests(unittest.TestCase):
    def test_short_timeout_reports_unresolved_and_exit_3(self):
        env = dict(os.environ)
        env["PYTHONPATH"] = str(ROOT / "cli")
        proc = subprocess.run(
            [sys.executable, str(ROOT / "rtllink"), "check", str(SLOW / "design.toml"),
             "--no-write", "--lean-timeout", "2", "--json"],
            cwd=ROOT, env=env, capture_output=True, text=True, timeout=600,
        )
        self.assertEqual(proc.returncode, 3, proc.stdout[-3000:] + proc.stderr[-1500:])
        generated = json.loads((SLOW / "report.json").read_text(encoding="utf-8"))
        self.assertGreaterEqual(generated["summary"]["TIMEOUT"], 1)
        self.assertEqual(generated["exit_code"], 3)
        step = next(s for s in generated["steps"] if s["name"] == "audit")
        self.assertEqual(step["status"], "TIMEOUT")
        detail = step["detail"]
        self.assertEqual(detail["timeout_s"], 2)
        self.assertEqual(detail["timeout_source"], "cli")
        for mutant in detail["mutants"]:
            self.assertIn(mutant["killed"], (True, False, None))
            self.assertIn(mutant["status"],
                          ("killed", "survived", "timeout", "unknown"))
        timeouts = [m for m in detail["mutants"] if m["status"] == "timeout"]
        self.assertTrue(timeouts, detail["message"])
        self.assertEqual(detail["mutants_evaluated"],
                         detail["mutants_killed"] + detail["mutants_survived"])
        self.assertEqual(detail["mutants_total"],
                         detail["mutants_evaluated"] + detail["mutants_unknown"])


if __name__ == "__main__":
    unittest.main()
