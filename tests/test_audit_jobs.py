"""Issue #4 PR2: `--audit-jobs` / `[audit] jobs` and their precedence.

Stdlib unittest, no Lean required.  The real `jobs=1` smoke uses the bundled
example and is exercised by the command in docs/DESIGN.md, not here.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_audit_jobs -v
"""

from __future__ import annotations

import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import audit as audit_mod          # noqa: E402
from rtllink import cli as cli_mod              # noqa: E402
from rtllink import crosscheck as crosscheck_mod  # noqa: E402
from rtllink import ir as ir_mod                # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import xcheck as xcheck_mod        # noqa: E402
from rtllink.config import MAX_AUDIT_JOBS, ConfigError, load_config  # noqa: E402

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
DESIGN = EXAMPLE / "design.toml"
CC = {"pass": True, "checks": 1}
AXIOMS = {"ok": True}
ENV = audit_mod.AUDIT_JOBS_ENV


def _clean_env():
    """Patch dict that starts with no RTLLINK_AUDIT_JOBS in either direction."""
    patcher = mock.patch.dict(os.environ)
    patched = patcher.start()
    patched.pop(ENV, None)
    return patcher, patched


def _cfg(tmp: Path, n_mutants: int = 3, **overrides: object) -> dict:
    vacuity = tmp / "vacuity.lean"
    vacuity.write_text("-- vacuity\n", encoding="utf-8")
    mutants_dir = tmp / "mutants"
    mutants_dir.mkdir(exist_ok=True)
    for i in range(n_mutants):
        (mutants_dir / f"m{i}.lean").write_text("-- mutant\n", encoding="utf-8")
    cfg = {
        "repo_root": ROOT,
        "example_dir": tmp,
        "contract": EXAMPLE / "contract.json",
        "vacuity": vacuity,
        "mutants_dir": mutants_dir,
        "lean_timeout_s": 2,
        "lean_timeout_source": "cli",
    }
    cfg.update(overrides)
    return cfg


def _run(cfg: dict, jobs_seen: list[int]) -> dict:
    """Patch the parallel seam and record the worker count it was given."""
    ctx = SimpleNamespace(lean_bin="lean", env={}, wall_s=0.0, error=None, cwd="")

    def fake_many(paths, repo_root, context, timeout_s, jobs):
        jobs_seen.append(jobs)
        return [(0 if Path(p).name == "vacuity.lean" else 1, 0.0, f"OUT:{Path(p).name}")
                for p in paths]

    with mock.patch.object(audit_mod, "resolve_lean_env", return_value=ctx), \
         mock.patch.object(audit_mod, "run_lean_many", side_effect=fake_many), \
         mock.patch.object(audit_mod, "scan_axioms", return_value=dict(AXIOMS)):
        return audit_mod.run(cfg, crosscheck_result=dict(CC))


def _design(tmp: Path, *, jobs: str | None = None,
            extra: str = "") -> Path:
    """A private design.toml with a resolvable pinned image."""
    text = DESIGN.read_text(encoding="utf-8")
    image = EXAMPLE / "data" / "prim_fifo_d2_w8.json"
    (tmp / "data").mkdir(exist_ok=True)
    shutil.copy2(image, tmp / "data" / image.name)
    if jobs is not None:
        text = text.replace("max_mutants = 64",
                            f"max_mutants = 64\njobs = {jobs}", 1)
    if extra:
        text = text.replace("max_mutants = 64",
                            f"max_mutants = 64\n{extra}", 1)
    path = tmp / "design.toml"
    path.write_text(text, encoding="utf-8")
    return path


class PrecedenceTests(unittest.TestCase):
    def test_four_layers_in_order(self):
        cases = [
            ({}, None, 4, "default"),
            ({"audit_jobs_design": 3}, None, 3, "design.toml"),
            ({"audit_jobs_design": 3}, "2", 2, "env"),
            ({"audit_jobs": 1, "audit_jobs_design": 3}, "2", 1, "cli"),
        ]
        for cfg_extra, env_value, expected, source in cases:
            with self.subTest(expected=expected, source=source):
                patcher, env = _clean_env()
                try:
                    if env_value is not None:
                        env[ENV] = env_value
                    with mock.patch.object(audit_mod.os, "cpu_count", return_value=4):
                        got = audit_mod.audit_jobs_with_source(dict(cfg_extra), 6)
                    self.assertEqual(got, (expected, source))
                finally:
                    patcher.stop()

    def test_cli_wins_even_when_env_is_invalid(self):
        patcher, env = _clean_env()
        try:
            env[ENV] = "bogus"
            self.assertEqual(audit_mod.audit_jobs_with_source(
                {"audit_jobs": 4}, 6), (4, "cli"))
        finally:
            patcher.stop()

    def test_boundaries_and_invalid_values_in_every_layer(self):
        for value in (1, MAX_AUDIT_JOBS):
            with self.subTest(value=value):
                self.assertEqual(audit_mod.audit_jobs_with_source(
                    {"audit_jobs": value}, 6), (value, "cli"))
        for key, label in (("audit_jobs", "--audit-jobs"),
                           ("audit_jobs_design", "[audit] jobs")):
            for value in ("0", "33", "abc", "1.5", "", True):
                with self.subTest(key=key, value=value):
                    with self.assertRaises(ConfigError) as caught:
                        audit_mod.audit_jobs_with_source({key: value}, 6)
                    self.assertIn(label, str(caught.exception))
        for value in ("0", "33", "abc", "", "1.5"):
            with self.subTest(env=value):
                patcher, env = _clean_env()
                try:
                    env[ENV] = value
                    with self.assertRaisesRegex(
                            ConfigError, "RTLLINK_AUDIT_JOBS must be"):
                        audit_mod.audit_jobs_with_source({}, 6)
                finally:
                    patcher.stop()

    def test_legacy_wrapper_returns_only_the_number(self):
        patcher, _ = _clean_env()
        try:
            self.assertEqual(audit_mod.audit_jobs({"audit_jobs": 2}, 6), 2)
            self.assertEqual(audit_mod.audit_jobs({}, 0), 1)
        finally:
            patcher.stop()


class ConfigTests(unittest.TestCase):
    def test_jobs_is_a_known_key_and_reaches_module_dict(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-jobs-cfg-") as tmp:
            path = _design(Path(tmp), jobs="3")
            cfg = load_config(path)
        self.assertEqual(cfg.audit_jobs, 3)
        self.assertEqual(cfg.warnings, ())  # no unknown-key warning (#11)
        self.assertEqual(cfg.module_dict()["audit_jobs_design"], 3)
        self.assertNotIn("audit_jobs", cfg.module_dict())  # CLI-only slot

    def test_unset_jobs_and_bundled_examples(self):
        self.assertIsNone(load_config(DESIGN).audit_jobs)
        self.assertIsNone(load_config(DESIGN).module_dict()["audit_jobs_design"])
        for path in sorted((ROOT / "examples").glob("*/design.toml")):
            with self.subTest(example=path.parent.name):
                self.assertEqual(load_config(path).warnings, ())

    def test_invalid_toml_values_are_config_errors(self):
        for value in ("0", "33", '"abc"', "true", "1.5"):
            with self.subTest(value=value), tempfile.TemporaryDirectory(
                    prefix="rtllink-jobs-bad-") as tmp:
                path = _design(Path(tmp), jobs=value)
                with self.assertRaisesRegex(ConfigError, r"\[audit\] jobs must be"):
                    load_config(path)


class CliTests(unittest.TestCase):
    def test_parser_exposes_flag_on_audit_and_check(self):
        for argv in (["audit", str(DESIGN), "--audit-jobs", "2"],
                     ["check", str(DESIGN), "--audit-jobs", "2"]):
            with self.subTest(command=argv[0]):
                args = cli_mod.build_parser().parse_args(argv)
                self.assertEqual(args.audit_jobs, "2")
        for argv in (["audit", "--help"], ["check", "--help"]):
            with self.subTest(help=argv[0]):
                out = io.StringIO()
                with redirect_stdout(out):
                    with self.assertRaises(SystemExit) as caught:
                        cli_mod.build_parser().parse_args(argv)
                self.assertEqual(caught.exception.code, 0)
                self.assertIn("--audit-jobs", out.getvalue())
                self.assertIn("1..32", out.getvalue())

    def test_audit_config_normalises_cli_override(self):
        cfg = load_config(DESIGN)
        module = cli_mod._audit_config(
            cfg, SimpleNamespace(audit_backend=None, lean_timeout=None,
                                 audit_jobs="2"))
        self.assertEqual(module["audit_jobs"], 2)
        for bad in ("0", "33", "abc", True):
            with self.subTest(bad=bad):
                with self.assertRaisesRegex(ConfigError, "--audit-jobs must be"):
                    cli_mod._audit_config(
                        cfg, SimpleNamespace(audit_backend=None,
                                             lean_timeout=None, audit_jobs=bad))
        # Legacy call sites without the new attribute stay valid.
        legacy = cli_mod._audit_config(
            cfg, SimpleNamespace(audit_backend=None, lean_timeout=None))
        self.assertNotIn("audit_jobs", legacy)

    def test_cli_error_is_one_line_exit_two(self):
        patcher, _ = _clean_env()
        try:
            for argv in (
                ["audit", str(DESIGN), "--audit-jobs", "33"],
                ["check", str(DESIGN), "--audit-jobs", "0",
                 "--no-write", "--no-report"],
                ["audit", str(DESIGN), "--audit-jobs", "abc"],
            ):
                with self.subTest(argv=argv):
                    err = io.StringIO()
                    with redirect_stderr(err), redirect_stdout(io.StringIO()):
                        code = cli_mod.main(argv)
                    self.assertEqual(code, 2)
                    lines = [line for line in err.getvalue().splitlines() if line]
                    self.assertEqual(len(lines), 1, lines)
                    self.assertTrue(lines[0].startswith("error: --audit-jobs"), lines)
                    self.assertNotIn("Traceback", err.getvalue())
        finally:
            patcher.stop()

    def test_audit_json_stays_one_object_and_keeps_warnings(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-jobs-json-") as tmp:
            path = _design(Path(tmp), jobs="3", extra="bogus_key = 1")
            args = SimpleNamespace(config=path, json=True, audit_backend=None,
                                   lean_timeout=None, audit_jobs="1")
            result = {
                "pass": True, "status": "PASS", "vacuity_ok": True,
                "vacuity_status": "OK", "mutants_killed": 1, "mutants_total": 1,
                "mutants_evaluated": 1, "mutants_unknown": 0,
                "crosscheck": {"checks": 1}, "contract_errors": [],
            }
            out, err = io.StringIO(), io.StringIO()
            with mock.patch.object(audit_mod, "run", return_value=result) as run, \
                 redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.cmd_audit(args)
        self.assertEqual(code, 0)
        self.assertEqual(err.getvalue(), "")
        payload = json.loads(out.getvalue())  # no human line or warning on stdout
        self.assertEqual(payload["warnings"], [
            "warning: design.toml: [audit] unknown key bogus_key ignored"])
        self.assertEqual(run.call_args.args[0]["audit_jobs"], 1)

    def test_check_json_stays_one_object_with_override(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-jobs-check-") as tmp:
            path = _design(Path(tmp), jobs="3")
            args = SimpleNamespace(config=path, json=True, no_write=True,
                                   no_report=True, skip_crosscheck=False,
                                   audit_backend=None, lean_timeout=None,
                                   audit_jobs="2")
            with ExitStack() as stack:
                stack.enter_context(mock.patch.object(
                    ir_mod, "inventory", return_value={"cells": 1}))
                stack.enter_context(mock.patch.object(
                    cli_mod, "_run_gen", return_value={"cells": 1}))
                stack.enter_context(mock.patch.object(
                    crosscheck_mod, "run", return_value=dict(CC)))
                stack.enter_context(mock.patch.object(
                    xcheck_mod, "run", return_value={"pass": True, "checks": 1}))
                run = stack.enter_context(mock.patch.object(
                    audit_mod, "run",
                    return_value={"pass": True, "ok": True, "checks": 1}))
                stack.enter_context(mock.patch.object(
                    report_mod, "write_report",
                    side_effect=report_mod.build_report))
                out, err = io.StringIO(), io.StringIO()
                with redirect_stdout(out), redirect_stderr(err):
                    code = cli_mod.cmd_check(args)
        self.assertEqual(code, 0)
        self.assertEqual(err.getvalue(), "")
        report = json.loads(out.getvalue())
        self.assertEqual(report["schema_version"], 2)
        self.assertEqual(report["exit_code"], 0)
        self.assertIn("warnings", report)
        self.assertNotIn("reports:", out.getvalue())
        self.assertEqual(run.call_args.args[0]["audit_jobs"], 2)


class RunReportingTests(unittest.TestCase):
    def test_effective_jobs_reach_workers_and_report(self):
        patcher, env = _clean_env()
        try:
            with tempfile.TemporaryDirectory(prefix="rtllink-jobs-run-") as tmp:
                cases = [
                    ({}, None, 4, "default"),
                    ({"audit_jobs_design": 3}, None, 3, "design.toml"),
                    ({"audit_jobs_design": 3}, "2", 2, "env"),
                    ({"audit_jobs": 1, "audit_jobs_design": 3}, "2", 1, "cli"),
                ]
                for extra, env_value, expected, source in cases:
                    with self.subTest(source=source):
                        env.pop(ENV, None)
                        if env_value is not None:
                            env[ENV] = env_value
                        cfg = _cfg(Path(tmp), **extra)
                        jobs_seen: list[int] = []
                        with mock.patch.object(audit_mod.os, "cpu_count",
                                               return_value=4):
                            detail = _run(cfg, jobs_seen)
                        self.assertEqual(jobs_seen, [expected])
                        self.assertEqual(detail["audit_jobs"], expected)
                        self.assertEqual(detail["audit_jobs_source"], source)
                        self.assertEqual(detail["message"],
                                         "audit PASS: vacuity=OK, mutants=3/3 killed")
        finally:
            patcher.stop()

    def test_no_files_written_and_serial_baseline_still_passes(self):
        patcher, _ = _clean_env()
        try:
            with tempfile.TemporaryDirectory(prefix="rtllink-jobs-nowrite-") as tmp:
                cfg = _cfg(Path(tmp), audit_jobs=1)
                before = sorted(str(p) for p in Path(tmp).rglob("*"))
                jobs_seen: list[int] = []
                detail = _run(cfg, jobs_seen)
                after = sorted(str(p) for p in Path(tmp).rglob("*"))
        finally:
            patcher.stop()
        self.assertEqual(jobs_seen, [1])
        self.assertEqual(before, after)
        self.assertTrue(detail["pass"])
        self.assertEqual(detail["audit_jobs_source"], "cli")

    def test_lean_meta_has_no_worker_keys(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-jobs-meta-") as tmp:
            cfg = _cfg(Path(tmp), audit_jobs=2)
            mutants = sorted((Path(tmp) / "mutants").glob("*.lean"))
            batch = audit_mod._batch_error("tool failure", mutants)
            with mock.patch.object(audit_mod, "audit_backend", return_value="lean-meta"), \
                 mock.patch.object(audit_mod, "run_lean_batch", return_value=batch), \
                 mock.patch.object(audit_mod, "resolve_lean_env") as resolve, \
                 mock.patch.object(audit_mod, "scan_axioms", return_value=dict(AXIOMS)):
                detail = audit_mod.run(cfg, crosscheck_result=dict(CC))
        resolve.assert_not_called()
        self.assertNotIn("audit_jobs", detail)
        self.assertNotIn("audit_jobs_source", detail)


if __name__ == "__main__":
    unittest.main()
