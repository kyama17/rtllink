"""Issue #4: one ``lake env`` resolution + parallel direct ``lean`` calls.

Fast tests mock ``subprocess.run``; the real A/B (JOBS=1 vs default) is opt-in:

    RTLLINK_AUDIT_AB=1 python3 -m unittest tests.test_audit_parallel -v
"""

from __future__ import annotations

import contextlib
import io
import os
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path, PosixPath
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import audit as audit_mod          # noqa: E402
from rtllink import cli as cli_mod              # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink.config import ConfigError          # noqa: E402

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
CC = {"pass": True, "checks": 1}
AXIOMS = {"ok": True}


def _cfg(tmp: Path, n_mutants: int = 3, **overrides: object) -> dict:
    vacuity = tmp / "vacuity.lean"
    vacuity.write_text("-- vacuity\n", encoding="utf-8")
    mutants_dir = tmp / "mutants"
    mutants_dir.mkdir()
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


class _Sandbox:
    """A fake lake env dump with a real executable file for shutil.which."""

    def __init__(self, *, with_lean_in_path: bool = True,
                 executable: str = "lean", extra: dict | None = None):
        self._tmp = tempfile.TemporaryDirectory(prefix="rtllink-parallel-")
        self.root = Path(self._tmp.name)
        self.bin = self.root / "bin"
        self.bin.mkdir()
        self.sysroot = self.root / "sysroot"
        (self.sysroot / "bin").mkdir(parents=True)
        self.lean = self.bin / "lean"
        self.lean.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        self.lean.chmod(0o755)
        empty = self.root / "emptybin"
        empty.mkdir()
        path = (f"{self.bin}{os.pathsep}{empty}" if with_lean_in_path else str(empty))
        self.env = {
            "PATH": path,
            "LEAN_PATH": str(self.root / "lib"),
            "LEAN_SRC_PATH": str(self.root / "src"),
            "LEAN_SYSROOT": str(self.sysroot),
            "LD_LIBRARY_PATH": str(self.root / "ldlib"),
            "DYLD_LIBRARY_PATH": str(self.root / "dyldlib"),
        }
        if extra:
            self.env.update(extra)
        self.dump = "".join(f"{k}={v}\n" for k, v in self.env.items())

    def __enter__(self) -> "_Sandbox":
        return self

    def __exit__(self, *exc: object) -> None:
        self._tmp.cleanup()


def _runner(sandbox: _Sandbox, calls: list, outputs: dict,
            lake: object = None):
    """Mock subprocess.run: one lake env dump, then direct lean invocations."""

    def fake_run(argv: list[str], **kwargs: object):
        argv = list(argv)
        calls.append((argv, kwargs))
        if argv == ["lake", "env"]:
            if isinstance(lake, Exception):
                raise lake
            if lake is not None:
                return lake
            return SimpleNamespace(returncode=0, stdout=sandbox.dump,
                                   stderr="info: materialize\n")
        assert len(argv) == 2 and argv[0] == str(sandbox.lean), argv
        name = Path(argv[1]).name
        outcome = outputs[name]
        if callable(outcome):
            return outcome(argv, kwargs)
        rc, stdout, stderr = outcome
        return SimpleNamespace(returncode=rc, stdout=stdout, stderr=stderr)

    return fake_run


def _out(name: str, rc: int = 0) -> tuple:
    """First output line identifies the file; stderr must never become it."""
    return (rc, f"OUT:{name}\nerror: type mismatch", "info: noise\n")


def _all_out(names: list[str]) -> dict:
    return {n: _out(n, 0 if n == "vacuity.lean" else 1) for n in names}


def _semantics(detail: dict) -> tuple:
    return (detail["pass"], detail["status"], detail["vacuity_status"],
            detail["vacuity_ok"], detail["mutants_killed"],
            detail["mutants_total"], detail["mutants_evaluated"],
            detail["mutants_unknown"], detail["mutants_kill_rate"],
            detail["mutants_ok"],
            [(m["file"], m["status"], m["killed"], m["exit_code"])
             for m in detail["mutants"]])


class ResolveLeanEnvTests(unittest.TestCase):
    def test_single_dump_parses_stdout_only_and_resolves_lean(self):
        with _Sandbox() as sandbox, mock.patch.object(
                audit_mod.subprocess, "run",
                side_effect=_runner(sandbox, [], {}, None)) as run:
            ctx = audit_mod.resolve_lean_env(ROOT, 2)
        run.assert_called_once()
        argv = run.call_args.args[0]
        self.assertEqual(argv, ["lake", "env"])
        self.assertFalse(run.call_args.kwargs["shell"])
        self.assertEqual(run.call_args.kwargs["cwd"], str(ROOT))
        self.assertIsNone(ctx.error)
        self.assertEqual(ctx.lean_bin, str(sandbox.lean))
        self.assertEqual(ctx.env["LEAN_PATH"], sandbox.env["LEAN_PATH"])
        self.assertEqual(ctx.env["LEAN_SRC_PATH"], sandbox.env["LEAN_SRC_PATH"])
        self.assertEqual(ctx.env["LD_LIBRARY_PATH"], sandbox.env["LD_LIBRARY_PATH"])
        self.assertEqual(ctx.env["DYLD_LIBRARY_PATH"], sandbox.env["DYLD_LIBRARY_PATH"])
        self.assertNotIn("info", ctx.env)  # stderr is never parsed

    def test_failure_modes_are_unresolved_not_proof_results(self):
        cases = [
            (OSError("No such file or directory"), "cannot run lake"),
            (subprocess.TimeoutExpired("lake", 2), "timed out after 2 s"),
            (SimpleNamespace(returncode=2, stdout="", stderr="bad"), "cannot run lake"),
            (SimpleNamespace(returncode=0, stdout="PATH=/x\nLEAN_PATH=/y\n", stderr=""),
             "cannot run lake"),
        ]
        for lake, fragment in cases:
            with self.subTest(fragment=fragment), _Sandbox() as sandbox:
                with mock.patch.object(audit_mod.subprocess, "run",
                                       side_effect=_runner(sandbox, [], {}, lake)):
                    ctx = audit_mod.resolve_lean_env(ROOT, 2)
                self.assertIsNotNone(ctx.error)
                self.assertIn(fragment, ctx.error)
                self.assertEqual(ctx.lean_bin, "")
                self.assertEqual(ctx.env, {})

    def test_no_lean_anywhere_is_resolution_failure(self):
        with _Sandbox(with_lean_in_path=False) as sandbox:
            with mock.patch.object(audit_mod.subprocess, "run",
                                   side_effect=_runner(sandbox, [], {})):
                ctx = audit_mod.resolve_lean_env(ROOT, 2)
        self.assertIsNotNone(ctx.error)
        self.assertIn("no lean binary", ctx.error)

    def test_os_pathsep_and_windows_lean_exe_fallback(self):
        # PATH entries are joined with os.pathsep; lean is in the second one.
        with _Sandbox() as sandbox:
            with mock.patch.object(audit_mod.subprocess, "run",
                                   side_effect=_runner(sandbox, [], {})):
                ctx = audit_mod.resolve_lean_env(ROOT, 2)
            self.assertEqual(ctx.lean_bin, str(sandbox.lean))
            self.assertIn(os.pathsep, ctx.env["PATH"])

        # On Windows lean.exe lives in LEAN_SYSROOT/bin when PATH has no lean.
        with _Sandbox(with_lean_in_path=False) as sandbox:
            exe = sandbox.sysroot / "bin" / "lean.exe"
            exe.write_text("stub", encoding="utf-8")
            with mock.patch.object(audit_mod.os, "name", "nt"), \
                 mock.patch.object(audit_mod, "Path", PosixPath), \
                 mock.patch.object(audit_mod, "lean_env",
                                   return_value={"PATH": sandbox.env["PATH"]}), \
                 mock.patch.object(audit_mod.subprocess, "run",
                                   side_effect=_runner(sandbox, [], {})):
                ctx = audit_mod.resolve_lean_env(ROOT, 2)
            self.assertIsNone(ctx.error)
            self.assertEqual(ctx.lean_bin, str(exe))
            self.assertIn("DYLD_LIBRARY_PATH", ctx.env)


class ParallelInvocationTests(unittest.TestCase):
    def test_one_lake_env_and_direct_lean_per_file(self):
        names = ["vacuity.lean", "m0.lean", "m1.lean", "m2.lean"]
        with _Sandbox() as sandbox, tempfile.TemporaryDirectory(
                prefix="rtllink-par-invoke-") as tmp:
            cfg = _cfg(Path(tmp), 3)
            calls: list = []
            with mock.patch.object(audit_mod.subprocess, "run",
                                   side_effect=_runner(sandbox, calls,
                                                       _all_out(names))), \
                 mock.patch.object(audit_mod, "scan_axioms",
                                   return_value=dict(AXIOMS)):
                detail = audit_mod.run(cfg, crosscheck_result=dict(CC))
        lake = [c for c in calls if c[0] == ["lake", "env"]]
        lean = [c for c in calls if c[0] != ["lake", "env"]]
        self.assertEqual(len(lake), 1)  # exactly one resolution per audit
        self.assertEqual(len(lean), 4)  # vacuity + all mutants, directly
        self.assertTrue(all(a == [str(sandbox.lean), mock.ANY] for a, _ in lean))
        self.assertEqual(sorted(Path(a[1]).name for a, _ in lean), sorted(names))
        for _, kwargs in lean:
            self.assertEqual(kwargs["env"]["LEAN_PATH"], sandbox.env["LEAN_PATH"])
            self.assertEqual(kwargs["env"]["PATH"], sandbox.env["PATH"])
            self.assertEqual(kwargs["cwd"], str(ROOT))
            self.assertEqual(kwargs["timeout"], 2)
            self.assertFalse(kwargs["shell"])
        self.assertEqual(detail["status"], "PASS")
        self.assertEqual(detail["mutants_killed"], 3)
        self.assertEqual(detail["mutants_evaluated"], 3)
        self.assertEqual([m["snippet"] for m in detail["mutants"]],
                         ["OUT:m0.lean", "OUT:m1.lean", "OUT:m2.lean"])

    def test_input_order_independent_of_completion_order(self):
        release = threading.Event()
        names = ["vacuity.lean", "m0.lean", "m1.lean", "m2.lean"]
        outputs = _all_out(names)

        def late_vacuity(argv: list[str], kwargs: dict) -> SimpleNamespace:
            self.assertTrue(release.wait(10), "vacuity worker was never released")
            return SimpleNamespace(returncode=0, stdout="OUT:vacuity.lean", stderr="")

        def last_mutant(argv: list[str], kwargs: dict) -> SimpleNamespace:
            proc = SimpleNamespace(returncode=1, stdout="OUT:m2.lean", stderr="")
            release.set()  # vacuity finishes *after* every mutant here
            return proc

        outputs["vacuity.lean"] = late_vacuity
        outputs["m2.lean"] = last_mutant
        with _Sandbox() as sandbox, tempfile.TemporaryDirectory(
                prefix="rtllink-par-order-") as tmp:
            cfg = _cfg(Path(tmp), 3)
            calls: list = []
            with mock.patch.dict(os.environ, {"RTLLINK_AUDIT_JOBS": "4"}), \
                 mock.patch.object(audit_mod.subprocess, "run",
                                   side_effect=_runner(sandbox, calls, outputs)), \
                 mock.patch.object(audit_mod, "scan_axioms",
                                   return_value=dict(AXIOMS)):
                detail = audit_mod.run(cfg, crosscheck_result=dict(CC))
        self.assertEqual(detail["vacuity_status"], "OK")
        self.assertEqual(detail["vacuity_reason"], "")
        self.assertEqual([m["file"] for m in detail["mutants"]], names[1:])
        self.assertEqual([m["snippet"] for m in detail["mutants"]],
                         ["OUT:m0.lean", "OUT:m1.lean", "OUT:m2.lean"])
        self.assertEqual(len(calls), 5)

    def test_timeout_is_per_file_and_does_not_stop_other_workers(self):
        names = ["vacuity.lean", "m0.lean", "m1.lean", "m2.lean"]
        outputs = _all_out(names)

        def timed_out(argv: list[str], kwargs: dict):
            raise subprocess.TimeoutExpired("lean", 2)

        outputs["m1.lean"] = timed_out
        with _Sandbox() as sandbox, tempfile.TemporaryDirectory(
                prefix="rtllink-par-timeout-") as tmp:
            cfg = _cfg(Path(tmp), 3)
            calls: list = []
            with mock.patch.object(audit_mod.subprocess, "run",
                                   side_effect=_runner(sandbox, calls, outputs)), \
                 mock.patch.object(audit_mod, "scan_axioms",
                                   return_value=dict(AXIOMS)):
                detail = audit_mod.run(cfg, crosscheck_result=dict(CC))
        timed = detail["mutants"][1]
        self.assertEqual(timed["status"], "timeout")
        self.assertEqual(timed["reason"], "timed out after 2 s")
        self.assertIsNone(timed["killed"])
        self.assertEqual([m["status"] for m in detail["mutants"]],
                         ["fail", "timeout", "fail"])
        self.assertEqual(detail["mutants_evaluated"], 2)
        self.assertEqual(detail["status"], "TIMEOUT")
        self.assertEqual(report_mod.exit_code(
            [report_mod.StepResult("audit", detail["status"])]), 3)
        self.assertEqual(len(calls), 5)

    def test_signal_death_is_unknown_with_raw_exit_code(self):
        names = ["vacuity.lean", "m0.lean", "m1.lean", "m2.lean"]
        outputs = _all_out(names)
        outputs["m0.lean"] = (-15, "", "")
        with _Sandbox() as sandbox, tempfile.TemporaryDirectory(
                prefix="rtllink-par-signal-") as tmp:
            cfg = _cfg(Path(tmp), 3)
            with mock.patch.object(audit_mod.subprocess, "run",
                                   side_effect=_runner(sandbox, [], outputs)), \
                 mock.patch.object(audit_mod, "scan_axioms",
                                   return_value=dict(AXIOMS)):
                detail = audit_mod.run(cfg, crosscheck_result=dict(CC))
        dead = detail["mutants"][0]
        self.assertEqual(dead["status"], "unknown")
        self.assertEqual(dead["reason"], "terminated by signal 15")
        self.assertEqual(dead["exit_code"], -15)
        self.assertIsNone(dead["killed"])
        self.assertEqual(detail["mutants_evaluated"], 2)
        self.assertEqual(detail["status"], "UNKNOWN")

    def test_jobs_one_is_a_serial_baseline_and_matches_default(self):
        names = ["vacuity.lean", "m0.lean", "m1.lean", "m2.lean"]
        outputs = _all_out(names)
        state = {"active": 0, "max": 0}
        lock = threading.Lock()

        def tracked(name: str):
            rc = 0 if name == "vacuity.lean" else 1

            def worker(argv: list[str], kwargs: dict):
                with lock:
                    state["active"] += 1
                    state["max"] = max(state["max"], state["active"])
                time.sleep(0.02)
                with lock:
                    state["active"] -= 1
                return SimpleNamespace(returncode=rc, stdout=f"OUT:{name}", stderr="")
            return worker

        outputs = {name: tracked(name) for name in names}
        with _Sandbox() as sandbox, tempfile.TemporaryDirectory(
                prefix="rtllink-par-jobs-") as tmp:
            cfg = _cfg(Path(tmp), 3)
            with mock.patch.dict(os.environ, {"RTLLINK_AUDIT_JOBS": "1"}), \
                 mock.patch.object(audit_mod.subprocess, "run",
                                   side_effect=_runner(sandbox, [], outputs)), \
                 mock.patch.object(audit_mod, "scan_axioms",
                                   return_value=dict(AXIOMS)):
                serial = audit_mod.run(cfg, crosscheck_result=dict(CC))
            self.assertEqual(state["max"], 1)
            with mock.patch.dict(os.environ), \
                 mock.patch.object(audit_mod.subprocess, "run",
                                   side_effect=_runner(sandbox, [], outputs)), \
                 mock.patch.object(audit_mod, "scan_axioms",
                                   return_value=dict(AXIOMS)):
                os.environ.pop("RTLLINK_AUDIT_JOBS", None)
                parallel = audit_mod.run(cfg, crosscheck_result=dict(CC))
        self.assertEqual(_semantics(serial), _semantics(parallel))
        self.assertEqual(serial["status"], "PASS")

    def test_default_jobs_formula_and_bounds(self):
        with mock.patch.object(audit_mod.os, "cpu_count", return_value=4):
            self.assertEqual(audit_mod.audit_jobs({}, 6), 4)
            self.assertEqual(audit_mod.audit_jobs({}, 2), 2)
        with mock.patch.object(audit_mod.os, "cpu_count", return_value=16):
            self.assertEqual(audit_mod.audit_jobs({}, 16), 8)  # cap
        with mock.patch.object(audit_mod.os, "cpu_count", return_value=1):
            self.assertEqual(audit_mod.audit_jobs({}, 6), 1)
        self.assertEqual(audit_mod.audit_jobs({}, 0), 1)
        self.assertEqual(audit_mod.audit_jobs({"audit_jobs": 3}, 6), 3)
        with mock.patch.dict(os.environ, {"RTLLINK_AUDIT_JOBS": "5"}):
            self.assertEqual(audit_mod.audit_jobs({}, 6), 5)
        self.assertEqual(audit_mod.audit_jobs({}, 6), min(6, os.cpu_count() or 1, 8))

    def test_invalid_jobs_are_config_errors_with_exit_2(self):
        for value in ("0", "-1", "33", "abc", "1.5", ""):
            with self.subTest(value=value), mock.patch.dict(
                    os.environ, {"RTLLINK_AUDIT_JOBS": value}):
                with self.assertRaises(ConfigError):
                    audit_mod.audit_jobs({}, 4)
        with mock.patch.dict(os.environ, {"RTLLINK_AUDIT_JOBS": "33"}), \
             contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(cli_mod.main(["audit", str(EXAMPLE / "design.toml")]), 2)


class ResolutionFailureTests(unittest.TestCase):
    def test_every_file_unknown_zero_denominator_exit_3_no_fallback(self):
        failures = [
            (OSError("No such file or directory"), "cannot run lake"),
            (subprocess.TimeoutExpired("lake", 2), "timed out after 2 s"),
            (SimpleNamespace(returncode=1, stdout="", stderr="boom"), "cannot run lake"),
            (SimpleNamespace(returncode=0, stdout="LAKE=1\n", stderr=""),
             "cannot run lake"),
        ]
        for lake, fragment in failures:
            with self.subTest(fragment=fragment), _Sandbox() as sandbox, \
                 tempfile.TemporaryDirectory(prefix="rtllink-par-unresolved-") as tmp:
                cfg = _cfg(Path(tmp), 3)
                calls: list = []
                with mock.patch.object(audit_mod.subprocess, "run",
                                       side_effect=_runner(sandbox, calls, {}, lake)), \
                     mock.patch.object(audit_mod, "scan_axioms",
                                       return_value=dict(AXIOMS)):
                    detail = audit_mod.run(cfg, crosscheck_result=dict(CC))
                self.assertEqual(len(calls), 1)  # no silent per-file fallback
                self.assertEqual(detail["status"], "UNKNOWN")
                self.assertFalse(detail["pass"])
                self.assertEqual(detail["vacuity_status"], "UNKNOWN")
                self.assertIsNone(detail["vacuity_ok"])
                self.assertIn(fragment, detail["vacuity_reason"])
                self.assertTrue(all(m["status"] == "unknown" and m["killed"] is None
                                    and m["exit_code"] is None and m["snippet"] == ""
                                    and fragment in m["reason"]
                                    for m in detail["mutants"]))
                self.assertEqual(detail["mutants_killed"], 0)
                self.assertEqual(detail["mutants_evaluated"], 0)
                self.assertIsNone(detail["mutants_kill_rate"])
                self.assertIsNone(detail["mutants_ok"])
                self.assertIn("+3 UNKNOWN", detail["message"])
                self.assertNotIn("backend_error", detail)
                self.assertEqual(report_mod.exit_code(
                    [report_mod.StepResult("audit", detail["status"])]), 3)

    def test_lean_meta_does_not_resolve_the_process_environment(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-par-meta-") as tmp:
            cfg = _cfg(Path(tmp), 2)
            mutants = sorted((Path(tmp) / "mutants").glob("*.lean"))
            batch = audit_mod._batch_error("tool failure", mutants)
            with mock.patch.object(audit_mod, "run_lean_batch", return_value=batch), \
                 mock.patch.object(audit_mod, "scan_axioms",
                                   return_value=dict(AXIOMS)), \
                 mock.patch.object(audit_mod.subprocess, "run") as run:
                audit_mod.run(dict(cfg, audit_backend="lean-meta"),
                              crosscheck_result=dict(CC))
        run.assert_not_called()


@unittest.skipUnless(os.environ.get("RTLLINK_AUDIT_AB") == "1",
                     "set RTLLINK_AUDIT_AB=1 for the real process A/B test")
class ProcessParallelParityTests(unittest.TestCase):
    """Opt-in: process JOBS=1 (serial) must agree with default parallel jobs."""

    # All five by default; RTLLINK_AUDIT_AB_EXAMPLES can narrow a slow CI run.
    EXAMPLES = tuple(filter(None, os.environ.get(
        "RTLLINK_AUDIT_AB_EXAMPLES",
        "prim_fifo_sync,prim_fifo_async,prim_arbiter_ppc,"
        "prim_arbiter_wide,skid_buffer_x").split(",")))
    KEYS = ("pass", "status", "vacuity_status", "vacuity_ok", "mutants_killed",
            "mutants_total", "mutants_evaluated", "mutants_unknown",
            "mutants_kill_rate", "mutants_ok")

    def test_serial_and_default_parallel_agree(self):
        for name in self.EXAMPLES:
            with self.subTest(example=name):
                example = ROOT / "examples" / name
                cfg = {
                    "repo_root": ROOT,
                    "example_dir": example,
                    "contract": example / "contract.json",
                    "vacuity": example / "audit" / "vacuity.lean",
                    "mutants_dir": example / "audit" / "mutants",
                }
                with mock.patch.dict(os.environ):
                    os.environ.pop("RTLLINK_AUDIT_JOBS", None)
                    os.environ["RTLLINK_AUDIT_JOBS"] = "1"
                    serial = audit_mod.run(cfg, crosscheck_result=dict(CC))
                with mock.patch.dict(os.environ):
                    os.environ.pop("RTLLINK_AUDIT_JOBS", None)
                    parallel = audit_mod.run(cfg, crosscheck_result=dict(CC))
                for key in self.KEYS:
                    self.assertEqual(serial[key], parallel[key], f"{name}: {key}")
                self.assertEqual(
                    [(m["file"], m["status"], m["killed"]) for m in serial["mutants"]],
                    [(m["file"], m["status"], m["killed"]) for m in parallel["mutants"]])


if __name__ == "__main__":
    unittest.main()
