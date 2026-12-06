"""Issue #1: single-process Lean audit backend.

Fast tests mock the ``lake exe`` invocation; the A/B test is opt-in because it
runs both real backends (about half a minute).  Enable it with
``RTLLINK_AUDIT_AB=1``.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import audit as audit_mod  # noqa: E402
from rtllink import cli as cli_mod  # noqa: E402
from rtllink import report as report_mod  # noqa: E402
from rtllink import yosys as yosys_mod  # noqa: E402
from rtllink.config import ConfigError  # noqa: E402

CFG = {
    "repo_root": ROOT,
    "example_dir": EXAMPLE,
    "contract": EXAMPLE / "contract.json",
    "vacuity": EXAMPLE / "audit" / "vacuity.lean",
    "mutants_dir": EXAMPLE / "audit" / "mutants",
    "model": ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimFifoD2.lean",
    "link": ROOT / "lean" / "RTLLink" / "Spec" / "PrimFifoLink.lean",
}


def _fake_report(n: int) -> dict:
    return {
        "version": 1,
        "pass": True,
        "vacuity": {"ok": True, "wall_s": 0.5, "snippet": "", "error_count": 0},
        "mutants": [{
            "killed": True,
            "wall_s": 0.1,
            "snippet": "error: tactic 'decide' failed",
            "author": "implementer",
        } for _ in range(n)],
        "mutants_total": n,
        "mutants_killed": n,
        "env_load_wall_s": 2.0,
        "total_wall_s": 3.0,
    }


class BackendSelectionTests(unittest.TestCase):
    def test_default_is_legacy_process(self):
        env = dict(os.environ)
        env.pop(audit_mod.AUDIT_BACKEND_ENV, None)
        with mock.patch.dict(os.environ, env, clear=True):
            self.assertEqual(audit_mod.audit_backend(CFG), "process")

    def test_cfg_and_env_overrides(self):
        env = dict(os.environ)
        env[audit_mod.AUDIT_BACKEND_ENV] = "lean-meta"
        with mock.patch.dict(os.environ, env, clear=True):
            self.assertEqual(audit_mod.audit_backend(CFG), "lean-meta")
            self.assertEqual(audit_mod.audit_backend(dict(CFG, audit_backend="process")),
                             "process")

    def test_design_toml_audit_table(self):
        env = dict(os.environ)
        env.pop(audit_mod.AUDIT_BACKEND_ENV, None)
        with tempfile.TemporaryDirectory(prefix="rtllink-backend-") as tmp:
            path = Path(tmp) / "design.toml"
            path.write_text('[audit]\nbackend = "lean-meta"\n', encoding="utf-8")
            cfg = dict(CFG, example_dir=Path(tmp))
            with mock.patch.dict(os.environ, env, clear=True):
                self.assertEqual(audit_mod.audit_backend(cfg), "lean-meta")
        # A bad backend value is a config/argument error (exit 2), not an
        # unresolved Lean result (exit 3) and not a proof failure (exit 1).
        with self.assertRaises(ConfigError):
            audit_mod.audit_backend({"audit_backend": "bogus"})

    def test_invalid_backend_is_config_error_not_unknown(self):
        with mock.patch.object(audit_mod, "scan_axioms", return_value={"ok": True}):
            with self.assertRaises(ConfigError):
                audit_mod.run(dict(CFG, audit_backend="bogus"),
                              crosscheck_result={"pass": True, "checks": 1})
        env = dict(os.environ)
        env["RTLLINK_AUDIT_BACKEND"] = "bogus"
        with mock.patch.dict(os.environ, env, clear=True):
            self.assertEqual(cli_mod.main(["audit", str(EXAMPLE / "design.toml")]), 2)

    def test_report_backend_records_only_the_used_value(self):
        vacuity = EXAMPLE / "audit" / "vacuity.lean"
        mutants = sorted((EXAMPLE / "audit" / "mutants").glob("*.lean"))
        proc = mock.Mock(returncode=0, stdout=json.dumps(_fake_report(len(mutants))), stderr="")
        with mock.patch.object(audit_mod.subprocess, "run", return_value=proc):
            result = audit_mod.run_lean_batch(dict(CFG, audit_backend="lean-meta"),
                                              vacuity, mutants, ROOT)
        self.assertEqual(result["backend"], "lean-meta")
        # The legacy path records "process"; no bogus/fallback value ever
        # reaches a report (audit_backend raises ConfigError instead).
        with mock.patch.object(audit_mod, "run_lean", return_value=(0, 0.1, "")):
            legacy = audit_mod.run(dict(CFG, audit_backend="process"),
                                   crosscheck_result={"pass": True, "checks": 1})
        self.assertEqual(legacy["backend"], "process")
        self.assertNotIn("backend_error", legacy)


class BatchInvocationTests(unittest.TestCase):
    def test_single_lake_exe_and_report_shape(self):
        vacuity = EXAMPLE / "audit" / "vacuity.lean"
        mutants = sorted((EXAMPLE / "audit" / "mutants").glob("*.lean"))
        proc = mock.Mock(returncode=0, stdout=json.dumps(_fake_report(len(mutants))), stderr="")
        cfg = dict(CFG, lean_timeout_s=2)
        with mock.patch.object(audit_mod.subprocess, "run", return_value=proc) as run:
            result = audit_mod.run_lean_batch(cfg, vacuity, mutants, ROOT)
        run.assert_called_once()
        argv = run.call_args.args[0]
        self.assertEqual(argv, ["lake", "exe", "rtllink-audit", "--manifest", "-"])
        # max(lean_timeout_s, 60 * (N + 1)), never the old hard-coded 300 s.
        self.assertEqual(run.call_args.kwargs["timeout"], max(2, 60 * (len(mutants) + 1)))
        manifest = json.loads(run.call_args.kwargs["input"])
        self.assertEqual(manifest["version"], 1)
        self.assertEqual(Path(manifest["vacuity"]), vacuity.resolve())
        self.assertEqual([Path(p) for p in manifest["mutants"]],
                         [p.resolve() for p in mutants])
        self.assertEqual(result["pass"], True)
        self.assertEqual(result["backend"], "lean-meta")
        self.assertEqual(result["vacuity_status"], "OK")
        self.assertIs(result["vacuity_ok"], True)
        self.assertEqual(result["mutants_killed"], 5)
        self.assertEqual(result["mutants_total"], len(mutants))
        self.assertEqual(result["mutants"][0]["status"], "fail")
        self.assertIs(result["mutants"][0]["killed"], True)
        self.assertEqual(result["mutants"][0]["exit_code"], 1)
        self.assertEqual(result["mutants"][0]["file"], mutants[0].name)
        self.assertEqual(result["mutants"][0]["author"],
                         "independent" if mutants[0].name.startswith("indep_")
                         else "implementer")
        self.assertIn("env_load_wall_s", result)

    def test_backend_errors_never_kill_mutants(self):
        vacuity = EXAMPLE / "audit" / "vacuity.lean"
        mutants = sorted((EXAMPLE / "audit" / "mutants").glob("*.lean"))
        for proc in (mock.Mock(returncode=2, stdout="", stderr="bad manifest"),
                     mock.Mock(returncode=0, stdout="not json", stderr="")):
            with mock.patch.object(audit_mod.subprocess, "run", return_value=proc):
                result = audit_mod.run_lean_batch(CFG, vacuity, mutants, ROOT)
            self.assertFalse(result["pass"])
            self.assertIsNone(result["vacuity_ok"])
            self.assertEqual(result["vacuity_status"], "UNKNOWN")
            self.assertEqual(result["mutants_killed"], 0)
            self.assertEqual(result["mutants_total"], len(mutants))
            self.assertTrue(all(m["status"] == "unknown" and m["killed"] is None
                                and m["exit_code"] is None for m in result["mutants"]))
            self.assertIn("backend_error", result)
        with mock.patch.object(audit_mod.subprocess, "run",
                               side_effect=subprocess.TimeoutExpired("lake", 1)):
            result = audit_mod.run_lean_batch(CFG, vacuity, mutants, ROOT)
        self.assertEqual(result["mutants_killed"], 0)
        self.assertIn("backend_error", result)

    def test_not_killed_exit_code_is_backward_compatible(self):
        vacuity = EXAMPLE / "audit" / "vacuity.lean"
        mutants = [EXAMPLE / "audit" / "mutants" / "mutant_full.lean"]
        report = _fake_report(1)
        report["mutants"][0]["killed"] = False
        report["mutants_total"] = 1
        report["mutants_killed"] = 0
        proc = mock.Mock(returncode=1, stdout=json.dumps(report), stderr="")
        with mock.patch.object(audit_mod.subprocess, "run", return_value=proc):
            result = audit_mod.run_lean_batch(CFG, vacuity, mutants, ROOT)
        self.assertEqual(result["mutants"][0]["status"], "ok")
        self.assertIs(result["mutants"][0]["killed"], False)
        self.assertEqual(result["mutants"][0]["exit_code"], 0)

    def test_inconsistent_report_never_kills_mutants(self):
        vacuity = EXAMPLE / "audit" / "vacuity.lean"
        mutants = sorted((EXAMPLE / "audit" / "mutants").glob("*.lean"))
        report = _fake_report(len(mutants))
        report["mutants_killed"] = 0  # disagrees with the per-file results
        proc = mock.Mock(returncode=1, stdout=json.dumps(report), stderr="")
        with mock.patch.object(audit_mod.subprocess, "run", return_value=proc):
            result = audit_mod.run_lean_batch(CFG, vacuity, mutants, ROOT)
        self.assertFalse(result["pass"])
        self.assertIsNone(result["vacuity_ok"])
        self.assertEqual(result["mutants_killed"], 0)
        self.assertEqual(result["mutants_total"], len(mutants))
        self.assertTrue(all(m["status"] == "unknown" and m["killed"] is None
                            for m in result["mutants"]))
        self.assertIn("backend_error", result)

    def test_unresolved_batch_uses_issue15_denominator(self):
        mutants = sorted((EXAMPLE / "audit" / "mutants").glob("*.lean"))
        batch = audit_mod._batch_error("tool failure", mutants)
        with mock.patch.object(audit_mod, "run_lean_batch", return_value=batch), \
             mock.patch.object(audit_mod, "scan_axioms", return_value={"ok": True}):
            detail = audit_mod.run(dict(CFG, audit_backend="lean-meta"),
                                   crosscheck_result={"pass": True, "checks": 1})
        self.assertEqual(detail["status"], report_mod.UNKNOWN)
        self.assertFalse(detail["pass"])
        self.assertIsNone(detail["vacuity_ok"])
        self.assertEqual(detail["mutants_unknown"], len(mutants))
        self.assertEqual(detail["mutants_evaluated"], 0)
        self.assertIsNone(detail["mutants_kill_rate"])
        self.assertIsNone(detail["mutants_ok"])
        self.assertIn(f"+{len(mutants)} UNKNOWN", detail["message"])
        self.assertEqual(report_mod.exit_code(
            [report_mod.StepResult("audit", detail["status"])]), 3)


@unittest.skipUnless(os.environ.get("RTLLINK_AUDIT_AB") == "1",
                     "set RTLLINK_AUDIT_AB=1 to run the slow A/B test")
class BackendParityTests(unittest.TestCase):
    def test_process_and_lean_meta_agree(self):
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        env = dict(os.environ)
        env.pop(audit_mod.AUDIT_BACKEND_ENV, None)
        with mock.patch.dict(os.environ, env, clear=True):
            legacy = audit_mod.run(dict(CFG, audit_backend="process"))
            meta = audit_mod.run(dict(CFG, audit_backend="lean-meta"))
        for key in ("pass", "status", "vacuity_ok", "mutants_killed",
                    "mutants_total", "mutants_evaluated"):
            self.assertEqual(legacy[key], meta[key], key)
        self.assertEqual(meta.get("backend"), "lean-meta")
        self.assertNotIn("backend_error", meta)


if __name__ == "__main__":
    unittest.main()
