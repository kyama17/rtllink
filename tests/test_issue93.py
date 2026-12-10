"""Issue #93 (P2): Lean heartbeat exhaustion is resource exhaustion, not FAIL.

stdlib unittest only: ``subprocess.run`` is mocked, so no Lean / Yosys build is
needed.  The tests pin the UNKNOWN/exit-3/VCD contracts, the FAIL/TIMEOUT
precedence, the ``max_heartbeats`` -> ``set_option`` wiring and the small-design
PASS regression.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue93 -v
"""

from __future__ import annotations

import io
import json
import shutil
import sys
import tempfile
import unittest
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import audit as audit_mod                   # noqa: E402
from rtllink import cli as cli_mod                       # noqa: E402
from rtllink import crosscheck as crosscheck_mod         # noqa: E402
from rtllink import generic_xcheck                       # noqa: E402
from rtllink.config import ConfigError, load_config      # noqa: E402
from tests.test_audit_backend import _fake_report        # noqa: E402
from tests.test_config_keys import _check_args, _patch_steps  # noqa: E402
from tests.test_generic_emitter import sandbox as generic_sandbox  # noqa: E402
from tests.test_issue91 import _flat, _passing_run, _run_cmd  # noqa: E402

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"

# The real #93 message: rc=1, but a deterministic resource timeout.
HEARTBEAT_STDERR = (
    "Probe.lean:135:116: error: (deterministic) timeout at `whnf`,\n"
    "  maximum number of heartbeats (200000) has been reached\n"
)
DETERMINISTIC_STDERR = (
    "Probe.lean:1:1: error: (deterministic) timeout at `simp`\n"
)
# A generated model with an import header: Lean rejects `set_option` before it.
MODEL_WITH_IMPORT = (
    "-- generated header\n"
    "\n"
    "import Mathlib.Data.BitVec\n"
    "\n"
    "namespace RTLLink.Spec.Gen.MyCtrl\n"
)


def _record(flat: dict, *, probes: list[str] | None = None,
            fake=None):
    """Patch one Lean call, optionally recording the generated Probe.lean."""
    def run(argv, **kwargs):
        if probes is not None:
            probes.append(Path(argv[-1]).read_text(encoding="utf-8"))
        if fake is not None:
            return fake(argv, **kwargs)
        return SimpleNamespace(returncode=1, stdout="", stderr=HEARTBEAT_STDERR)

    return patch.object(generic_xcheck.subprocess, "run", side_effect=run)


class HeartbeatClassificationTests(unittest.TestCase):
    def test_heartbeat_with_rc_one_is_unknown_and_stops(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-93-hb-") as tmp:
            flat, _ = _flat(tmp, vectors=3)
            calls: list[Path] = []

            def fake(argv, **kwargs):
                calls.append(Path(argv[-1]))
                return SimpleNamespace(
                    returncode=1, stdout="",
                    stderr=HEARTBEAT_STDERR + "noise\n" * 3
                           + "TAIL_MARKER\n" * 200)

            with patch.object(generic_xcheck.subprocess, "run", side_effect=fake):
                result = generic_xcheck.run(flat)
        self.assertEqual(result["status"], "UNKNOWN")
        self.assertFalse(result["pass"])
        self.assertFalse(result["ok"])
        self.assertEqual(result["probe_runs"], 1)  # no 2 more resource deaths
        self.assertEqual(len(calls), 1)
        self.assertEqual(result["probe_returncode"], 1)
        self.assertIsNone(result["probe_signal"])
        failure = result["failures"][0]
        for token in ("return code 1", "heartbeats/resource exhausted",
                      "(deterministic) timeout at",
                      "maximum number of heartbeats (200000) has been reached"):
            self.assertIn(token, failure)
        self.assertNotIn("TAIL_MARKER", failure)  # head, not tail
        self.assertEqual(result["reason"], failure)

    def test_deterministic_timeout_pattern_alone_is_unknown(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-93-det-") as tmp:
            flat, _ = _flat(tmp, vectors=2)

            def fake(argv, **kwargs):
                return SimpleNamespace(returncode=1, stdout="",
                                       stderr=DETERMINISTIC_STDERR)

            with patch.object(generic_xcheck.subprocess, "run", side_effect=fake):
                result = generic_xcheck.run(flat)
        self.assertEqual(result["status"], "UNKNOWN")
        self.assertEqual(result["probe_returncode"], 1)
        self.assertIn("(deterministic) timeout at", result["failures"][0])

    def test_patterns_are_matched_in_stdout_and_case_insensitively(self):
        status, _, meta = generic_xcheck._classify_probe(
            1, "MAXIMUM NUMBER OF HEARTBEATS (200000) HAS BEEN REACHED\n", 300)
        self.assertEqual(status, "UNKNOWN")
        self.assertEqual(meta, {"returncode": 1, "signal": None})
        # A non-resource rc=1 error is unchanged, even with the word in it.
        status, message, _ = generic_xcheck._classify_probe(
            1, "error: unknown constant 'heartbeat'\n", 300)
        self.assertEqual(status, "FAIL")
        self.assertIn("return code 1", message)
        # rc=0 still passes and rc=None still times out.
        self.assertEqual(generic_xcheck._classify_probe(0, "", 300)[0], "PASS")
        self.assertEqual(generic_xcheck._classify_probe(None, "", 300)[0],
                         "TIMEOUT")

    def test_fail_takes_precedence_over_timeout_and_unknown(self):
        rank = generic_xcheck._merge_status
        self.assertEqual(rank("UNKNOWN", "TIMEOUT"), "TIMEOUT")
        self.assertEqual(rank("TIMEOUT", "UNKNOWN"), "TIMEOUT")
        self.assertEqual(rank("UNKNOWN", "FAIL"), "FAIL")
        self.assertEqual(rank("FAIL", "UNKNOWN"), "FAIL")
        self.assertEqual(rank("TIMEOUT", "FAIL"), "FAIL")
        self.assertEqual(rank("FAIL", "PASS"), "FAIL")
        self.assertEqual(rank(None, "UNKNOWN"), "UNKNOWN")
        self.assertEqual(rank("PASS", None), "PASS")


class ContractTests(unittest.TestCase):
    def test_crosscheck_cli_json_is_single_object_exit_three(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-93-cli-") as tmp:
            _, config = _flat(tmp, vectors=2)
            with _record({}):
                code, out, err = _run_cmd(
                    cli_mod.cmd_crosscheck,
                    SimpleNamespace(config=str(config), json=True))
        self.assertEqual(code, 3)
        payload = json.loads(out)  # no human lines before/after the JSON
        self.assertEqual(payload["status"], "UNKNOWN")
        self.assertFalse(payload["pass"])
        self.assertEqual(payload["probe_returncode"], 1)
        self.assertIsNone(payload["probe_signal"])
        self.assertNotIn("counterexample_vcd", payload)
        self.assertNotIn("FAIL", out)

    def test_crosscheck_cli_human_says_unknown(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-93-human-") as tmp:
            _, config = _flat(tmp, vectors=2)
            with _record({}):
                code, out, _ = _run_cmd(
                    cli_mod.cmd_crosscheck,
                    SimpleNamespace(config=str(config), json=False))
        self.assertEqual(code, 3)
        self.assertIn("crosscheck generic: UNKNOWN", out)
        self.assertNotIn("FAIL", out)

    def test_check_json_propagates_unknown_and_exit_three(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-93-check-") as tmp:
            _, config = _flat(tmp, vectors=2)
            unresolved = {
                "status": "UNKNOWN", "pass": False, "ok": False,
                "checks": 1, "failures": ["crosscheck error: heartbeat exhausted"],
            }
            with ExitStack() as stack:
                _patch_steps(stack)
                stack.enter_context(patch.object(
                    crosscheck_mod, "run", return_value=unresolved))
                code, out, _ = _run_cmd(
                    cli_mod.cmd_check, _check_args(config, json=True))
        report = json.loads(out)
        self.assertEqual(code, 3)
        self.assertEqual(report["exit_code"], 3)
        step = next(s for s in report["steps"] if s["name"] == "crosscheck")
        self.assertEqual(step["status"], "UNKNOWN")

    def test_audit_propagates_unknown_crosscheck(self):
        example = ROOT / "examples" / "prim_fifo_sync"
        ctx = SimpleNamespace(lean_bin="lean", env={}, wall_s=0.0,
                              error=None, cwd="")
        with tempfile.TemporaryDirectory(prefix="rtllink-93-audit-") as tmp:
            base = Path(tmp)
            vacuity = base / "vacuity.lean"
            vacuity.write_text("-- vacuity\n", encoding="utf-8")
            mutants = base / "mutants"
            mutants.mkdir()
            (mutants / "m0.lean").write_text("-- mutant\n", encoding="utf-8")
            cfg = {
                "repo_root": ROOT, "example_dir": base,
                "contract": example / "contract.json",
                "vacuity": vacuity, "mutants_dir": mutants,
                "lean_timeout_s": 2, "lean_timeout_source": "cli",
            }
            cc = {"pass": False, "ok": False, "checks": 1,
                  "status": "UNKNOWN", "failures": ["heartbeat exhausted"]}
            with patch.object(audit_mod, "resolve_lean_env", return_value=ctx), \
                 patch.object(audit_mod, "run_lean_many",
                              return_value=[(0, 0.1, ""),
                                            (1, 0.1, "error: type mismatch")]), \
                 patch.object(audit_mod, "scan_axioms", return_value={"ok": True}):
                detail = audit_mod.run(cfg, crosscheck_result=cc)
        self.assertEqual(detail["status"], "UNKNOWN")
        self.assertEqual(detail["crosscheck_status"], "UNKNOWN")
        self.assertFalse(detail["pass"])

    def test_unresolved_has_no_vcd_but_fail_still_does(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-93-vcd-") as tmp:
            flat, _ = _flat(tmp, vectors=2)
            unresolved = {"pass": False, "ok": False, "checks": 1,
                          "status": "UNKNOWN",
                          "failures": ["crosscheck error: heartbeat exhausted"]}
            with patch.object(generic_xcheck, "run", return_value=unresolved):
                result = crosscheck_mod.run(flat)
            self.assertEqual(result["status"], "UNKNOWN")
            for key in ("vcd", "vcd_sha256", "counterexample_vcd", "sources"):
                self.assertNotIn(key, result)

            mismatch = {"pass": False, "ok": False, "checks": 1,
                        "failures": ["vector 0: probe [1] != netlist [0]"]}
            with patch.object(generic_xcheck, "run", return_value=mismatch):
                failed = crosscheck_mod.run(flat)
            self.assertIn("counterexample_vcd", failed)
            self.assertIn("vcd", failed)


class MaxHeartbeatsTests(unittest.TestCase):
    def test_config_writes_set_option_after_import_in_probe(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-93-cfg-") as tmp:
            design = generic_sandbox(Path(tmp),
                                     extra="max_heartbeats = 400000\n")
            config = design / "design.toml"
            cfg = load_config(config)
            self.assertEqual(cfg.max_heartbeats, 400000)
            self.assertEqual(cfg.warnings, ())
            flat = cfg.module_dict()
            self.assertEqual(flat["crosscheck_max_heartbeats"], 400000)
            self.assertNotIn("max_heartbeats", flat)  # audit's own slot
            Path(flat["model"]).write_text(MODEL_WITH_IMPORT, encoding="utf-8")
            probes: list[str] = []
            with _record(dict(flat, vectors=1), probes=probes,
                         fake=_passing_run(dict(flat, vectors=1))):
                result = generic_xcheck.run(dict(flat, vectors=1))
        self.assertEqual(result["status"], "PASS")
        self.assertEqual(len(probes), 1)
        lines = probes[0].splitlines()
        option = lines.index("set_option maxHeartbeats 400000")
        imp = lines.index("import Mathlib.Data.BitVec")
        first_eval = next(i for i, line in enumerate(lines)
                          if line.startswith("#eval "))
        self.assertLess(imp, option)  # Lean forbids set_option before import
        self.assertLess(option, first_eval)
        self.assertEqual(lines[0], "-- generated header")

    def test_unset_keeps_probe_byte_identical(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-93-unset-") as tmp:
            design = generic_sandbox(Path(tmp))
            flat = load_config(design / "design.toml").module_dict()
            self.assertIsNone(flat["crosscheck_max_heartbeats"])
            self.assertNotIn("max_heartbeats", flat)
            Path(flat["model"]).write_text(MODEL_WITH_IMPORT, encoding="utf-8")
            probes: list[str] = []
            run = dict(flat, vectors=1)
            with _record(run, probes=probes, fake=_passing_run(run)):
                result = generic_xcheck.run(run)
        self.assertEqual(result["status"], "PASS")
        self.assertEqual(len(probes), 1)
        self.assertNotIn("set_option maxHeartbeats", probes[0])
        self.assertTrue(probes[0].startswith(MODEL_WITH_IMPORT + "\n"))

    def test_crosscheck_key_does_not_reach_audit_manifest(self):
        # Review follow-up: the user-facing key is [crosscheck] max_heartbeats,
        # but the flat cfg must namespace it so `run_lean_batch()` does not
        # silently set options.maxHeartbeats for vacuity / mutant typechecks.
        mutants = sorted((EXAMPLE / "audit" / "mutants").glob("*.lean"))
        with tempfile.TemporaryDirectory(prefix="rtllink-93-isolation-") as tmp:
            text = (EXAMPLE / "design.toml").read_text(encoding="utf-8")
            text = text.replace(
                "[crosscheck]\n", "[crosscheck]\nmax_heartbeats = 400000\n", 1)
            path = Path(tmp) / "design.toml"
            path.write_text(text, encoding="utf-8")
            base_cfg = load_config(EXAMPLE / "design.toml")
            data = Path(tmp) / "data"
            data.mkdir(exist_ok=True)
            shutil.copy2(base_cfg.netlist_image,
                         data / base_cfg.netlist_image.name)
            cfg = load_config(path).module_dict()
            self.assertEqual(cfg["crosscheck_max_heartbeats"], 400000)
            self.assertNotIn("max_heartbeats", cfg)
            # Audit inputs stay at the bundled example; only the config comes
            # from the temporary design carrying the crosscheck setting.
            base = base_cfg.module_dict()
            for key in ("contract", "vacuity", "mutants_dir"):
                cfg[key] = base[key]
            proc = SimpleNamespace(
                returncode=0, stdout=json.dumps(_fake_report(len(mutants))),
                stderr="")
            with patch.object(audit_mod.subprocess, "run",
                              return_value=proc) as run, \
                 patch.object(audit_mod, "scan_axioms",
                              return_value={"ok": True}):
                detail = audit_mod.run(
                    dict(cfg, audit_backend="lean-meta"),
                    crosscheck_result={"pass": True, "checks": 1})
        manifest = json.loads(run.call_args.kwargs["input"])
        self.assertNotIn("options", manifest)
        self.assertNotIn("maxHeartbeats", json.dumps(manifest))
        self.assertEqual(detail["status"], "PASS")

    def test_invalid_values_are_config_errors(self):
        for raw, expected in (("0", "positive integer"),
                              ("-1", "positive integer"),
                              ("true", "must be an integer")):
            with self.subTest(raw=raw):
                with tempfile.TemporaryDirectory(prefix="rtllink-93-badcfg-") as tmp:
                    design = generic_sandbox(
                        Path(tmp), extra=f"max_heartbeats = {raw}\n")
                    with self.assertRaisesRegex(ConfigError, expected):
                        load_config(design / "design.toml")


class RegressionTests(unittest.TestCase):
    def test_eight_vector_pass_regression(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-93-pass8-") as tmp:
            flat, _ = _flat(tmp, vectors=8)
            probes: list[str] = []
            with patch.object(generic_xcheck.subprocess, "run",
                              side_effect=_passing_run(flat)):
                result = crosscheck_mod.run(flat)
            # Probe text is checked in a second run with the recorder attached.
            with _record(flat, probes=probes, fake=_passing_run(flat)):
                generic_xcheck.run(flat)
        self.assertEqual(result["status"], "PASS")
        self.assertTrue(result["pass"])
        self.assertEqual(result["checks"], 8)
        self.assertEqual(result["vectors"], 8)
        self.assertEqual(result["probe_runs"], 8)
        self.assertEqual(result["failures"], [])
        self.assertNotIn("vcd", result)
        self.assertEqual(len(probes), 8)
        self.assertFalse(any("set_option maxHeartbeats" in p for p in probes))


if __name__ == "__main__":
    unittest.main()
