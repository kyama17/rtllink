"""Issue #91 (P1): generic Lean probe OOM must be UNKNOWN/TIMEOUT, not FAIL.

stdlib unittest only: ``subprocess.run`` is mocked, so no Lean / Yosys build is
needed.  The tests pin the shared status vocabulary, the per-vector probe split,
the head-of-output diagnostics and the single-JSON / VCD contracts.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue91 -v
"""

from __future__ import annotations

import io
import json
import re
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

from rtllink import audit as audit_mod                   # noqa: E402
from rtllink import cli as cli_mod                       # noqa: E402
from rtllink import crosscheck as crosscheck_mod         # noqa: E402
from rtllink import generic_xcheck                       # noqa: E402
from rtllink import image_cache                          # noqa: E402
from rtllink import report as report_mod                 # noqa: E402
from rtllink.config import ConfigError, load_config      # noqa: E402
from tests.test_config_keys import _check_args, _patch_steps  # noqa: E402
from tests.test_generic_emitter import sandbox as generic_sandbox  # noqa: E402
from tests.test_issue75 import sandbox as pulse_sandbox  # noqa: E402

MODEL = "namespace RTLLink.Spec.Gen.MyCtrl\n"


def _flat(tmp: str | Path, *, vectors: int = 8, seed: int = 1
          ) -> tuple[dict, Path]:
    """Pinned generic fixture; only the generated model is stubbed out."""
    design = generic_sandbox(Path(tmp))
    config = design / "design.toml"
    flat = load_config(config).module_dict()
    Path(flat["model"]).write_text(MODEL, encoding="utf-8")
    return dict(flat, vectors=vectors, seed=seed), config


def _pulse_flat(tmp: str | Path, *, words_per_probe: int = 0
                ) -> tuple[dict, Path]:
    """2 regs + 2 outputs = 4 words, matching issue #91's SERV ALU probe."""
    design = pulse_sandbox(Path(tmp))
    config = design / "design.toml"
    flat = load_config(config).module_dict()
    Path(flat["model"]).write_text("namespace RTLLink.Spec.Gen.PulseCtrl\n",
                                   encoding="utf-8")
    return dict(flat, vectors=1, words_per_probe=words_per_probe), config


def _net(flat: dict):
    return generic_xcheck._Netlist(
        image_cache.load(Path(flat["netlist"])).json(), flat["module"])


def _init_state(net) -> dict:
    state = {}
    for reg in net.regs:
        cell = net.cells[reg["cell"]]
        ctype = cell["type"]
        value = 0
        if ctype in ("$adff", "$adffe"):
            value = generic_xcheck._param(cell, "ARST_VALUE", 0)
        elif ctype in ("$sdff", "$sdffe"):
            value = generic_xcheck._param(cell, "S_VALUE", 0)
        state[reg["field"]] = value & ((1 << reg["width"]) - 1)
    return state


def _passing_run(flat: dict):
    """A fake `lake env lean` answering each split probe from the netlist."""
    net = _net(flat)

    def fake(argv, **kwargs):
        text = Path(argv[-1]).read_text(encoding="utf-8")
        evals = [line for line in text.splitlines() if line.startswith("#eval ")]
        match = re.search(
            r"\.probe\s+(\{[^}]*\}|\S+)\s+(\{[^}]*\})\)\.getD", evals[0])
        state_expr, inputs_expr = match.group(1), match.group(2)
        if state_expr.startswith("{"):
            state = {name: int(value) for name, value in
                     re.findall(r"(\w+) := (\d+)", state_expr)}
        else:
            state = _init_state(net)
        inputs = {name: int(value) for name, value in
                  re.findall(r"(\w+) := (\d+)", inputs_expr)}
        expected = net.evaluate(state, inputs)
        want = [expected["state"][r["field"]] for r in net.regs]
        want += [expected["out"][f] for f, _, _ in net.outputs]
        # Each #eval names its own word index; word-level chunking leaves only
        # a subset of the words in a probe file.
        answers = [want[int(re.search(r"\.getD\s+(\d+)\s+0", line).group(1))]
                   for line in evals]
        stdout = "\n".join(str(value) for value in answers) + "\n"
        return SimpleNamespace(returncode=0, stdout=stdout, stderr="")

    return fake


def _run_cmd(func, args) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        code = func(args)
    return code, out.getvalue(), err.getvalue()


class ProbeStatusTests(unittest.TestCase):
    def test_sigkill_is_unknown_with_signal_and_head_diagnostics(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-kill-") as tmp:
            flat, _ = _flat(tmp, vectors=3)
            calls: list[Path] = []

            def fake(argv, **kwargs):
                calls.append(Path(argv[-1]))
                return SimpleNamespace(
                    returncode=-9, stdout="",
                    stderr="HEAD: out of memory\nsecond head line\n"
                           + "noise\n" * 6 + "TAIL_MARKER\n" * 200)

            with patch.object(generic_xcheck.subprocess, "run", side_effect=fake):
                result = generic_xcheck.run(flat)
        self.assertEqual(result["status"], "UNKNOWN")
        self.assertNotEqual(result["status"], "FAIL")
        self.assertFalse(result["pass"])
        self.assertFalse(result["ok"])
        self.assertEqual(result["probe_runs"], 1)  # stop: no N more OOMs
        self.assertEqual(len(calls), 1)
        failure = result["failures"][0]
        for token in ("return code -9", "SIGKILL", "OOM suspected",
                      "HEAD: out of memory", "second head line"):
            self.assertIn(token, failure)
        self.assertNotIn("TAIL_MARKER", failure)
        self.assertEqual(result["reason"], failure)
        self.assertEqual(result["probe_returncode"], -9)
        self.assertEqual(result["probe_signal"], "SIGKILL")

    def test_timeout_expired_is_timeout(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-timeout-") as tmp:
            flat, _ = _flat(tmp, vectors=2)

            def fake(argv, **kwargs):
                raise subprocess.TimeoutExpired(
                    argv, 300, output="timeout stdout head\n",
                    stderr="timeout stderr head\n")

            with patch.object(generic_xcheck.subprocess, "run", side_effect=fake):
                result = generic_xcheck.run(flat)
        self.assertEqual(result["status"], "TIMEOUT")
        self.assertFalse(result["pass"])
        self.assertIn("timed out after 300 s", result["failures"][0])
        self.assertIn("timeout stderr head", result["failures"][0])
        self.assertIsNone(result["probe_returncode"])
        self.assertIsNone(result["probe_signal"])

    def test_positive_returncode_stays_fail(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-fail-") as tmp:
            flat, _ = _flat(tmp, vectors=2)

            def fake(argv, **kwargs):
                return SimpleNamespace(
                    returncode=1, stdout="",
                    stderr="error: unknown constant 'x'\nsecond error line\n")

            with patch.object(generic_xcheck.subprocess, "run", side_effect=fake):
                result = generic_xcheck.run(flat)
        self.assertEqual(result["status"], "FAIL")
        self.assertFalse(result["pass"])
        self.assertIn("return code 1", result["failures"][0])
        self.assertIn("error: unknown constant 'x'", result["failures"][0])
        self.assertEqual(result["probe_returncode"], 1)
        self.assertIsNone(result["probe_signal"])

    def test_missing_lake_is_unknown_not_fail(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-nolake-") as tmp:
            flat, _ = _flat(tmp, vectors=1)
            with patch.object(generic_xcheck.subprocess, "run",
                              side_effect=OSError("no lake")):
                result = generic_xcheck.run(flat)
        self.assertEqual(result["status"], "UNKNOWN")
        self.assertIn("cannot run lake: no lake", result["failures"][0])
        self.assertIsNone(result["probe_returncode"])
        self.assertIsNone(result["probe_signal"])


class SplitProbeTests(unittest.TestCase):
    def test_each_vector_gets_its_own_probe(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-split-") as tmp:
            flat, _ = _flat(tmp, vectors=4)
            probes: list[str] = []
            fake = _passing_run(flat)

            def record(argv, **kwargs):
                probes.append(Path(argv[-1]).read_text(encoding="utf-8"))
                return fake(argv, **kwargs)

            with patch.object(generic_xcheck.subprocess, "run", side_effect=record):
                result = generic_xcheck.run(flat)
            net = _net(flat)
            expected_evals = len(net.regs) + len(net.outputs)
        self.assertEqual(result["status"], "PASS")
        self.assertTrue(result["pass"])
        self.assertEqual(result["probe_runs"], 4)
        self.assertEqual(len(probes), 4)
        for probe in probes:
            self.assertEqual(probe.count(MODEL.strip()), 1)
            self.assertEqual(sum(line.startswith("#eval ")
                                 for line in probe.splitlines()),
                             expected_evals)
        self.assertEqual(len(set(probes)), 4)  # distinct vector literals

    def test_eight_vector_pass_regression(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-pass8-") as tmp:
            flat, _ = _flat(tmp, vectors=8)
            with patch.object(generic_xcheck.subprocess, "run",
                              side_effect=_passing_run(flat)):
                result = crosscheck_mod.run(flat)
        self.assertEqual(result["status"], "PASS")
        self.assertTrue(result["pass"])
        self.assertEqual(result["checks"], 8)
        self.assertEqual(result["vectors"], 8)
        self.assertEqual(result["probe_runs"], 8)
        self.assertEqual(result["words_per_probe"], 0)
        self.assertIsNone(result["probe_returncode"])
        self.assertIsNone(result["probe_signal"])
        self.assertEqual(result["failures"], [])
        self.assertNotIn("vcd", result)

    def test_vector_cap_and_metadata_are_unchanged(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-cap-") as tmp:
            flat, _ = _flat(tmp, vectors=40, seed=7)
            with patch.object(generic_xcheck.subprocess, "run",
                              side_effect=_passing_run(flat)):
                result = generic_xcheck.run(flat)
        self.assertEqual(result["vectors"], 32)
        self.assertEqual(result["vectors_requested"], 40)
        self.assertIs(result["vectors_capped"], True)
        self.assertEqual(result["probe_runs"], 32)
        self.assertEqual(result["checks"], 32)

    def test_seed_changes_split_probe_vectors(self):
        first, second = [], []
        for index, bucket in ((1, first), (7, second)):
            with tempfile.TemporaryDirectory(prefix="rtllink-91-seed-") as tmp:
                flat, _ = _flat(tmp, vectors=4, seed=index)

                def record(argv, _bucket=bucket, **kwargs):
                    _bucket.append(Path(argv[-1]).read_text(encoding="utf-8"))
                    return _passing_run(flat)(argv, **kwargs)

                with patch.object(generic_xcheck.subprocess, "run",
                                  side_effect=record):
                    generic_xcheck.run(flat)
        self.assertEqual(len(first), 4)
        self.assertNotEqual(first, second)

    def test_four_words_become_four_subprocesses(self):
        # Reviewer follow-up: 1 vector x 4 output words -> 4 Lean calls.
        with tempfile.TemporaryDirectory(prefix="rtllink-91-words-") as tmp:
            flat, _ = _pulse_flat(tmp, words_per_probe=1)
            probes: list[str] = []
            fake = _passing_run(flat)

            def record(argv, **kwargs):
                probes.append(Path(argv[-1]).read_text(encoding="utf-8"))
                return fake(argv, **kwargs)

            with patch.object(generic_xcheck.subprocess, "run",
                              side_effect=record):
                result = generic_xcheck.run(flat)
        self.assertEqual(result["status"], "PASS")
        self.assertEqual(result["vectors"], 1)
        self.assertEqual(result["checks"], 1)  # one check per vector
        self.assertEqual(result["words_per_probe"], 1)
        self.assertEqual(result["probe_runs"], 4)
        self.assertEqual(len(probes), 4)
        for index, probe in enumerate(probes):
            evals = [line for line in probe.splitlines()
                     if line.startswith("#eval ")]
            self.assertEqual(len(evals), 1)
            self.assertIn(f".getD {index} 0", evals[0])

    def test_word_chunk_size_two(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-chunk2-") as tmp:
            flat, _ = _pulse_flat(tmp, words_per_probe=2)
            probes: list[str] = []
            fake = _passing_run(flat)

            def record(argv, **kwargs):
                probes.append(Path(argv[-1]).read_text(encoding="utf-8"))
                return fake(argv, **kwargs)

            with patch.object(generic_xcheck.subprocess, "run",
                              side_effect=record):
                result = generic_xcheck.run(flat)
        self.assertEqual(result["status"], "PASS")
        self.assertEqual(result["probe_runs"], 2)
        self.assertEqual(len(probes), 2)
        for probe, indices in zip(probes, ((0, 1), (2, 3))):
            evals = [line for line in probe.splitlines()
                     if line.startswith("#eval ")]
            self.assertEqual(len(evals), 2)
            for index in indices:
                self.assertTrue(any(f".getD {index} 0" in line
                                    for line in evals))

    def test_words_per_probe_from_design_config(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-cfg-") as tmp:
            design = generic_sandbox(Path(tmp), extra="words_per_probe = 1\n")
            config = design / "design.toml"
            flat = load_config(config).module_dict()
            self.assertEqual(flat["words_per_probe"], 1)
            Path(flat["model"]).write_text(MODEL, encoding="utf-8")
            flat = dict(flat, vectors=1)
            with patch.object(generic_xcheck.subprocess, "run",
                              side_effect=_passing_run(flat)):
                result = generic_xcheck.run(flat)
        # my_ctrl has 3 output words (r_q + flag_o + y_o).
        self.assertEqual(result["probe_runs"], 3)
        self.assertEqual(result["words_per_probe"], 1)
        self.assertEqual(result["checks"], 1)

        with tempfile.TemporaryDirectory(prefix="rtllink-91-badcfg-") as tmp:
            bad = generic_sandbox(Path(tmp),
                                  extra="words_per_probe = -1\n") / "design.toml"
            with self.assertRaisesRegex(ConfigError, "words_per_probe"):
                load_config(bad)


class ContractTests(unittest.TestCase):
    def test_crosscheck_cli_json_exit_three_without_fail_label(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-cli-") as tmp:
            _, config = _flat(tmp, vectors=2)

            def fake(argv, **kwargs):
                return SimpleNamespace(returncode=-9, stdout="", stderr="")

            with patch.object(generic_xcheck.subprocess, "run", side_effect=fake):
                code, out, _ = _run_cmd(
                    cli_mod.cmd_crosscheck,
                    SimpleNamespace(config=str(config), json=True))
        self.assertEqual(code, 3)
        payload = json.loads(out)  # single JSON object, no human lines
        self.assertEqual(payload["status"], "UNKNOWN")
        self.assertFalse(payload["pass"])
        self.assertEqual(payload["probe_returncode"], -9)
        self.assertEqual(payload["probe_signal"], "SIGKILL")
        self.assertNotIn("counterexample_vcd", payload)
        self.assertNotIn("FAIL", out)

    def test_crosscheck_cli_human_says_unknown(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-human-") as tmp:
            _, config = _flat(tmp, vectors=2)

            def fake(argv, **kwargs):
                raise subprocess.TimeoutExpired(argv, 300)

            with patch.object(generic_xcheck.subprocess, "run", side_effect=fake):
                code, out, _ = _run_cmd(
                    cli_mod.cmd_crosscheck,
                    SimpleNamespace(config=str(config), json=False))
        self.assertEqual(code, 3)
        self.assertIn("crosscheck generic: TIMEOUT", out)
        self.assertNotIn("FAIL", out)

    def test_check_json_reports_unresolved_step_and_exit_three(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-check-") as tmp:
            _, config = _flat(tmp, vectors=2)
            unresolved = {
                "status": "UNKNOWN", "pass": False, "ok": False,
                "checks": 1, "failures": ["crosscheck error: signal 9"],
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

    def test_unresolved_has_no_vcd_but_fail_still_does(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-91-vcd-") as tmp:
            flat, _ = _flat(tmp, vectors=2)
            unresolved = {"pass": False, "ok": False, "checks": 1,
                          "status": "UNKNOWN",
                          "failures": ["crosscheck error: signal 9"]}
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

    def test_audit_propagates_unresolved_crosscheck(self):
        example = ROOT / "examples" / "prim_fifo_sync"
        ctx = SimpleNamespace(lean_bin="lean", env={}, wall_s=0.0,
                              error=None, cwd="")
        for status, expected in (("UNKNOWN", "UNKNOWN"),
                                 ("TIMEOUT", "TIMEOUT")):
            with self.subTest(crosscheck=status):
                with tempfile.TemporaryDirectory(prefix="rtllink-91-audit-") as tmp:
                    base = Path(tmp)
                    vacuity = base / "vacuity.lean"
                    vacuity.write_text("-- vacuity\n", encoding="utf-8")
                    mutants = base / "mutants"
                    mutants.mkdir()
                    (mutants / "m0.lean").write_text("-- mutant\n",
                                                     encoding="utf-8")
                    cfg = {
                        "repo_root": ROOT, "example_dir": base,
                        "contract": example / "contract.json",
                        "vacuity": vacuity, "mutants_dir": mutants,
                        "lean_timeout_s": 2, "lean_timeout_source": "cli",
                    }
                    cc = {"pass": False, "ok": False, "checks": 1,
                          "status": status, "failures": ["crosscheck error"]}
                    with patch.object(audit_mod, "resolve_lean_env",
                                      return_value=ctx), \
                         patch.object(audit_mod, "run_lean_many",
                                      return_value=[(0, 0.1, ""),
                                                    (1, 0.1, "error: type mismatch")]), \
                         patch.object(audit_mod, "scan_axioms",
                                      return_value={"ok": True}):
                        detail = audit_mod.run(cfg, crosscheck_result=cc)
                self.assertEqual(detail["status"], expected)
                self.assertEqual(detail["crosscheck_status"], status)
                self.assertFalse(detail["pass"])


if __name__ == "__main__":
    unittest.main()
