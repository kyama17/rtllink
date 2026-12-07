"""Issue #11 (P2): design.toml keys that were parsed but never consumed.

stdlib unittest, no Lean required.  Run with:
    PYTHONPATH=cli python3 -m unittest tests.test_config_keys -v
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
from rtllink.config import ConfigError, load_config  # noqa: E402
from tests.test_issue7 import sandbox             # noqa: E402

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"


def _sandbox(tmp: Path, *, vectors: int | None = None, seed: int | None = None,
             vacuity_traces: int | None = None, extra_line: str = "") -> Path:
    """A private design with one non-default key changed in place."""
    design = sandbox(tmp)
    path = design / "design.toml"
    text = path.read_text(encoding="utf-8")
    substitutions = (
        ("vectors", vectors), ("seed", seed),
        ("vacuity_traces", vacuity_traces),
    )
    for key, value in substitutions:
        if value is not None:
            marker = f"{key} = "
            old = next(line for line in text.splitlines()
                       if line.strip().startswith(marker))
            text = text.replace(old, f"{key} = {value}", 1)
    if extra_line:
        text = text.replace("max_mutants = 64", f"max_mutants = 64\n{extra_line}", 1)
    path.write_text(text, encoding="utf-8")
    return design


def _check_args(path: Path, **overrides):
    values = dict(config=path, json=False, no_write=True, skip_crosscheck=False,
                  audit_backend=None, lean_timeout=None, no_report=True)
    values.update(overrides)
    return SimpleNamespace(**values)


def _patch_steps(stack: ExitStack) -> None:
    """Replace every pipeline step so no Lean/Yosys subprocess is needed."""
    stack.enter_context(patch.object(ir_mod, "inventory", return_value={"cells": 1}))
    stack.enter_context(patch.object(cli_mod, "_run_gen", return_value={"cells": 1}))
    stack.enter_context(patch.object(
        crosscheck_mod, "run", return_value={"pass": True, "checks": 1}))
    stack.enter_context(patch.object(
        audit_mod, "run", return_value={"pass": True, "ok": True, "checks": 1}))
    stack.enter_context(patch.object(
        xcheck_mod, "run", return_value={"pass": True, "checks": 1}))
    stack.enter_context(patch.object(
        report_mod, "write_report", side_effect=report_mod.build_report))


class ConfigKeyTests(unittest.TestCase):
    def test_module_dict_passes_vectors_seed_and_max_mutants(self):
        cfg = load_config(EXAMPLE / "design.toml")
        flat = cfg.module_dict()
        self.assertEqual(flat["vectors"], 2000)
        self.assertEqual(flat["seed"], 1)
        self.assertEqual(flat["max_mutants"], 64)
        # emit_templates / vacuity_traces deliberately stay out of module_dict.
        self.assertNotIn("emit_templates", flat)
        self.assertNotIn("vacuity_traces", flat)

    def test_default_examples_have_no_warnings(self):
        for path in sorted((ROOT / "examples").glob("*/design.toml")):
            with self.subTest(example=path.parent.name):
                self.assertEqual(load_config(path).warnings, ())

    def test_non_default_keys_warn_in_toml_order(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-config-") as tmp:
            design = _sandbox(Path(tmp), vectors=10, seed=7, vacuity_traces=5)
            warnings = load_config(design / "design.toml").warnings
        self.assertEqual(warnings, (
            "warning: design.toml: [crosscheck] vectors = 10 has no effect in "
            "exhaustive mode (set [crosscheck] exhaustive_limit to enable hybrid)",
            "warning: design.toml: [crosscheck] seed = 7 has no effect in "
            "exhaustive mode (set [crosscheck] exhaustive_limit to enable hybrid)",
            "warning: design.toml: [audit] vacuity_traces = 5 is unused (vacuity "
            "traces are fixed per crosscheck target); use 3",
        ))
        for warning in warnings:
            self.assertEqual(len(warning.splitlines()), 1)

    def test_unknown_key_and_table_warn_once(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-unknown-") as tmp:
            design = _sandbox(Path(tmp), extra_line="bogus_key = 1")
            text = (design / "design.toml").read_text(encoding="utf-8")
            (design / "design.toml").write_text(
                text + "\n[experimental]\nfuture_flag = true\n", encoding="utf-8")
            warnings = load_config(design / "design.toml").warnings
        self.assertIn(
            "warning: design.toml: [audit] unknown key bogus_key ignored", warnings)
        self.assertIn(
            "warning: design.toml: unknown table [experimental] ignored", warnings)
        self.assertEqual(len(warnings), len(set(warnings)))

    def test_emit_templates_is_a_silently_ignored_legacy_key(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-legacy-") as tmp:
            design = _sandbox(Path(tmp))
            text = (design / "design.toml").read_text(encoding="utf-8")
            self.assertIn("emit_templates = true", text)
            self.assertEqual(load_config(design / "design.toml").warnings, ())
            text = text.replace("emit_templates = true", "emit_templates = false")
            (design / "design.toml").write_text(text, encoding="utf-8")
            cfg = load_config(design / "design.toml")
            self.assertIs(cfg.emit_templates, False)
            self.assertEqual(cfg.warnings, ())

    def test_max_mutants_must_be_positive(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-limit-") as tmp:
            design = _sandbox(Path(tmp))
            text = (design / "design.toml").read_text(encoding="utf-8")
            (design / "design.toml").write_text(
                text.replace("max_mutants = 64", "max_mutants = 0"), encoding="utf-8")
            with self.assertRaisesRegex(ConfigError, "max_mutants must be a positive integer"):
                load_config(design / "design.toml")
            proc = subprocess.run(
                [sys.executable, str(ROOT / "rtllink"), "check",
                 str(design / "design.toml"), "--no-write", "--no-report"],
                cwd=ROOT, env={**os.environ, "PYTHONPATH": str(ROOT / "cli")},
                capture_output=True, text=True, timeout=120,
            )
            self.assertEqual(proc.returncode, 2, proc.stderr)
            lines = [line for line in proc.stderr.splitlines() if line.strip()]
            self.assertEqual(len(lines), 1)
            self.assertTrue(lines[0].startswith("error: "), lines)


class CrosscheckRegressionTests(unittest.TestCase):
    def test_exact_check_counts_are_invariant_to_vectors_and_seed(self):
        cfgs = {
            "prim_fifo_sync": {"name": "prim_fifo_sync", "repo_root": ROOT,
                               "example_dir": EXAMPLE,
                               "netlist": EXAMPLE / "data" / "prim_fifo_d2_w8.json"},
            "prim_arbiter_ppc": {"name": "prim_arbiter_ppc", "repo_root": ROOT,
                                 "netlist": ROOT / "examples" / "prim_arbiter_ppc"
                                            / "data" / "prim_arbiter_ppc_n4_edp0.json"},
            "prim_fifo_async": {"name": "prim_fifo_async", "repo_root": ROOT},
            "skid_buffer_x": {"name": "skid_buffer_x", "repo_root": ROOT,
                              "example_dir": ROOT / "examples" / "skid_buffer_x"},
            "prim_arbiter_wide": {"name": "prim_arbiter_wide", "repo_root": ROOT,
                                  "example_dir": ROOT / "examples" / "prim_arbiter_wide"},
        }
        expected = {"prim_fifo_sync": 3884, "prim_arbiter_ppc": 38270,
                    "prim_fifo_async": 598, "skid_buffer_x": 7344,
                    "prim_arbiter_wide": 62744}
        for target, checks in expected.items():
            with self.subTest(target=target):
                baseline = crosscheck_mod.run(dict(cfgs[target]))
                changed = dict(cfgs[target], vectors=10, seed=7)
                modified = crosscheck_mod.run(changed)
                self.assertEqual(baseline["checks"], checks)
                self.assertEqual(modified["checks"], checks)
                self.assertTrue(modified["pass"])
                self.assertEqual(modified["failures"], [])
                self.assertEqual(set(modified), set(baseline))
                for key in baseline:
                    self.assertEqual(modified[key], baseline[key], key)


class AuditCapTests(unittest.TestCase):
    def _cfg(self, mutants_dir: Path, limit: int) -> dict:
        return {
            "repo_root": ROOT,
            "example_dir": EXAMPLE,
            "contract": EXAMPLE / "contract.json",
            "vacuity": EXAMPLE / "audit" / "vacuity.lean",
            "mutants_dir": mutants_dir,
            "max_mutants": limit,
            "audit_backend": "process",
            "lean_timeout_s": 300,
            "crosscheck_result": {"pass": True, "checks": 1},
        }

    def _run(self, cfg: dict) -> dict:
        """Mock the Lean backend: every mutant is killed, vacuity typechecks."""
        vacuity = Path(cfg["vacuity"])

        def fake_many(paths, repo_root, ctx, timeout_s, jobs):
            return [(0, 0.0, "") if Path(p) == vacuity else (1, 0.0, "type error")
                    for p in paths]

        with ExitStack() as stack:
            stack.enter_context(patch.object(
                audit_mod, "audit_backend", return_value="process"))
            stack.enter_context(patch.object(
                audit_mod, "resolve_lean_env",
                return_value=SimpleNamespace(error=None, wall_s=0.0)))
            stack.enter_context(patch.object(
                audit_mod, "run_lean_many", side_effect=fake_many))
            return audit_mod.run(cfg, crosscheck_result={"pass": True, "checks": 1})

    def test_cap_round_robins_authors_and_marks_scope(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-audit-") as tmp:
            mutants_dir = Path(tmp) / "mutants"
            mutants_dir.mkdir()
            # Lexicographic order would drop every implementer mutant.
            for name in ("indep_a.lean", "indep_b.lean", "indep_c.lean",
                         "impl_a.lean", "impl_b.lean"):
                (mutants_dir / name).write_text("-- mutant\n", encoding="utf-8")
            result = self._run(self._cfg(mutants_dir, 2))
        self.assertEqual([m["file"] for m in result["mutants"]],
                         ["impl_a.lean", "indep_a.lean"])
        self.assertEqual(result["mutants_total"], 2)
        self.assertEqual(result["mutants_killed"], 2)
        self.assertEqual(result["mutants_total_on_disk"], 5)
        self.assertEqual(result["mutants_limit"], 2)
        self.assertIs(result["mutants_capped"], True)
        self.assertTrue(result["message"].endswith(
            "; mutants capped 2/5 (scope-reduced)"))
        self.assertTrue(result["pass"])

    def test_default_limit_leaves_report_byte_shape_unchanged(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-audit-") as tmp:
            mutants_dir = Path(tmp) / "mutants"
            mutants_dir.mkdir()
            for name in ("indep_a.lean", "impl_a.lean"):
                (mutants_dir / name).write_text("-- mutant\n", encoding="utf-8")
            result = self._run(self._cfg(mutants_dir, 64))
        self.assertEqual(len(result["mutants"]), 2)
        for key in ("mutants_total_on_disk", "mutants_limit", "mutants_capped"):
            self.assertNotIn(key, result)
        self.assertNotIn("scope-reduced", result["message"])

    def test_empty_mutants_dir_is_not_a_vacuous_pass(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-audit-") as tmp:
            result = self._run(self._cfg(Path(tmp) / "missing", 64))
        self.assertIs(result["mutants_ok"], False)
        self.assertEqual(result["status"], report_mod.FAIL)

    def test_zero_limit_is_a_config_error(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-audit-") as tmp:
            with self.assertRaisesRegex(ConfigError, "max_mutants must be a positive integer"):
                self._run(self._cfg(Path(tmp), 0))


class OutputChannelTests(unittest.TestCase):
    def test_check_json_has_warnings_and_clean_stderr(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-json-") as tmp:
            design = _sandbox(Path(tmp), vectors=10)
            with ExitStack() as stack:
                _patch_steps(stack)
                out, err = io.StringIO(), io.StringIO()
                with redirect_stdout(out), redirect_stderr(err):
                    code = cli_mod.cmd_check(_check_args(design / "design.toml",
                                                         json=True))
            report = json.loads(out.getvalue())  # one JSON object only
        self.assertEqual(code, 0)
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(report["summary"]["SKIP"], 1)
        self.assertEqual(report["warnings"], [
            "warning: design.toml: [crosscheck] vectors = 10 has no effect in "
            "exhaustive mode (set [crosscheck] exhaustive_limit to enable hybrid)"])
        self.assertEqual(err.getvalue(), "")

    def test_check_human_mode_warns_once_on_stderr(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-human-") as tmp:
            design = _sandbox(Path(tmp), vacuity_traces=5)
            with ExitStack() as stack:
                _patch_steps(stack)
                out, err = io.StringIO(), io.StringIO()
                with redirect_stdout(out), redirect_stderr(err):
                    code = cli_mod.cmd_check(_check_args(design / "design.toml"))
        self.assertEqual(code, 0)
        self.assertIn("exit=0 ", out.getvalue())
        self.assertEqual(err.getvalue().splitlines(), [
            "warning: design.toml: [audit] vacuity_traces = 5 is unused (vacuity "
            "traces are fixed per crosscheck target); use 3"])

    def test_error_path_keeps_exactly_one_error_line(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-error-") as tmp:
            design = _sandbox(Path(tmp), vectors=10)
            with ExitStack() as stack:
                _patch_steps(stack)
                stack.enter_context(patch.object(
                    ir_mod, "inventory", side_effect=ConfigError("bad input")))
                out, err = io.StringIO(), io.StringIO()
                with redirect_stdout(out), redirect_stderr(err):
                    code = cli_mod.cmd_check(_check_args(design / "design.toml"))
        self.assertEqual(code, 2)
        self.assertEqual(err.getvalue().splitlines(), ["error: bad input"])

    def test_single_command_json_carries_warnings(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-single-") as tmp:
            design = _sandbox(Path(tmp), seed=7)
            config = design / "design.toml"
            expected = [
                "warning: design.toml: [crosscheck] seed = 7 has no effect in "
                "exhaustive mode (set [crosscheck] exhaustive_limit to enable hybrid)"]

            with ExitStack() as stack:
                stack.enter_context(patch.object(
                    crosscheck_mod, "run",
                    return_value={"pass": True, "checks": 1}))
                out, err = io.StringIO(), io.StringIO()
                with redirect_stdout(out), redirect_stderr(err):
                    code = cli_mod.cmd_crosscheck(SimpleNamespace(
                        config=config, json=True))
            self.assertEqual(code, 0)
            self.assertEqual(json.loads(out.getvalue())["warnings"], expected)
            self.assertEqual(err.getvalue(), "")

            with ExitStack() as stack:
                stack.enter_context(patch.object(
                    audit_mod, "run",
                    return_value={"pass": True, "checks": 1}))
                out, err = io.StringIO(), io.StringIO()
                with redirect_stdout(out), redirect_stderr(err):
                    code = cli_mod.cmd_audit(SimpleNamespace(
                        config=config, json=True, audit_backend=None,
                        lean_timeout=None))
            self.assertEqual(code, 0)
            self.assertEqual(json.loads(out.getvalue())["warnings"], expected)
            self.assertEqual(err.getvalue(), "")

            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.cmd_doctor(SimpleNamespace(
                    config=None, config_opt=config, json=True))
            self.assertIn(code, (0, 1))
            self.assertEqual(json.loads(out.getvalue())["warnings"], expected)
            self.assertEqual(err.getvalue(), "")

    def test_init_template_drops_removed_key(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-11-init-") as tmp:
            target = Path(tmp) / "demo"
            with redirect_stdout(io.StringIO()):
                code = cli_mod.cmd_init(SimpleNamespace(
                    dir=str(target), top=None, force=False))
            self.assertEqual(code, 0)
            text = (target / "design.toml").read_text(encoding="utf-8")
        self.assertNotIn("emit_templates", text)
        self.assertIn("max_mutants = 64", text)
        self.assertIn("vacuity_traces = 3", text)

    def test_help_documents_json_warnings_field(self):
        out = io.StringIO()
        with redirect_stdout(out):
            with self.assertRaises(SystemExit):
                cli_mod.build_parser().parse_args(["check", "--help"])
        self.assertIn("warnings field", out.getvalue())


if __name__ == "__main__":
    unittest.main()
