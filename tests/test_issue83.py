"""Issue #83 (P2): no-effect warning contradicts the generic crosscheck path.

The generic crosscheck consumes ``[crosscheck] vectors`` / ``seed`` even when
``exhaustive_limit`` is unset, so a non-default value must not be reported as
having no effect.  stdlib unittest, no Lean/Yosys required: every subprocess is
mocked and the probe file is inspected instead of running ``lake env lean``.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue83 -v
"""

from __future__ import annotations

import io
import json
import sys
import tempfile
import unittest
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod            # noqa: E402
from rtllink import generic_xcheck            # noqa: E402
from rtllink import ir as ir_mod              # noqa: E402
from rtllink import yosys as yosys_mod        # noqa: E402
from rtllink.config import load_config        # noqa: E402
from tests.test_config_keys import (         # noqa: E402
    _check_args, _patch_steps, _sandbox as exhaustive_sandbox,
)
from tests.test_generic_emitter import sandbox as generic_sandbox  # noqa: E402
from tests.test_issue7 import sandbox as fifo_sandbox  # noqa: E402

VECTORS_WARNING = (
    "warning: design.toml: [crosscheck] vectors = 8 has no effect in "
    "exhaustive mode (set [crosscheck] exhaustive_limit to enable hybrid)")
SEED_WARNING = (
    "warning: design.toml: [crosscheck] seed = 7 has no effect in "
    "exhaustive mode (set [crosscheck] exhaustive_limit to enable hybrid)")


def generic_design(tmp: Path, *, target: str = "generic") -> Path:
    """Pinned generic fixture with non-default vectors/seed (issue #83 repro)."""
    return generic_sandbox(tmp, target=target, extra="vectors = 8\nseed = 7\n")


def run_cmd(func, args) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        code = func(args)
    return code, out.getvalue(), err.getvalue()


class WarningConditionTests(unittest.TestCase):
    def test_generic_emitter_and_target_have_no_warning(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-83-config-") as tmp:
            cfg = load_config(generic_design(Path(tmp)) / "design.toml")
            self.assertEqual(cfg.emitter, "generic")
            self.assertEqual(cfg.crosscheck_target, "generic")
            self.assertEqual(cfg.vectors, 8)
            self.assertEqual(cfg.seed, 7)
            self.assertEqual(cfg.warnings, ())
            flat = cfg.module_dict()
            self.assertEqual(flat["vectors"], 8)
            self.assertEqual(flat["seed"], 7)
            self.assertEqual(flat["emitter"], "generic")

    def test_target_none_still_uses_generic_emitter_path(self):
        # Issue #73: a generic emitter ignores target=none, so vectors/seed are
        # consumed by its independent crosscheck here too.
        with tempfile.TemporaryDirectory(prefix="rtllink-83-none-") as tmp:
            cfg = load_config(
                generic_design(Path(tmp), target="none") / "design.toml")
            self.assertEqual(cfg.crosscheck_target, "none")
            self.assertEqual(cfg.warnings, ())

    def test_target_generic_with_known_emitter_has_no_warning(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-83-target-") as tmp:
            design = fifo_sandbox(
                Path(tmp), extra='[crosscheck]\nsimulator = "python"\n'
                               'target = "generic"\nvectors = 8\nseed = 7\n')
            cfg = load_config(design / "design.toml")
            self.assertNotEqual(cfg.emitter, "generic")
            self.assertEqual(cfg.crosscheck_target, "generic")
            self.assertEqual(cfg.warnings, ())

    def test_generic_emitter_with_non_generic_target_has_no_warning(self):
        # Dispatch still takes the generic path via the emitter, even when an
        # explicit non-generic target is present (issue #73 / #83).
        with tempfile.TemporaryDirectory(prefix="rtllink-83-emitter-") as tmp:
            cfg = load_config(generic_design(
                Path(tmp), target="prim_fifo_sync") / "design.toml")
            self.assertEqual(cfg.emitter, "generic")
            self.assertNotEqual(cfg.crosscheck_target, "generic")
            self.assertEqual(cfg.warnings, ())

    def test_top_generic_with_non_generic_target_still_warns(self):
        # module_dict() always passes target/name, so dispatch never falls back
        # to `top`.  `top = "generic"` alone must not suppress the warning.
        with tempfile.TemporaryDirectory(prefix="rtllink-83-top-") as tmp:
            design = fifo_sandbox(
                Path(tmp), extra='[crosscheck]\nsimulator = "python"\n'
                                 'target = "prim_fifo_sync"\n'
                                 'vectors = 8\nseed = 7\n')
            text = (design / "design.toml").read_text(encoding="utf-8")
            (design / "design.toml").write_text(
                text.replace('top = "prim_fifo_sync"', 'top = "generic"', 1),
                encoding="utf-8")
            cfg = load_config(design / "design.toml")
            self.assertEqual(cfg.top, "generic")
            self.assertEqual(cfg.crosscheck_target, "prim_fifo_sync")
            self.assertEqual(cfg.module_dict()["target"], "prim_fifo_sync")
            self.assertEqual(cfg.warnings, (VECTORS_WARNING, SEED_WARNING))

    def test_exhaustive_and_hybrid_targets_keep_old_warnings(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-83-exhaustive-") as tmp:
            design = fifo_sandbox(
                Path(tmp), extra='[crosscheck]\nsimulator = "python"\n'
                                 'vectors = 8\nseed = 7\n')
            self.assertEqual(load_config(design / "design.toml").warnings,
                             (VECTORS_WARNING, SEED_WARNING))
            text = (design / "design.toml").read_text(encoding="utf-8")
            (design / "design.toml").write_text(
                text + "\nexhaustive_limit = 64\n", encoding="utf-8")
            self.assertEqual(load_config(design / "design.toml").warnings, ())


class CliWarningPathTests(unittest.TestCase):
    def test_human_commands_are_quiet_on_generic_design(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-83-cli-") as tmp:
            config = generic_design(Path(tmp)) / "design.toml"
            cases = (
                (cli_mod.cmd_doctor, SimpleNamespace(config=config, json=False),
                 None),
                (cli_mod.cmd_inventory, SimpleNamespace(config=config, json=False),
                 (ir_mod, "inventory")),
                (cli_mod.cmd_gen,
                 SimpleNamespace(config=config, json=False, check=False),
                 (cli_mod, "_run_gen")),
            )
            for func, args, mocked in cases:
                with self.subTest(command=func.__name__):
                    with ExitStack() as stack:
                        if mocked:
                            stack.enter_context(patch.object(
                                *mocked, return_value={
                                    "ok": True, "cells": 1,
                                    "message": "gen ok",
                                    "out": "gen/MyCtrl.lean"}))
                        else:
                            stack.enter_context(patch.object(
                                yosys_mod, "doctor", return_value={
                                    "tools": [], "notes": [], "ok": True,
                                    "missing_core": []}))
                        code, out, err = run_cmd(func, args)
                    self.assertEqual(code, 0, err)
                    self.assertNotIn("warning:", err)
                    self.assertNotIn("no effect in exhaustive mode", out)

    def test_check_human_and_json_are_quiet_on_generic_design(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-83-check-") as tmp:
            config = generic_design(Path(tmp)) / "design.toml"
            with ExitStack() as stack:
                _patch_steps(stack)
                code, out, err = run_cmd(
                    cli_mod.cmd_check, _check_args(config))
            self.assertEqual(code, 0, err)
            self.assertEqual(err, "")
            self.assertNotIn("no effect in exhaustive mode", out)
            with ExitStack() as stack:
                _patch_steps(stack)
                code, out, err = run_cmd(
                    cli_mod.cmd_check, _check_args(config, json=True))
            self.assertEqual(code, 0, err)
            report = json.loads(out)
            self.assertEqual(report["warnings"], [])
            self.assertEqual(err, "")

    def test_json_commands_carry_no_warnings_on_generic_design(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-83-json-") as tmp:
            config = generic_design(Path(tmp)) / "design.toml"
            cases = (
                (cli_mod.cmd_doctor, SimpleNamespace(
                    config=config, config_opt=None, json=True),
                 (yosys_mod, "doctor")),
                (cli_mod.cmd_inventory, SimpleNamespace(config=config, json=True),
                 (ir_mod, "inventory")),
                (cli_mod.cmd_gen, SimpleNamespace(
                    config=config, json=True, check=False),
                 (cli_mod, "_run_gen")),
            )
            for func, args, mocked in cases:
                with self.subTest(command=func.__name__):
                    with patch.object(*mocked, return_value={
                            "ok": True, "cells": 1, "tools": [], "notes": []}):
                        code, out, err = run_cmd(func, args)
                    self.assertEqual(code, 0, err)
                    self.assertEqual(json.loads(out)["warnings"], [])
                    self.assertEqual(err, "")

    def test_exhaustive_check_still_reports_the_warning(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-83-cli-warn-") as tmp:
            design = exhaustive_sandbox(Path(tmp), vectors=8, seed=7)
            config = design / "design.toml"
            with ExitStack() as stack:
                _patch_steps(stack)
                code, out, err = run_cmd(cli_mod.cmd_check, _check_args(config))
            self.assertEqual(code, 0)
            self.assertEqual(err.splitlines(), [VECTORS_WARNING, SEED_WARNING])
            self.assertEqual(
                load_config(config).warnings, (VECTORS_WARNING, SEED_WARNING))


class GenericProbeEffectTests(unittest.TestCase):
    def _run(self, flat_cfg, *, vectors: int, seed: int):
        Path(flat_cfg["model"]).write_text(
            "namespace RTLLink.Spec.Gen.MyCtrl\n", encoding="utf-8")
        flat = dict(flat_cfg, vectors=vectors, seed=seed)
        probes: list[str] = []

        def fake_run(argv, **_kwargs):
            text = Path(argv[-1]).read_text(encoding="utf-8")
            probes.append(text)
            evals = sum(line.startswith("#eval ") for line in text.splitlines())
            return SimpleNamespace(returncode=0,
                                   stdout="\n".join(["0"] * evals) + "\n",
                                   stderr="")

        # The stubbed `#eval` answers are all zero, so per-vector mismatches are
        # expected; only probe generation and metadata are under test here.
        with patch.object(generic_xcheck.subprocess, "run",
                          side_effect=fake_run):
            result = generic_xcheck.run(flat)
        self.assertEqual(result["checks"], result["vectors"])
        # Issue #91: one probe per vector, not one combined #eval file.
        self.assertEqual(len(probes), min(max(1, vectors), 32))
        return result, probes

    def test_vectors_eight_to_four_changes_the_probe_count(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-83-probe-") as tmp:
            cfg = load_config(generic_design(Path(tmp)) / "design.toml")
            eight, probes8 = self._run(cfg.module_dict(), vectors=8, seed=7)
            four, probes4 = self._run(cfg.module_dict(), vectors=4, seed=7)
        self.assertEqual(eight["vectors"], 8)
        self.assertEqual(four["vectors"], 4)
        evals8 = sum(line.startswith("#eval ") for probe in probes8
                     for line in probe.splitlines())
        evals4 = sum(line.startswith("#eval ") for probe in probes4
                     for line in probe.splitlines())
        self.assertGreater(evals8, 0)
        self.assertEqual(evals8, 2 * evals4)

    def test_seed_changes_generated_vectors(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-83-seed-") as tmp:
            cfg = load_config(generic_design(Path(tmp)) / "design.toml")
            one, probes1 = self._run(cfg.module_dict(), vectors=4, seed=1)
            seven, probes7 = self._run(cfg.module_dict(), vectors=4, seed=7)
        self.assertEqual(one["vectors"], 4)
        self.assertEqual(seven["vectors"], 4)
        self.assertNotEqual(probes1[0], probes7[0])

    def test_vector_cap_is_still_enforced(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-83-cap-") as tmp:
            cfg = load_config(generic_design(Path(tmp)) / "design.toml")
            result, probes = self._run(cfg.module_dict(), vectors=40, seed=7)
        self.assertEqual(result["vectors"], 32)
        self.assertEqual(result["vectors_requested"], 40)
        self.assertIs(result["vectors_capped"], True)
        self.assertEqual(result["checks"], 32)


if __name__ == "__main__":
    unittest.main()
