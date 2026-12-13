"""issue #12 (P2): argument-less `doctor` resolves the default design.toml.

The command must name the config it checked, keep the #6 unpinned contract and
the single-JSON-object contract, and fail with a canonical config error when no
config can be resolved at all.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_doctor_default -v
"""

from __future__ import annotations

import contextlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod  # noqa: E402
from rtllink import yosys as yosys_mod  # noqa: E402
from rtllink.config import ConfigError  # noqa: E402

EXAMPLE_CONFIG = ROOT / "examples" / "prim_fifo_sync" / "design.toml"
DEFAULT_LABEL = "examples/prim_fifo_sync/design.toml"
CANONICAL_ERROR = "error: no design.toml found; pass one explicitly"
# Issue #113: a copied CLI tree (no checkout markers) is now told how to start.
WHEEL_ERROR = (
    "error: no design.toml found; standalone PyPI wheel: run "
    "`rtllink init <dir>`, then `rtllink doctor <dir>/design.toml`"
)


def run(*args, cwd: Path = ROOT, debug: bool = False) -> subprocess.CompletedProcess:
    env = {**os.environ, "PYTHONPATH": str(ROOT / "cli"),
           "RTLLINK_DEBUG": "1" if debug else "0"}
    return subprocess.run(
        [sys.executable, str(ROOT / "rtllink"), *map(str, args)],
        cwd=cwd, env=env, capture_output=True, text=True, timeout=600,
    )


def expected_exit() -> int:
    """The #6 contract: doctor is 0 only when every core tool responds."""
    return 0 if yosys_mod.lean_available() else 1


class DefaultConfigTests(unittest.TestCase):
    def test_argumentless_doctor_names_default_and_reports_a_pinned_image(self):
        proc = run("doctor")
        self.assertEqual(proc.returncode, expected_exit(), proc.stdout + proc.stderr)
        lines = proc.stdout.splitlines()
        self.assertEqual(lines[0], f"checking design.toml: {DEFAULT_LABEL}")
        self.assertIn("  - pinned netlist image: present", lines)
        self.assertNotIn("pinned netlist image: MISSING", proc.stdout)
        self.assertEqual(proc.stderr, "")

    def test_project_dir_config_is_resolved_without_arguments(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue12-") as tmp:
            design = Path(tmp) / "my-block"
            self.assertEqual(run("init", design).returncode, 0)
            proc = run("doctor", cwd=design)
            self.assertEqual(proc.returncode, expected_exit(), proc.stdout + proc.stderr)
            lines = proc.stdout.splitlines()
            self.assertEqual(lines[0], "checking design.toml: design.toml")
            self.assertIn(
                "  - pinned image: UNPINNED — run `rtllink synth` before "
                "inventory/gen/crosscheck", lines)
            self.assertNotIn("pinned netlist image: MISSING", proc.stdout)
            self.assertNotIn("pinned netlist image: present", proc.stdout)
            self.assertEqual(proc.stderr, "")

            # The unpinned sentinel must survive the default-config path in the
            # JSON channel too (still one object, still a single header-free stdout).
            proc = run("doctor", "--json", cwd=design)
            payload = json.loads(proc.stdout)
            self.assertEqual(proc.returncode, expected_exit(), proc.stderr)
            self.assertEqual(payload["design_toml"], "design.toml")
            self.assertIn(
                "pinned image: UNPINNED — run `rtllink synth` before "
                "inventory/gen/crosscheck", payload["notes"])
            self.assertNotIn("pinned netlist image: MISSING", payload["notes"])
            self.assertNotIn("checking design.toml:", proc.stdout)
            self.assertEqual(proc.stderr, "")

    def test_explicit_path_is_displayed_and_priority_is_unchanged(self):
        proc = run("doctor", EXAMPLE_CONFIG, "--json")
        self.assertEqual(json.loads(proc.stdout)["design_toml"], DEFAULT_LABEL)
        with tempfile.TemporaryDirectory(prefix="rtllink-issue12-priority-") as tmp:
            first = Path(tmp) / "first"
            second = Path(tmp) / "second"
            self.assertEqual(run("init", first).returncode, 0)
            self.assertEqual(run("init", second).returncode, 0)
            positional = run("doctor", second / "design.toml", "--json")
            self.assertEqual(json.loads(positional.stdout)["design_toml"],
                             str((second / "design.toml").resolve()))
            # --config wins over the positional argument and the default.
            option = run("doctor", "--config", first / "design.toml",
                         second / "design.toml", "--json")
            self.assertEqual(json.loads(option.stdout)["design_toml"],
                             str((first / "design.toml").resolve()))


class MissingConfigTests(unittest.TestCase):
    def test_default_resolution_failure_is_a_canonical_exit_two(self):
        for debug in (False, True):
            with self.subTest(debug=debug):
                out, err = io.StringIO(), io.StringIO()
                with mock.patch.object(
                    cli_mod, "_default_config",
                    side_effect=ConfigError("no design.toml found; pass one explicitly"),
                ), mock.patch.dict(os.environ, {"RTLLINK_DEBUG": "1" if debug else "0"}), \
                     contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                    code = cli_mod.main(["doctor"])
                self.assertEqual(code, 2)
                self.assertEqual(out.getvalue(), "")
                lines = err.getvalue().splitlines()
                self.assertEqual(lines[0], CANONICAL_ERROR)
                if debug:
                    self.assertIn("Traceback (most recent call last):", err.getvalue())
                else:
                    self.assertEqual(lines, [CANONICAL_ERROR])

    def test_outside_repository_no_config_prints_nothing_on_stdout(self):
        """End-to-end: a copied package without the repo's example fallback."""
        with tempfile.TemporaryDirectory(prefix="rtllink-issue12-outside-") as tmp:
            tree = Path(tmp)
            package = tree / "cli" / "rtllink"
            package.mkdir(parents=True)
            for source in (ROOT / "cli" / "rtllink").glob("*.py"):
                shutil.copy2(source, package / source.name)
            launcher = tree / "rtllink"
            launcher.write_text(
                "#!/usr/bin/env python3\n"
                "import sys\n"
                "from pathlib import Path\n"
                "sys.path.insert(0, str(Path(__file__).resolve().parent / 'cli'))\n"
                "from rtllink.cli import main\n"
                "raise SystemExit(main())\n",
                encoding="utf-8",
            )
            work = tree / "work"          # no design.toml, no examples/ anywhere
            work.mkdir()
            for debug in (False, True):
                with self.subTest(debug=debug):
                    env = {**os.environ, "RTLLINK_DEBUG": "1" if debug else "0"}
                    proc = subprocess.run(
                        [sys.executable, str(launcher), "doctor"], cwd=work,
                        env=env, capture_output=True, text=True, timeout=120,
                    )
                    self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
                    self.assertEqual(proc.stdout, "")
                    lines = proc.stderr.splitlines()
                    self.assertEqual(lines[0], WHEEL_ERROR)
                    if debug:
                        self.assertIn("Traceback (most recent call last):", proc.stderr)
                    else:
                        self.assertEqual(lines, [WHEEL_ERROR])


class OutputContractTests(unittest.TestCase):
    def test_doctor_json_is_one_object_with_design_toml(self):
        proc = run("doctor", "--json")
        payload = json.loads(proc.stdout)   # fails if a human line leaked out
        self.assertIsInstance(payload, dict)
        self.assertEqual(proc.returncode, expected_exit(), proc.stderr)
        self.assertEqual(payload["design_toml"], DEFAULT_LABEL)
        self.assertIn("Pinned JSON images are consumed; yosys/iverilog are optional.",
                      payload["notes"])
        self.assertIn("pinned netlist image: present", payload["notes"])
        self.assertEqual(payload["warnings"], [])
        self.assertEqual(proc.stderr, "")
        self.assertNotIn("checking design.toml:", proc.stdout)

    def test_explicit_path_human_output_is_unchanged_except_the_header(self):
        info = {
            "ok": True,
            "tools": [
                {"name": name, "found": found, "version": version,
                 "required": required}
                for name, found, version, required in (
                    ("python3", True, "v-python", True),
                    ("lake", True, "v-lake", True),
                    ("lean (via lake env)", True, "v-lean", True),
                    ("yosys", False, "", False),
                    ("yosys-slang", False, "", False),
                    ("iverilog", False, "", False),
                    ("verilator", False, "", False),
                )
            ],
            "missing_core": [],
            "missing_optional": ["yosys", "yosys-slang", "iverilog", "verilator"],
            "notes": [
                "Pinned JSON images are consumed; yosys/iverilog are optional.",
                "pinned netlist image: present",
                "unavailable optional tools (SKIP): yosys, yosys-slang, "
                "iverilog, verilator",
            ],
        }
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(yosys_mod, "doctor", return_value=info), \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = cli_mod.cmd_doctor(SimpleNamespace(
                config=None, config_opt=str(EXAMPLE_CONFIG), json=False))
        self.assertEqual(code, 0)
        self.assertEqual(err.getvalue(), "")
        self.assertEqual(out.getvalue().splitlines(), [
            f"checking design.toml: {DEFAULT_LABEL}",
            "python3              ok       v-python",
            "lake                 ok       v-lake",
            "lean (via lake env)  ok       v-lean",
            "yosys                skip     ",
            "yosys-slang          skip     ",
            "iverilog             skip     ",
            "verilator            skip     ",
            "  - Pinned JSON images are consumed; yosys/iverilog are optional.",
            "  - pinned netlist image: present",
            "  - unavailable optional tools (SKIP): yosys, yosys-slang, "
            "iverilog, verilator",
        ])


if __name__ == "__main__":
    unittest.main()
