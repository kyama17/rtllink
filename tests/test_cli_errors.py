"""issue #8 (P1) tests: every CLI failure is one line, never a traceback.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_cli_errors -v
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink.cli import error_kind, format_error, one_line  # noqa: E402
from rtllink.config import ConfigError, load_config  # noqa: E402
from rtllink.emit_lean import Refusal  # noqa: E402
from rtllink.ir import inventory  # noqa: E402
from rtllink.report import (  # noqa: E402
    ERROR, FAIL, PASS, SKIP, StepResult, build_report,
)
from tests.test_issue7 import (  # noqa: E402
    BUNDLED, bundled_shas, cli, sandbox, sha256,
)

IMAGE = ROOT / "examples/prim_fifo_sync/data/prim_fifo_d2_w8.json"
CONFIG = ROOT / "examples/prim_fifo_sync/design.toml"


def cli_env(*args, debug: bool = False) -> subprocess.CompletedProcess:
    """Same invocation as test_issue7.cli(), with an explicit RTLLINK_DEBUG."""
    env = dict(os.environ)
    env["PYTHONPATH"] = str(ROOT / "cli")
    env["RTLLINK_DEBUG"] = "1" if debug else "0"
    return subprocess.run(
        [sys.executable, str(ROOT / "rtllink"), *map(str, args)],
        cwd=ROOT, env=env, capture_output=True, text=True, timeout=600,
    )


def error_lines(proc: subprocess.CompletedProcess) -> list[str]:
    return [line for line in proc.stderr.splitlines() if line.strip()]


class ErrorHelpersTests(unittest.TestCase):
    def test_single_line_format_and_kind(self):
        self.assertEqual(one_line(ConfigError("a\n\rb")), "a b")
        self.assertEqual(format_error(ConfigError("bad config")), "error: bad config")
        self.assertEqual(format_error(Refusal("pin mismatch")), "error: pin mismatch")
        self.assertEqual(format_error(RuntimeError("boom")), "error: RuntimeError: boom")
        self.assertEqual(error_kind(ConfigError("x")), "config")
        self.assertEqual(error_kind(Refusal("x")), "config")
        self.assertEqual(error_kind(OSError("x")), "runtime")

    def test_report_config_error_precedes_fail(self):
        steps = [
            StepResult("a", PASS), StepResult("b", ERROR, message="error: bad input",
                                              error_kind="config"),
            StepResult("c", FAIL),
        ]
        report = build_report(load_config(CONFIG), steps)
        self.assertEqual(report["exit_code"], 2)
        self.assertEqual(report["schema_version"], 2)
        self.assertEqual(
            {"name", "status", "message", "elapsed_s", "detail"} - set(report["steps"][0]),
            set(),
        )
        self.assertNotIn("exception", report["steps"][0])


def assert_one_line(test: unittest.TestCase, proc: subprocess.CompletedProcess,
                    code: int = 2) -> str:
    """The shared contract: one canonical error line, no traceback, fixed exit."""
    test.assertEqual(proc.returncode, code, proc.stdout + proc.stderr)
    test.assertNotIn("Traceback", proc.stderr)
    lines = error_lines(proc)
    test.assertEqual(len(lines), 1, proc.stderr)
    test.assertTrue(lines[0].startswith("error: "), lines[0])
    return lines[0]


def broken_image(tmp: Path, *, mode: str, emitter: str = "fifo_d2",
                 module: str = "prim_fifo_sync") -> Path:
    """A sandbox whose pinned image is unreadable as a netlist contract."""
    if mode == "garbage":
        raw = b"\xff\xfe { this is not JSON\n"
    else:
        data = json.loads(IMAGE.read_text())
        next(iter(data["modules"].values()))["cells"] = []
        raw = json.dumps(data).encode("utf-8")
    # A wrong sha is also refused; recompute it so the JSON shape guard is hit.
    digest = hashlib.sha256(raw).hexdigest()
    design = sandbox(tmp, emitter=emitter, module=module, sha=digest)
    (design / "data" / IMAGE.name).write_bytes(raw)
    return design


class ConfigErrorTests(unittest.TestCase):
    def test_unknown_module_exits_two(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue8-") as tmp:
            design = sandbox(Path(tmp), emitter="fifo_d2", module="acme_fifo")
            for command in ("inventory", "gen", "check"):
                with self.subTest(command=command):
                    args = [command, design / "design.toml"]
                    if command == "check":
                        args += ["--no-write", "--skip-crosscheck"]
                    assert_one_line(self, cli(*args), 2)
            self.assertFalse((design / "report.json").exists())
        with self.assertRaises(Refusal) as caught:
            inventory(ROOT / "examples/skid_buffer_x/data/skid_dw1.json",
                      module="acme_fifo", emitter="fifo_d2")
        self.assertEqual(
            str(caught.exception),
            "unsupported module 'acme_fifo' (supported: prim_fifo_sync, "
            "prim_arbiter_ppc, prim_fifo_async, prim_arbiter_wide, "
            "skid_buffer, skid_buffer_x)",
        )

    def test_broken_json_exits_two(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue8-") as tmp:
            base = Path(tmp)
            # (a) invalid bytes with the original pin: Refusal -> ConfigError.
            wrong_pin = sandbox(base / "pin", sha=None)
            (wrong_pin / "data" / IMAGE.name).write_bytes(b"\xff\xfe not json\n")
            for command in ("inventory", "gen"):
                with self.subTest(command=command):
                    assert_one_line(self, cli(command, wrong_pin / "design.toml"), 2)

            # (b) JSON that decodes but has cells = []: input shape guard.
            for mode, emitter, module in (("shape", "fifo_d2", "prim_fifo_sync"),
                                          ("shape", "none", "acme_fifo"),
                                          ("garbage", "fifo_d2", "prim_fifo_sync")):
                with self.subTest(mode=mode, emitter=emitter):
                    design = broken_image(
                        base / f"{mode}-{emitter}", mode=mode,
                        emitter=emitter, module=module)
                    commands = ("inventory",) if emitter == "none" else (
                        "inventory", "gen")
                    for command in commands:
                        line = assert_one_line(self, cli(command, design / "design.toml"), 2)
                        if mode == "shape" and emitter == "none":
                            self.assertIn("invalid netlist JSON", line)
                    cfg = load_config(design / "design.toml")
                    with self.assertRaises((ConfigError, Refusal)):
                        inventory(cfg.netlist_image, module=module, emitter=emitter,
                                  sha256=cfg.netlist_sha256)

    def test_missing_image_exits_two(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue8-") as tmp:
            design = sandbox(Path(tmp), copy_image=False)
            for command in ("inventory", "gen", "check"):
                with self.subTest(command=command):
                    args = [command, design / "design.toml"]
                    if command == "check":
                        args += ["--no-write", "--skip-crosscheck"]
                    line = assert_one_line(self, cli(*args), 2)
                    self.assertIn("netlist image not found", line)
            self.assertFalse((design / "report.json").exists())

    def test_refusal_exits_two_and_keeps_bundled_model(self):
        before = bundled_shas()
        with tempfile.TemporaryDirectory(prefix="rtllink-issue8-") as tmp:
            design = sandbox(Path(tmp))
            out = design / "gen" / "PrimFifoD2.lean"
            out.parent.mkdir(exist_ok=True)
            out.write_text("-- deliberately broken\n", encoding="utf-8")
            line = assert_one_line(self, cli("gen", design / "design.toml", "--check"), 2)
            self.assertIn("--check: generated Lean differs", line)
        self.assertEqual(bundled_shas(), before)

    def test_single_and_check_share_exact_message(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue8-") as tmp:
            design = broken_image(Path(tmp) / "design", mode="shape",
                                  emitter="none", module="acme_fifo")
            cfg = design / "design.toml"
            single = cli("inventory", cfg)
            single_line = assert_one_line(self, single, 2)

            check = cli("check", cfg, "--no-write", "--skip-crosscheck")
            check_line = assert_one_line(self, check, 2)
            self.assertEqual(check_line, single_line)

            report = json.loads((design / "report.json").read_text())
            self.assertEqual(report["exit_code"], 2)
            step = report["steps"][0]
            self.assertEqual(step["name"], "inventory")
            self.assertEqual(step["status"], ERROR)
            self.assertEqual(step["message"], single_line)
            self.assertEqual(step["error_kind"], "config")
            self.assertIn(single_line, check.stdout)
            self.assertEqual(report["steps"][1]["status"], SKIP)

    def test_debug_keeps_first_line(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue8-") as tmp:
            design = broken_image(Path(tmp) / "design", mode="shape",
                                  emitter="none", module="acme_fifo")
            cfg = design / "design.toml"
            plain = cli("inventory", cfg)
            debug = cli_env("inventory", cfg, debug=True)
            self.assertEqual(error_lines(debug)[0], error_lines(plain)[0])
            self.assertNotIn("Traceback", plain.stderr)
            self.assertIn("Traceback (most recent call last):", debug.stderr)
            self.assertEqual(debug.returncode, 2)

            cfg_check = ["check", cfg, "--no-write", "--skip-crosscheck"]
            plain_check = cli(*cfg_check)
            debug_check = cli_env(*cfg_check, debug=True)
            self.assertEqual(error_lines(debug_check)[0], error_lines(plain_check)[0])
            self.assertIn("Traceback (most recent call last):", debug_check.stderr)

    def test_runtime_error_is_exit_one(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue8-") as tmp:
            # A clean design: only the output destination is unusable.
            design = sandbox(Path(tmp) / "runtime", gen_out="gen/blocked/PrimFifoD2.lean")
            (design / "gen").mkdir(exist_ok=True)
            (design / "gen" / "blocked").write_text("not a directory", encoding="utf-8")
            line = assert_one_line(self, cli("gen", design / "design.toml", "--json"), 1)
            self.assertTrue(line.startswith("error: "), line)
            self.assertIn("File exists", line)

            check = cli("check", design / "design.toml", "--skip-crosscheck")
            self.assertEqual(check.returncode, 1, check.stdout + check.stderr)
            self.assertNotIn("Traceback", check.stderr)
            report = json.loads((design / "report.json").read_text())
            self.assertEqual(report["exit_code"], 1)
            gen_step = next(s for s in report["steps"] if s["name"] == "gen")
            self.assertEqual(gen_step["status"], ERROR)
            self.assertEqual(gen_step["error_kind"], "runtime")
            self.assertEqual(gen_step["message"], line)


if __name__ == "__main__":
    unittest.main()
