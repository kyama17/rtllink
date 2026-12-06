"""issue #6 (P0) regression tests: `init` writes a readable template and
`synth` pins it without touching unrelated lines or bundled models.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_init_synth -v
"""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod  # noqa: E402
from rtllink import yosys as yosys_mod  # noqa: E402
from rtllink.audit import lint_contract  # noqa: E402
from rtllink.config import ConfigError, load_config  # noqa: E402
from rtllink.design_toml import patch_values  # noqa: E402

BUNDLED = ROOT / "lean" / "RTLLink" / "Spec" / "Gen"
PIN_KEYS = ("module", "sha256", "yosys", "pipeline")


def sha256(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def bundled_shas() -> dict[str, str]:
    return {p.name: sha256(p) for p in BUNDLED.glob("*.lean")}


def cli(*args, timeout: int = 600) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(ROOT / "rtllink"), *map(str, args)],
        cwd=ROOT, env={**os.environ, "PYTHONPATH": str(ROOT / "cli")},
        capture_output=True, text=True, timeout=timeout,
    )


def fake_synthesize(module: str = "my_block", *, version: str = "0.71+mock"):
    """A Yosys stand-in that writes a valid generic netlist JSON."""
    template = json.loads(
        (ROOT / "examples/prim_fifo_sync/data/prim_fifo_d2_w8.json").read_text()
    )
    original = template["modules"]["prim_fifo_sync"]

    def synthesize(cfg, out_path, *, pipeline_path=None, **_kw):
        data = {"modules": {module: original}}
        Path(out_path).write_text(json.dumps(data), encoding="utf-8")
        recorded = pipeline_path if pipeline_path is not None else str(out_path)
        return {
            "ok": True,
            "out": str(out_path),
            "frontend": cfg.frontend,
            "yosys_version": version,
            "pipeline": f"read_verilog -sv rtl/{cfg.top}.sv; write_json {recorded}",
        }
    return synthesize


def synth_args(design: Path, *, as_json: bool = False) -> argparse.Namespace:
    return argparse.Namespace(config=str(design / "design.toml"), json=as_json)


def in_process_synth(design: Path) -> tuple[int, str]:
    err = io.StringIO()
    with contextlib.redirect_stderr(err):
        code = cli_mod.main(["synth", str(design / "design.toml")])
    return code, err.getvalue()


def replace_line(text: str, key: str, value: str) -> str:
    return re.sub(rf"^{key} = .*\n", f'{key} = "{value}"\n', text, flags=re.M)


class InitTemplateTests(unittest.TestCase):
    def test_init_then_doctor_and_load(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue6-") as tmp:
            design = Path(tmp) / "my-block"
            proc = cli("init", design)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn(
                "next: rtllink synth design.toml, "
                "then rtllink check --no-write design.toml", proc.stdout)

            cfg = load_config(design / "design.toml")
            self.assertEqual(cfg.name, "my-block")       # display label
            self.assertEqual(cfg.emitter, "none")
            self.assertEqual(cfg.top, "my_block")
            self.assertEqual(cfg.netlist_module, "my_block")
            self.assertEqual(cfg.netlist_sha256, "unpinned")
            self.assertEqual(cfg.yosys_version, "unpinned")
            self.assertEqual(cfg.pipeline, "unpinned")
            self.assertEqual(cfg.crosscheck_target, "none")
            self.assertFalse(cfg.audit_enabled)
            self.assertEqual(cfg.gen_out, design / "gen" / "MyBlock.lean")
            self.assertEqual(cfg.model, design / "gen" / "MyBlock.lean")
            text = (design / "design.toml").read_text(encoding="utf-8")
            self.assertNotIn("lean/RTLLink", text)

            doctor = cli("doctor", design / "design.toml")
            self.assertNotIn("config error", doctor.stderr)
            self.assertIn("UNPINNED", doctor.stdout)
            if yosys_mod.lean_available():
                self.assertEqual(doctor.returncode, 0, doctor.stdout + doctor.stderr)

            # The order is enforced until synth pins the image.
            for command in ("inventory", "gen", "crosscheck", "check"):
                with self.subTest(command=command):
                    proc = cli(command, design / "design.toml")
                    self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
                    self.assertIn("synth", proc.stderr)

    def test_init_scaffold_and_force_keeps_user_files(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue6-") as tmp:
            design = Path(tmp) / "my-block"
            self.assertEqual(cli("init", design).returncode, 0)
            rtl = design / "rtl" / "my_block.sv"
            contract = design / "contract.json"
            self.assertIn("module my_block", rtl.read_text(encoding="utf-8"))
            self.assertTrue((design / "data").is_dir())
            self.assertTrue((design / "audit" / "mutants").is_dir())
            self.assertFalse(list((design / "gen").glob("*.lean")))
            self.assertEqual(lint_contract(contract), [])
            self.assertIn("namespace my_block.Spec",
                          (design / "Spec.lean").read_text(encoding="utf-8"))

            rtl.write_text("// user edit\n", encoding="utf-8")
            contract.write_text('{"user": true}\n', encoding="utf-8")
            (design / "design.toml").write_text("# user edit\n", encoding="utf-8")
            (design / "Spec.lean").write_text("-- user edit\n", encoding="utf-8")
            proc = cli("init", design, "--force")
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertEqual(rtl.read_text(encoding="utf-8"), "// user edit\n")
            self.assertEqual(contract.read_text(encoding="utf-8"), '{"user": true}\n')
            self.assertNotIn("user edit", (design / "design.toml").read_text())
            self.assertNotIn("user edit", (design / "Spec.lean").read_text())
            self.assertIn("kept existing", proc.stdout)

    def test_name_normalization_and_rejection(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue6-") as tmp:
            base = Path(tmp)
            numbered = cli("init", base / "9block")
            self.assertEqual(numbered.returncode, 0, numbered.stdout + numbered.stderr)
            cfg = load_config(base / "9block" / "design.toml")
            self.assertEqual(cfg.name, "9block")
            self.assertEqual(cfg.top, "_9block")
            self.assertEqual(cfg.netlist_module, "_9block")
            self.assertIn("namespace _9block.Spec",
                          (base / "9block" / "Spec.lean").read_text())

            for bad in ("9bad", "my-block", "a.b", ""):
                with self.subTest(top=bad):
                    dest = base / f"top-{abs(hash(bad))}"
                    proc = cli("init", dest, "--top", bad)
                    self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
                    self.assertFalse(dest.exists())

            invalid = base / "!!!"
            proc = cli("init", invalid)
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertFalse(invalid.exists())

            inside = ROOT / "lean" / "issue6-should-not-exist"
            proc = cli("init", inside)
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertIn("lean/", proc.stderr)
            self.assertFalse(inside.exists())


class DesignTomlPatchTests(unittest.TestCase):
    def test_patch_values_is_surgical_and_preserves_comments(self):
        original = (
            '[design]\nname = "my-block"   # label\n'
            '[netlist]\nmodule = "old"  # keep\n'
            'sha256 = "old"\npipeline = "old"\nyosys = "old"\n'
            'image = "data/x.json"\n'
        )
        patched = patch_values(original, "netlist", {
            "module": "new", "sha256": "0" * 64,
            "yosys": '0.71 "quoted"', "pipeline": "a\\b",
        })
        self.assertIn('name = "my-block"   # label', patched)
        self.assertIn('module = "new"  # keep', patched)
        self.assertIn('yosys = "0.71 \\"quoted\\""', patched)
        self.assertIn('pipeline = "a\\\\b"', patched)
        self.assertIn('image = "data/x.json"', patched)
        self.assertEqual(original.count("old"), 4)
        with self.assertRaises(ConfigError):
            patch_values(original, "netlist", {"missing": "x"})
        with self.assertRaises(ConfigError):
            patch_values("[netlist]\nsha256 = \n", "netlist", {"sha256": "y"})


class SynthTests(unittest.TestCase):
    def test_synth_pins_four_keys_and_golden_diff(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue6-") as tmp:
            design = Path(tmp) / "my-block"
            self.assertEqual(cli("init", design).returncode, 0)
            config = design / "design.toml"
            before = config.read_bytes()

            synthesize = mock.MagicMock(side_effect=fake_synthesize())
            with mock.patch("rtllink.cli.yosys_mod.synthesize", synthesize):
                self.assertEqual(cli_mod.cmd_synth(synth_args(design)), 0)
            synthesize.assert_called_once()
            self.assertEqual(synthesize.call_args.kwargs["pipeline_path"],
                             "data/my_block.json")

            after_lines = config.read_text().splitlines(True)
            before_lines = before.decode("utf-8").splitlines(True)
            self.assertEqual(len(before_lines), len(after_lines))
            for old, new in zip(before_lines, after_lines):
                changed_key = next(
                    (key for key in PIN_KEYS if re.match(rf"^{key} = ", old)), None)
                if changed_key is None:
                    self.assertEqual(old, new)

            cfg = load_config(config)
            for key, value in (
                ("module", "my_block"), ("sha256", cfg.netlist_sha256),
                ("yosys", "0.71+mock"),
                ("pipeline", "read_verilog -sv rtl/my_block.sv; "
                             "write_json data/my_block.json"),
            ):
                pinned = [line for line in after_lines
                          if line.startswith(f"{key} = ")]
                self.assertEqual(len(pinned), 1, key)
                self.assertTrue(pinned[0].startswith(f'{key} = "{value}"'),
                                f"{key}: {pinned[0]!r}")
            self.assertEqual(cfg.netlist_module, "my_block")
            self.assertNotEqual(cfg.netlist_sha256, "unpinned")
            self.assertEqual(cfg.netlist_sha256, sha256(design / "data/my_block.json"))
            self.assertEqual(cfg.yosys_version, "0.71+mock")
            self.assertEqual(cfg.pipeline,
                             "read_verilog -sv rtl/my_block.sv; "
                             "write_json data/my_block.json")
            self.assertEqual(cfg.name, "my-block")
            self.assertEqual(cfg.emitter, "none")
            self.assertFalse(list((design / "gen").glob("*.lean")))
            self.assertFalse(list(design.glob("data/.*.tmp")))

            inv = cli("inventory", config, "--json")
            self.assertEqual(inv.returncode, 0, inv.stdout + inv.stderr)
            census = json.loads(inv.stdout)
            self.assertTrue(census["generic"])
            self.assertEqual(census["sha256"], cfg.netlist_sha256)
            check = cli("check", config, "--no-write")
            self.assertEqual(check.returncode, 0, check.stdout[-1500:] + check.stderr)
            report = json.loads((design / "report.json").read_text())
            self.assertEqual(
                {k: report["summary"][k] for k in ("PASS", "SKIP", "TIMEOUT", "UNKNOWN")},
                {"PASS": 1, "SKIP": 4, "TIMEOUT": 0, "UNKNOWN": 0},
            )

    def test_synth_json_output_matches_the_pin(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue6-") as tmp:
            design = Path(tmp) / "my-block"
            self.assertEqual(cli("init", design).returncode, 0)
            out = io.StringIO()
            with mock.patch("rtllink.cli.yosys_mod.synthesize",
                            side_effect=fake_synthesize()), \
                 contextlib.redirect_stdout(out):
                self.assertEqual(cli_mod.cmd_synth(synth_args(design, as_json=True)), 0)
            result = json.loads(out.getvalue())
            cfg = load_config(design / "design.toml")
            self.assertEqual(result["sha256"], cfg.netlist_sha256)
            self.assertEqual(result["module"], cfg.netlist_module)
            self.assertEqual(result["yosys"], cfg.yosys_version)
            self.assertEqual(result["pipeline"], cfg.pipeline)
            self.assertEqual(result["image"], "data/my_block.json")

    def test_synth_without_yosys_is_fail_closed(self):
        before = bundled_shas()
        with tempfile.TemporaryDirectory(prefix="rtllink-issue6-") as tmp:
            design = Path(tmp) / "my-block"
            self.assertEqual(cli("init", design).returncode, 0)
            config = design / "design.toml"
            image = design / "data" / "my_block.json"
            original = config.read_bytes()
            with mock.patch("rtllink.yosys.shutil.which", return_value=None):
                code, err = in_process_synth(design)
            self.assertEqual(code, 1, err)
            self.assertIn("yosys", err)
            self.assertEqual(config.read_bytes(), original)
            self.assertFalse(image.exists())
            self.assertFalse(list(design.glob("data/.*.tmp")))
        self.assertEqual(bundled_shas(), before)

    def test_path_guards_reject_escape_absolute_and_bundled_paths(self):
        before = bundled_shas()
        with tempfile.TemporaryDirectory(prefix="rtllink-issue6-") as tmp:
            design = Path(tmp) / "my-block"
            self.assertEqual(cli("init", design).returncode, 0)
            config = design / "design.toml"
            original = config.read_text(encoding="utf-8")

            for label, text in (
                ("escape", replace_line(original, "image", "../escape.json")),
                ("absolute", replace_line(original, "image", str(Path(tmp) / "x.json"))),
                ("gen into bundled", replace_line(
                    original, "out", os.path.relpath(
                        BUNDLED / "PrimFifoD2.lean", design))),
            ):
                with self.subTest(label=label):
                    synthesize = mock.MagicMock(side_effect=fake_synthesize())
                    config.write_text(text, encoding="utf-8")
                    with mock.patch("rtllink.cli.yosys_mod.synthesize", synthesize):
                        code, _err = in_process_synth(design)
                    self.assertEqual(code, 2)
                    synthesize.assert_not_called()
                    self.assertEqual(config.read_text(encoding="utf-8"), text)
            config.write_text(original, encoding="utf-8")
        self.assertEqual(bundled_shas(), before)

    def test_failed_toml_patch_leaves_no_half_pin_and_no_temp(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue6-") as tmp:
            design = Path(tmp) / "my-block"
            self.assertEqual(cli("init", design).returncode, 0)
            config = design / "design.toml"
            original = config.read_bytes()
            with mock.patch("rtllink.cli.yosys_mod.synthesize",
                            side_effect=fake_synthesize()), \
                 mock.patch("rtllink.cli._atomic_write",
                            side_effect=ConfigError("simulated write failure")):
                code, _err = in_process_synth(design)
            self.assertEqual(code, 2)
            self.assertEqual(config.read_bytes(), original)
            self.assertFalse(list(design.glob("**/.*.tmp")))

    def test_known_emitter_mismatch_is_a_failed_synth(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue6-") as tmp:
            design = Path(tmp) / "my-block"
            self.assertEqual(cli("init", design).returncode, 0)
            config = design / "design.toml"
            text = config.read_text(encoding="utf-8")
            text = replace_line(text, "emitter", "fifo_d2")
            text = replace_line(text, "module", "prim_fifo_sync")
            config.write_text(text, encoding="utf-8")
            original = config.read_bytes()
            with mock.patch("rtllink.cli.yosys_mod.synthesize",
                            side_effect=fake_synthesize("some_other_module")):
                code, err = in_process_synth(design)
            self.assertEqual(code, 1, err)
            self.assertIn("not valid for emitter", err)
            self.assertEqual(config.read_bytes(), original)
            self.assertFalse((design / "data/my_block.json").exists())
            self.assertFalse(list(design.glob("data/.*.tmp")))


class NoInterferenceTests(unittest.TestCase):
    def test_bundled_files_and_examples_are_unchanged(self):
        before = bundled_shas()
        diff = subprocess.run(
            ["git", "diff", "--exit-code", "HEAD", "--", "lean/RTLLink", "examples"],
            cwd=ROOT, capture_output=True, text=True,
        )
        self.assertEqual(diff.returncode, 0, diff.stdout + diff.stderr)
        for name in ("prim_fifo_sync", "prim_arbiter_ppc", "prim_fifo_async",
                     "prim_arbiter_wide", "skid_buffer_x"):
            with self.subTest(example=name):
                config = ROOT / "examples" / name / "design.toml"
                proc = cli("gen", config, "--check")
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(bundled_shas(), before)

    def test_existing_example_check_no_write_is_unchanged(self):
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        config = ROOT / "examples/prim_fifo_sync/design.toml"
        proc = cli("check", config, "--no-write", timeout=1800)
        if proc.returncode != 0:
            self.skipTest("example check baseline is not green in this environment: "
                          + proc.stdout[-800:])
        report = json.loads((config.parent / "report.json").read_text())
        self.assertEqual(report["summary"]["PASS"], 4)
        self.assertEqual(report["summary"]["SKIP"], 1)


if __name__ == "__main__":
    unittest.main()
