"""Issue #75 (P2): field RTL ingestion — file lists, $sdff/$dffe, blackbox.

stdlib unittest only.  Lean-dependent assertions skip when no `lake env lean`
is available; all configuration / parser / CLI channel checks run everywhere.
Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue75 -v
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod                # noqa: E402
from rtllink import config as config_mod          # noqa: E402
from rtllink import filelist as filelist_mod      # noqa: E402
from rtllink import yosys as yosys_mod            # noqa: E402
from rtllink.config import ConfigError, load_config  # noqa: E402
from rtllink.emit_lean import Refusal              # noqa: E402
from rtllink.emit_generic import GenericImage      # noqa: E402

FIX = ROOT / "tests/fixtures/issue75"
RTL = FIX / "rtl"
PULSE_JSON = FIX / "pulse_ctrl.json"
BLACKBOX_JSON = FIX / "pulse_blackbox.json"
MODULE = "pulse_ctrl"


def sha256(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def cli(*args: object, timeout: int = 300) -> subprocess.CompletedProcess:
    env = dict(os.environ, PYTHONPATH=str(ROOT / "cli"), LAKE_JOBS="1")
    elan = str(Path.home() / ".elan" / "bin")
    if elan not in env.get("PATH", ""):
        env["PATH"] = f"{elan}:{env.get('PATH', '')}"
    return subprocess.run(
        [sys.executable, str(ROOT / "rtllink"), *map(str, args)],
        cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout,
    )


def _lake_ready() -> bool:
    if shutil.which("lake") is None:
        return False
    cache = Path(os.environ.get(
        "RTLLINK_SHARED_LAKE", "/tmp/opencode/rtllink-v030/.lake"))
    if not (ROOT / ".lake").exists() and cache.is_dir():
        (ROOT / ".lake").symlink_to(cache, target_is_directory=True)
    env = dict(os.environ)
    elan = str(Path.home() / ".elan" / "bin")
    if elan not in env.get("PATH", ""):
        env["PATH"] = f"{elan}:{env.get('PATH', '')}"
    try:
        proc = subprocess.run(["lean", "--version"], cwd=ROOT, env=env,
                              capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.SubprocessError):
        return False
    return proc.returncode == 0


def sandbox(tmp: Path, *, image: Path = PULSE_JSON, inline_f: bool = False,
            blackbox: str = "", extra: str = "") -> Path:
    """A private design that consumes the filelist fixture as its RTL."""
    design = Path(tmp) / "pulse-ctrl"
    (design / "data").mkdir(parents=True)
    (design / "gen").mkdir()
    shutil.copytree(RTL, design / "rtl")
    shutil.copy(image, design / "data/pulse_ctrl.json")
    digest = sha256(design / "data/pulse_ctrl.json")
    sources = '["-f rtl/filelist.f"]' if inline_f else "[]"
    filelist = "" if inline_f else 'filelist = "rtl/filelist.f"\n'
    (design / "design.toml").write_text(f'''[design]
name = "pulse-ctrl"
emitter = "generic"
top = "pulse_ctrl"
sources = {sources}
{filelist}{blackbox}[clock]
ports = ["clk_i"]
[reset]
port = "rst_ni"
active_low = true
[lean]
spec = "Spec.lean"
model = "gen/PulseCtrl.lean"
[netlist]
image = "data/pulse_ctrl.json"
module = "pulse_ctrl"
sha256 = "{digest}"
yosys = "0.71+mock"
pipeline = "read_verilog -sv rtl/pulse_ctrl.sv; write_json data/pulse_ctrl.json"
[gen]
out = "gen/PulseCtrl.lean"
[crosscheck]
simulator = "python"
target = "generic"
vectors = 4
exhaustive_limit = 64
{extra}[audit]
enabled = false
[xcheck]
enabled = false
''', encoding="utf-8")
    return design


def mock_synth(design: Path, image: Path = PULSE_JSON):
    """A Yosys stand-in copying the pinned fixture into the image path."""
    def synthesize(cfg, out_path, *, pipeline_path=None, **_kw):
        shutil.copy(image, out_path)
        recorded = pipeline_path if pipeline_path is not None else str(out_path)
        return {
            "ok": True, "out": str(out_path), "frontend": cfg.frontend,
            "yosys_version": "0.71+mock",
            "pipeline": f"read_verilog -sv rtl/pulse_ctrl.sv; "
                        f"write_json {recorded}",
        }
    return mock.patch("rtllink.cli.yosys_mod.synthesize",
                      side_effect=synthesize)


def run_synth(design: Path) -> int:
    args = argparse.Namespace(config=str(design / "design.toml"), json=False)
    with mock_synth(design, image=(
            BLACKBOX_JSON if "sram_1rw" in (design / "design.toml").read_text()
            else PULSE_JSON)):
        return cli_mod.cmd_synth(args)


class FilelistParserTests(unittest.TestCase):
    def test_nested_incdirs_defines_and_sources(self):
        result = filelist_mod.expand([], FIX, filelists=["rtl/filelist.f"])
        self.assertEqual(result.sources, ("rtl/pulse_ctrl.sv", "rtl/pulse_aux.sv"))
        self.assertEqual(result.include_dirs, ("rtl", "rtl/include"))
        self.assertEqual(result.defines,
                         {"PULSE_WIDTH": "4", "PULSE_SYNC": "1"})
        self.assertEqual(result.files, ("rtl/filelist.f", "rtl/nested.f"))
        self.assertEqual(result.ignored, ())

    def test_inline_tokens_bare_define_and_unknown_switch(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-75-list-") as tmp:
            base = Path(tmp)
            (base / "rtl").mkdir()
            (base / "rtl/a.sv").write_text("// source\n", encoding="utf-8")
            (base / "list.f").write_text(
                "+define+FLAG\n+libext+.v\nrtl/a.sv\n", encoding="utf-8")
            result = filelist_mod.expand(
                ["-f list.f", "+incdir+rtl", "+define+OTHER=2"],
                base)
            self.assertEqual(result.sources, ("rtl/a.sv",))
            self.assertEqual(result.include_dirs, ("rtl",))
            self.assertEqual(result.defines,
                             {"FLAG": "1", "OTHER": "2"})
            self.assertIn("+libext+.v", result.ignored)

    def test_missing_file_recursion_and_bad_define_are_refused(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-75-bad-") as tmp:
            base = Path(tmp)
            (base / "loop.f").write_text("-f loop.f\n", encoding="utf-8")
            (base / "missing.f").write_text("nope.sv\n", encoding="utf-8")
            (base / "bad.f").write_text("+define+1BAD=2\n", encoding="utf-8")
            for name in ("loop.f", "missing.f", "bad.f"):
                with self.subTest(case=name):
                    with self.assertRaises(filelist_mod.FilelistError):
                        filelist_mod.expand([], base, filelists=[name])
            with self.assertRaises(filelist_mod.FilelistError):
                filelist_mod.expand([], base, filelists=["absent.f"])


class ConfigIntegrationTests(unittest.TestCase):
    def test_filelist_and_explicit_keys_merge_with_precedence(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-75-cfg-") as tmp:
            design = sandbox(Path(tmp))
            config = design / "design.toml"
            text = config.read_text(encoding="utf-8")
            text = text.replace("sources = []", 'sources = ["rtl/pulse_ctrl.sv"]')
            text = text.replace("filelist =", 'defines = { PULSE_WIDTH = "8" }\nfilelist =')
            config.write_text(text, encoding="utf-8")
            cfg = load_config(config)
            self.assertEqual(cfg.sources, ["rtl/pulse_ctrl.sv", "rtl/pulse_aux.sv"])
            self.assertEqual(cfg.include_dirs, ["rtl", "rtl/include"])
            self.assertEqual(cfg.defines,
                             {"PULSE_WIDTH": "8", "PULSE_SYNC": "1"})
            self.assertEqual(cfg.filelists, ("rtl/filelist.f", "rtl/nested.f"))
            self.assertEqual(cfg.warnings, ())

    def test_inline_minus_f_produces_the_same_config(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-75-inline-") as tmp:
            inline = load_config(sandbox(Path(tmp), inline_f=True) / "design.toml")
            same = load_config(sandbox(Path(tmp) / "other", inline_f=False)
                               / "design.toml")
            self.assertEqual(inline.sources, same.sources)
            self.assertEqual(inline.include_dirs, same.include_dirs)
            self.assertEqual(inline.defines, same.defines)
            self.assertEqual(inline.warnings, ())

    def test_invalid_blackbox_type_is_a_config_error(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-75-bbcfg-") as tmp:
            design = sandbox(Path(tmp), blackbox='blackbox = ["bad-type"]\n')
            with self.assertRaisesRegex(ConfigError, "design.blackbox"):
                load_config(design / "design.toml")


class FlowTests(unittest.TestCase):
    def test_filelist_flow_init_synth_mock_gen_check_json(self):
        if not _lake_ready():
            self.skipTest("lake env lean unavailable")
        with tempfile.TemporaryDirectory(prefix="rtllink-75-flow-") as tmp:
            design = Path(tmp) / "pulse-ctrl"
            made = cli("init", design)
            self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
            shutil.copytree(RTL, design / "rtl", dirs_exist_ok=True)
            config = design / "design.toml"
            text = config.read_text(encoding="utf-8")
            text = text.replace('emitter = "none"', 'emitter = "generic"')
            text = text.replace('sources = ["rtl/pulse_ctrl.sv"]',
                                'sources = []\nfilelist = "rtl/filelist.f"')
            text = text.replace('target = "none"', 'target = "generic"')
            text = text.replace("vectors = 2000", "vectors = 4\nexhaustive_limit = 64")
            config.write_text(text, encoding="utf-8")

            self.assertEqual(run_synth(design), 0)
            cfg = load_config(config)
            self.assertEqual(cfg.sources, ["rtl/pulse_ctrl.sv", "rtl/pulse_aux.sv"])
            self.assertEqual(cfg.include_dirs, ["rtl", "rtl/include"])
            self.assertEqual(cfg.defines,
                             {"PULSE_WIDTH": "4", "PULSE_SYNC": "1"})
            self.assertNotEqual(cfg.netlist_sha256, "unpinned")

            gen = cli("gen", config, "--json")
            self.assertEqual(gen.returncode, 0, gen.stdout + gen.stderr)
            payload = json.loads(gen.stdout)
            self.assertEqual(payload["emitter"], "generic")
            self.assertEqual(payload["sha256"], sha256(design / "data/pulse_ctrl.json"))
            self.assertEqual(payload["warnings"], [])

            check = cli("check", config, "--json", "--no-write", "--no-report",
                        timeout=900)
            self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
            report = json.loads(check.stdout)  # one object, no human lines
            self.assertEqual(report["exit_code"], 0)
            self.assertEqual(report["summary"]["SKIP"], 2)
            steps = {s["name"]: s for s in report["steps"]}
            for name in ("inventory", "gen", "crosscheck"):
                self.assertEqual(steps[name]["status"], "PASS", name)
            self.assertTrue(steps["crosscheck"]["detail"]["pass"])
            self.assertEqual(steps["crosscheck"]["detail"]["checks"], 4)

    def test_sdff_dffe_are_emitted_typechecked_and_crosschecked(self):
        if not _lake_ready():
            self.skipTest("lake env lean unavailable")
        with tempfile.TemporaryDirectory(prefix="rtllink-75-cells-") as tmp:
            design = sandbox(Path(tmp))
            config = design / "design.toml"
            gen = cli("gen", config)
            self.assertEqual(gen.returncode, 0, gen.stdout + gen.stderr)
            text = (design / "gen/PulseCtrl.lean").read_text(encoding="utf-8")
            for token in ("$sdff", "$dffe", "r_q", "r_e", "def step", "def init"):
                self.assertIn(token, text)
            env = dict(os.environ, LAKE_JOBS="1")
            elan = str(Path.home() / ".elan" / "bin")
            if elan not in env.get("PATH", ""):
                env["PATH"] = f"{elan}:{env.get('PATH', '')}"
            proc = subprocess.run(
                ["lake", "env", "lean", str(design / "gen/PulseCtrl.lean")],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=300)
            self.assertEqual(proc.returncode, 0, proc.stderr[-1000:])
            cc = cli("crosscheck", config, "--json")
            self.assertEqual(cc.returncode, 0, cc.stdout + cc.stderr)
            result = json.loads(cc.stdout)
            self.assertTrue(result["pass"], result.get("failures"))
            self.assertEqual(result["checks"], 4)

    def test_reset_sync_ff_priority_is_shared_by_emitter_and_checker(self):
        # A $sdffe-like cell: sync reset must win over an inactive enable.
        payload = json.loads(PULSE_JSON.read_text(encoding="utf-8"))
        mod = payload["modules"][MODULE]
        cell = mod["cells"]["$procdff$sync"]
        cell["type"] = "$sdffe"
        cell["parameters"]["ENABLE_POLARITY"] = format(1, "032b")
        cell["connections"]["EN"] = [4]
        with tempfile.TemporaryDirectory(prefix="rtllink-75-prio-") as tmp:
            image = Path(tmp) / "prio.json"
            image.write_text(json.dumps(payload), encoding="utf-8")
            im = GenericImage(image, module=MODULE)
            step = im.text()
            reset_line = next(line for line in step.splitlines()
                              if "r_q := " in line)
            # Reset wraps the enable branch: S wins when EN is inactive.
            self.assertLess(reset_line.index("i.sync_i"),
                            reset_line.index("i.en_i"))
            # Independent evaluator agrees for S=1, EN=0.
            from rtllink import generic_xcheck
            net = generic_xcheck._Netlist(payload, MODULE)
            got = net.evaluate(
                {"r_e": 0, "r_q": 0},
                {"clk_i": 0, "rst_ni": 1, "en_i": 0, "sync_i": 1, "d_i": 3})
            self.assertEqual(got["state"]["r_q"], 10)
            self.assertEqual(got["state"]["r_e"], 0)  # held, EN inactive


class BlackboxConfigTests(unittest.TestCase):
    def test_declared_type_is_abstract_and_undeclared_is_refused(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-75-blackbox-") as tmp:
            design = sandbox(Path(tmp), image=BLACKBOX_JSON,
                             blackbox='blackbox = ["sram_1rw"]\n')
            config = design / "design.toml"
            self.assertEqual(load_config(config).blackbox, ("sram_1rw",))
            gen = cli("gen", config)
            self.assertEqual(gen.returncode, 0, gen.stdout + gen.stderr)
            text = (design / "gen/PulseCtrl.lean").read_text(encoding="utf-8")
            self.assertIn("abstract_u_sram_y : BitVec 4", text)
            self.assertIn("-- declared blackbox cell types: sram_1rw", text)
            check = cli("gen", config, "--check")
            self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

            text = config.read_text(encoding="utf-8")
            config.write_text(
                text.replace('blackbox = ["sram_1rw"]', 'blackbox = ["other_sram"]'),
                encoding="utf-8")
            bad = cli("gen", config, "--json")
            self.assertEqual(bad.returncode, 2, bad.stdout + bad.stderr)
            self.assertEqual(bad.stdout, "")
            self.assertIn("not declared in design.blackbox", bad.stderr)
            inv = cli("inventory", config, "--json")
            self.assertEqual(inv.returncode, 2, inv.stdout + inv.stderr)

    def test_legacy_default_still_abstracts_every_non_dollar_cell(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-75-legacy-") as tmp:
            design = sandbox(Path(tmp), image=BLACKBOX_JSON)
            gen = cli("gen", design / "design.toml")
            self.assertEqual(gen.returncode, 0, gen.stdout + gen.stderr)
            text = (design / "gen/PulseCtrl.lean").read_text(encoding="utf-8")
            self.assertIn("abstract_u_sram_y", text)
            self.assertNotIn("declared blackbox cell types", text)
            with self.assertRaises(Refusal):
                GenericImage(design / "data/pulse_ctrl.json", module=MODULE,
                             blackbox=["other_sram"])


class YosysDefineTests(unittest.TestCase):
    def test_defines_and_cwd_reach_the_yosys_script(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-75-yosys-") as tmp:
            design = sandbox(Path(tmp))
            cfg = load_config(design / "design.toml")
            calls: list[dict] = []

            def fake_run(command, **kwargs):
                calls.append({"command": command, "cwd": kwargs.get("cwd")})
                import re
                written = re.search(r"write_json (\S+)", command[-1]).group(1)
                Path(written).write_text('{"modules": {}}', encoding="utf-8")
                return subprocess.CompletedProcess(command, 0, "", "")

            with mock.patch.object(yosys_mod.shutil, "which",
                                   return_value="/usr/bin/yosys"), \
                 mock.patch.object(yosys_mod, "_probe",
                                   return_value=(True, "0.71+mock")), \
                 mock.patch.object(yosys_mod.subprocess, "run",
                                   side_effect=fake_run):
                yosys_mod.synthesize(cfg, design / "data/out.json")
            self.assertEqual(len(calls), 1)
            script = calls[0]["command"][-1]
            self.assertIn("-D PULSE_WIDTH=4", script)
            self.assertIn("-D PULSE_SYNC=1", script)
            self.assertEqual(calls[0]["cwd"], str(design))


if __name__ == "__main__":
    unittest.main()
