"""Issue #115 (P2): ``setundef -zero`` entry point for ``rtllink synth``.

stdlib unittest only; Yosys is never invoked (the synth step is mocked or the
pure script builder is inspected).  Covers the recorded pipeline, the unchanged
default, and that an x-bearing RTL image only reaches ``gen`` after the
normalisation that ``setundef -zero`` performs.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue115 -v
"""

from __future__ import annotations

import json
import re
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod  # noqa: E402
from rtllink import yosys as yosys_mod  # noqa: E402
from rtllink.config import ConfigError, load_config  # noqa: E402
from rtllink.emit_lean import Refusal  # noqa: E402
from rtllink.ir import inventory  # noqa: E402
from tests.test_generic_emitter import (  # noqa: E402
    FIXTURE, MODULE, cli, sandbox, sha256,
)

EXAMPLES = ("prim_fifo_sync", "prim_arbiter_ppc", "prim_fifo_async",
            "prim_arbiter_wide", "skid_buffer_x")


def with_setundef(design: Path, value: str = "zero", *, frontend: str | None = None) -> None:
    path = design / "design.toml"
    text = path.read_text(encoding="utf-8")
    if re.search(r"^setundef = ", text, re.M):
        text = re.sub(r'^setundef = .*$', f'setundef = "{value}"', text,
                      count=1, flags=re.M)
    else:
        text = text.replace('emitter = "generic"',
                            f'emitter = "generic"\nsetundef = "{value}"', 1)
    if frontend is not None:
        if re.search(r"^frontend = ", text, re.M):
            text = re.sub(r'^frontend = .*$', f'frontend = "{frontend}"', text,
                          count=1, flags=re.M)
        else:
            text = re.sub(r'^setundef = .*$',
                          f'setundef = "{value}"\nfrontend = "{frontend}"', text,
                          count=1, flags=re.M)
    path.write_text(text, encoding="utf-8")


def x_image(tmp: Path, *, normalized: bool = False) -> Path:
    """``my_ctrl`` with an undefined connection; ``normalized`` stands in for
    the JSON that ``setundef -zero; opt_clean`` writes (x -> 0)."""
    payload = json.loads(FIXTURE.read_text(encoding="utf-8"))
    cell = payload["modules"][MODULE]["cells"]["$add$my_ctrl.sv:13$6"]
    cell["connections"]["B"][0] = "0" if normalized else "x"
    path = tmp / ("normalized.json" if normalized else "with_x.json")
    path.write_text(json.dumps(payload), encoding="utf-8")
    return path


class SetundefTests(unittest.TestCase):
    def test_default_script_is_byte_identical(self):
        for name in EXAMPLES:
            with self.subTest(example=name):
                cfg = load_config(ROOT / "examples" / name / "design.toml")
                self.assertEqual(cfg.setundef, "none")
                self.assertEqual(cfg.warnings, ())
                script = yosys_mod.yosys_script(cfg, "data/out.json")
                self.assertNotIn("setundef", script)
                self.assertTrue(script.endswith(
                    "; proc; opt_clean; flatten; write_json data/out.json"))

    def test_existing_five_examples_keep_their_gen_digests(self):
        for name in EXAMPLES:
            with self.subTest(example=name):
                config = ROOT / "examples" / name / "design.toml"
                proc = cli("gen", config, "--check")
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_zero_inserts_normalisation_for_both_frontends(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-115-script-") as tmp:
            design = sandbox(Path(tmp))
            with_setundef(design)
            cfg = load_config(design / "design.toml")
            self.assertEqual(cfg.setundef, "zero")
            self.assertEqual(cfg.warnings, ())
            plain = yosys_mod.yosys_script(cfg, "data/out.json", setundef="none")
            zero = yosys_mod.yosys_script(cfg, "data/out.json")
            self.assertIn("flatten; setundef -zero; opt_clean; write_json", zero)
            self.assertEqual(zero.replace("setundef -zero; opt_clean; ", ""), plain)

            with_setundef(design, frontend="slang")
            slang = load_config(design / "design.toml")
            slang_script = yosys_mod.yosys_script(slang, "data/out.json")
            self.assertIn("read_slang --std 1800-2017", slang_script)
            self.assertIn("flatten; setundef -zero; opt_clean; write_json",
                          slang_script)

    def test_cli_synth_pins_the_normalised_pipeline_and_sha(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-115-synth-") as tmp:
            design = sandbox(Path(tmp))
            with_setundef(design)
            config = design / "design.toml"

            def fake_synthesize(cfg, out_path, *, pipeline_path=None, **kw):
                shutil.copy(FIXTURE, out_path)
                script = yosys_mod.yosys_script(cfg, out_path,
                                                setundef=kw.get("setundef"))
                token = f"write_json {out_path}"
                return {"ok": True, "out": str(out_path), "frontend": cfg.frontend,
                        "yosys_version": "0.71+mock",
                        "pipeline": script.replace(token, f"write_json {pipeline_path}", 1)}

            args = SimpleNamespace(config=str(config), json=True,
                                   setundef_zero=False)
            with mock.patch("rtllink.cli.yosys_mod.synthesize",
                            side_effect=fake_synthesize), \
                    redirect_stdout(StringIO()):
                code = cli_mod.cmd_synth(args)
            self.assertEqual(code, 0)
            text = config.read_text(encoding="utf-8")
            self.assertIn("setundef -zero; opt_clean; write_json", text)
            cfg = load_config(config)
            self.assertEqual(cfg.setundef, "zero")
            self.assertEqual(cfg.warnings, ())
            self.assertEqual(cfg.netlist_sha256, sha256(design / "data/my_ctrl.json"))
            gen = cli("gen", config)
            self.assertEqual(gen.returncode, 0, gen.stdout + gen.stderr)

    def test_cli_flag_overrides_for_one_run_only(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-115-flag-") as tmp:
            design = sandbox(Path(tmp))  # default: setundef absent ("none")
            config = design / "design.toml"

            def fake_synthesize(cfg, out_path, *, pipeline_path=None, **kw):
                shutil.copy(FIXTURE, out_path)
                script = yosys_mod.yosys_script(cfg, out_path,
                                                setundef=kw.get("setundef"))
                token = f"write_json {out_path}"
                return {"ok": True, "out": str(out_path), "frontend": cfg.frontend,
                        "yosys_version": "0.71+mock",
                        "pipeline": script.replace(token, f"write_json {pipeline_path}", 1)}

            args = SimpleNamespace(config=str(config), json=True,
                                   setundef_zero=True)
            with mock.patch("rtllink.cli.yosys_mod.synthesize",
                            side_effect=fake_synthesize), \
                    redirect_stdout(StringIO()):
                self.assertEqual(cli_mod.cmd_synth(args), 0)
            text = config.read_text(encoding="utf-8")
            self.assertIn("setundef -zero; opt_clean; write_json", text)
            self.assertNotIn('setundef = "zero"', text.split("[netlist]")[0])
            self.assertEqual(load_config(config).setundef, "none")

    def test_invalid_setundef_is_a_config_error(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-115-invalid-") as tmp:
            design = sandbox(Path(tmp))
            with_setundef(design, "maybe")
            with self.assertRaisesRegex(ConfigError, "setundef must be 'none' or 'zero'"):
                load_config(design / "design.toml")
            proc = cli("doctor", design / "design.toml")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertIn("setundef must be 'none' or 'zero'", proc.stderr)

    def test_x_is_refused_until_normalized_then_gen_passes(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-115-x-") as tmp:
            raw = x_image(Path(tmp))
            digest = sha256(raw)
            with self.assertRaises(Refusal):
                inventory(raw, module=MODULE, emitter="generic", sha256=digest)
            design = sandbox(Path(tmp), image=raw)
            refused = cli("gen", design / "design.toml", "--json")
            self.assertEqual(refused.returncode, 2, refused.stdout + refused.stderr)
            self.assertFalse((design / "gen/MyCtrl.lean").exists())

            # What `setundef -zero; opt_clean` writes: x -> 0.
            normalized = x_image(Path(tmp), normalized=True)
            accepted = sandbox(Path(tmp) / "normalized", image=normalized)
            with_setundef(accepted)
            config = accepted / "design.toml"

            def fake_synthesize(cfg, out_path, *, pipeline_path=None, **kw):
                shutil.copy(normalized, out_path)
                script = yosys_mod.yosys_script(cfg, out_path,
                                                setundef=kw.get("setundef"))
                token = f"write_json {out_path}"
                return {"ok": True, "out": str(out_path), "frontend": cfg.frontend,
                        "yosys_version": "0.71+mock",
                        "pipeline": script.replace(token, f"write_json {pipeline_path}", 1)}

            args = SimpleNamespace(config=str(config), json=False,
                                   setundef_zero=False)
            with mock.patch("rtllink.cli.yosys_mod.synthesize",
                            side_effect=fake_synthesize), \
                    redirect_stdout(StringIO()):
                self.assertEqual(cli_mod.cmd_synth(args), 0)
            self.assertEqual(cli("gen", config).returncode, 0)
            self.assertEqual(cli("gen", config, "--check").returncode, 0)
            self.assertEqual(inventory(normalized, module=MODULE,
                                       emitter="generic",
                                       sha256=sha256(normalized))["unsupported"], [])


if __name__ == "__main__":
    unittest.main()
