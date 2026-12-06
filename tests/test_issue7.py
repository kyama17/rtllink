"""issue #7 (P0) regression tests: name is a label, behaviour is explicit.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue7 -v
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import yosys as yosys_mod  # noqa: E402
from rtllink.config import ConfigError, load_config  # noqa: E402
from rtllink.emit_lean import Refusal  # noqa: E402
from rtllink.ir import inventory  # noqa: E402

BUNDLED = ROOT / "lean" / "RTLLink" / "Spec" / "Gen"
BUNDLED_SHA = {
    "PrimFifoD2.lean": "eeef047326df3ebdceff51ae8c8394f3ee6b4011ce1ea609287435d6d2c54d0b",
    "PrimArbiterPpcN4.lean": "20260c7d541d1b3be90e0a0b1042922c341f2d6706f57fb86dcda658c33b6350",
    "PrimFifoAsyncD4W8.lean": "bc53f4123b492f763869ec8d7e8a174277850c0fb7bd12d12b2b99a4ab1d76b4",
    "PrimArbiterPpcN4Edp1Dw8.lean": "4e85a13d3c695d4450f3a2b4badbe8edd9d8b510243f085a3229e74e36351b26",
    "PrimArbiterPpcN8Edp0.lean": "0067c3dc4024693d1f07544fd3587b43c5dc6da52209d045b170897b58f2a0f9",
}
EXAMPLES = {
    "prim_fifo_sync": ("fifo_d2", "prim_fifo_sync", "PrimFifoD2.lean", 49,
                       "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"),
    "prim_arbiter_ppc": ("arbiter_ppc_n4", "prim_arbiter_ppc", "PrimArbiterPpcN4.lean", 18,
                         "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c"),
    "prim_fifo_async": ("fifo_async_d4_w8", "prim_fifo_async", "PrimFifoAsyncD4W8.lean", 59,
                        "290a762bae2606e2605c7f2bc39c7c5d3b1a7bb4ee048215b320dd9710025d08"),
    "prim_arbiter_wide": ("arbiter_wide", "prim_arbiter_ppc", "PrimArbiterPpcN4Edp1Dw8.lean", 22,
                          "8326c31769f6980f6667a74acd0c55c53dde44dc0c1342d9e04856b3d1d654f7"),
    "skid_buffer_x": ("skid_x", "skid_buffer", "SkidDw1.lean", 32,
                      "71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d"),
}
# These lines were present before issue #7 and must remain byte-identical.
GOLDEN = {
    "prim_fifo_sync": (
        'sha256 = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"',
        'yosys = "0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8), oss-cad-suite 2026-12-01"',
        'model = "../../lean/RTLLink/Spec/Gen/PrimFifoD2.lean"',
    ),
    "prim_arbiter_ppc": (
        'sha256 = "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c"',
        'yosys = "0.71+164 (git sha1 9e75a4385)"',
        'model = "../../lean/RTLLink/Spec/Gen/PrimArbiterPpcN4.lean"',
    ),
    "prim_fifo_async": (
        'sha256 = "290a762bae2606e2605c7f2bc39c7c5d3b1a7bb4ee048215b320dd9710025d08"',
        'yosys = "0.71+164 (git sha1 9e75a4385)"',
        'model = "../../lean/RTLLink/Spec/Gen/PrimFifoAsyncD4W8.lean"',
    ),
    "prim_arbiter_wide": (
        'sha256 = "8326c31769f6980f6667a74acd0c55c53dde44dc0c1342d9e04856b3d1d654f7"',
        'yosys = "0.71+164 (git sha1 9e75a4385)"',
        'model = "../../lean/RTLLink/Spec/Gen/PrimArbiterPpcN4Edp1Dw8.lean"',
    ),
    "skid_buffer_x": (
        'sha256 = "71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d"',
        'yosys = "0.33 (git sha1 2584903a060)"',
        'model = "../../lean/RTLLink/XVal.lean"',
    ),
}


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


def sandbox(tmp: Path, *, example: str = "prim_fifo_sync",
            name: str = "rtllink-feedback-demo", emitter: str | None = "fifo_d2",
            module: str = "prim_fifo_sync", gen_out: str = "gen/PrimFifoD2.lean",
            sha: str | None = None, copy_image: bool = True,
            extra: str = "", unpinned: bool = False) -> Path:
    """A private design directory with one of the in-repo configs as a base."""
    src = ROOT / "examples" / example
    dest = tmp / "design"
    dest.mkdir(parents=True, exist_ok=True)
    base_cfg = load_config(src / "design.toml")
    text = (src / "design.toml").read_text(encoding="utf-8")
    text = text.replace(f'name = "{src.name}"', f'name = "{name}"')
    if emitter is None:
        text = re.sub(r"^emitter = .*\n", "", text, flags=re.M)
    else:
        text = re.sub(r"^emitter = .*\n", f'emitter = "{emitter}"\n', text, flags=re.M)
    text = re.sub(r"^module = .*\n", f'module = "{module}"\n', text, flags=re.M)
    text = re.sub(r"^out = .*\n", f'out = "{gen_out}"\n', text, flags=re.M)
    if sha is not None:
        text = re.sub(r"^sha256 = .*\n", f'sha256 = "{sha}"\n', text, flags=re.M)
    if unpinned:
        for key in ("sha256", "yosys", "pipeline"):
            text = re.sub(rf"^{key} = .*\n", f'{key} = "unpinned"\n', text, flags=re.M)
    if extra:
        # Replace the original [crosscheck] section instead of duplicating it.
        kept, in_cc = [], False
        for line in text.splitlines(True):
            if line.startswith("["):
                in_cc = False
            if line.strip() == "[crosscheck]":
                in_cc = True
                continue
            if not in_cc:
                kept.append(line)
        text = "".join(kept) + "\n" + extra + "\n"
    (dest / "design.toml").write_text(text, encoding="utf-8")
    if copy_image:
        data = dest / "data"
        data.mkdir(exist_ok=True)
        shutil.copy2(base_cfg.netlist_image, data / base_cfg.netlist_image.name)
    return dest


def escape_to_bundled(dest: Path, model: str = "PrimFifoD2.lean") -> str:
    target = BUNDLED / model
    return Path(os.path.relpath(target, dest)).as_posix()


class UnknownNameTests(unittest.TestCase):
    def test_missing_emitter_exits_two_and_never_writes(self):
        before = bundled_shas()
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp), name="rtllink-feedback-demo", emitter=None)
            proc = cli("gen", design / "design.toml")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertIn("design.emitter", proc.stderr)
            self.assertFalse((design / "gen" / "PrimFifoD2.lean").exists())
        self.assertEqual(bundled_shas(), before)

    def test_unknown_emitter_exits_two(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp), emitter="bogus")
            proc = cli("gen", design / "design.toml")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertIn("design.emitter", proc.stderr)

    def test_unknown_name_is_only_a_label(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp), name="rtllink-feedback-demo")
            proc = cli("gen", design / "design.toml")
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            proc = cli("gen", design / "design.toml", "--check")
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("check ok", proc.stdout)

    def test_emitter_none_skips_without_writing(self):
        before = bundled_shas()
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp), emitter="none",
                             module="rtllink_feedback_demo")
            proc = cli("gen", design / "design.toml")
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("SKIP", proc.stdout)
            self.assertFalse((design / "gen").exists())
        self.assertEqual(bundled_shas(), before)

    def test_module_mismatch_rejected(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp), emitter="fifo_d2", module="my_block")
            proc = cli("gen", design / "design.toml")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertIn("netlist.module", proc.stderr)

    def test_crosscheck_target_none_skips_and_unknown_fails(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            skip = sandbox(Path(tmp) / "skip", emitter="none",
                           module="acme_fifo", extra="[crosscheck]\ntarget = \"none\"")
            proc = cli("crosscheck", skip / "design.toml")
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("SKIP", proc.stdout)
            bad = sandbox(Path(tmp) / "bad", emitter="none", module="acme_fifo",
                          extra="[crosscheck]\ntarget = \"bogus\"")
            proc = cli("crosscheck", bad / "design.toml")
            self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
            self.assertIn("unknown crosscheck target", proc.stdout)


class OutputGuardTests(unittest.TestCase):
    def test_gen_out_into_bundled_tree_refused_even_with_check(self):
        before = bundled_shas()
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp), gen_out=escape_to_bundled(Path(tmp) / "design"))
            for args in ((), ("--check",)):
                with self.subTest(args=args):
                    proc = cli("gen", design / "design.toml", *args)
                    self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
                    self.assertIn("lean/RTLLink", proc.stderr)
            self.assertEqual(bundled_shas(), before)

    def test_symlinked_gen_dir_is_resolved_and_refused(self):
        before = bundled_shas()
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp))
            (design / "gen").symlink_to(BUNDLED, target_is_directory=True)
            proc = cli("gen", design / "design.toml")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertIn("lean/RTLLink", proc.stderr)
            self.assertEqual(bundled_shas(), before)

    def test_absolute_gen_out_refused(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp), gen_out=str(BUNDLED / "PrimFifoD2.lean"))
            proc = cli("gen", design / "design.toml")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertIn("relative", proc.stderr)

    def test_local_gen_out_keeps_bundled_model_intact(self):
        before = bundled_shas()
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp))
            proc = cli("gen", design / "design.toml")
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            local = design / "gen" / "PrimFifoD2.lean"
            self.assertTrue(local.is_file())
            self.assertNotEqual(local.read_bytes(), b"")
            proc = cli("gen", design / "design.toml", "--check")
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(bundled_shas(), before)

    def test_check_no_write_never_writes_a_bad_gen_out(self):
        before = bundled_shas()
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp), gen_out=escape_to_bundled(Path(tmp) / "design"))
            proc = cli("check", design / "design.toml", "--no-write")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertFalse((design / "report.json").exists())
        self.assertEqual(bundled_shas(), before)


class ExampleMigrationTests(unittest.TestCase):
    def test_bundled_models_are_unchanged(self):
        self.assertEqual(bundled_shas(), BUNDLED_SHA)

    def test_config_schema_for_all_examples(self):
        for name, (emitter, module, model, _cells, _sha) in EXAMPLES.items():
            with self.subTest(example=name):
                cfg = load_config(ROOT / "examples" / name / "design.toml")
                self.assertEqual(cfg.emitter, emitter)
                self.assertEqual(cfg.netlist_module, module)
                self.assertTrue(cfg.gen_out.is_relative_to(cfg.example_dir))
                self.assertEqual(cfg.gen_out.name, model)
                self.assertEqual(cfg.crosscheck_target, name)
                self.assertEqual(cfg.name, name)

    def test_gen_check_matches_local_and_bundled_copies(self):
        for name, (_emitter, _module, model, _cells, _sha) in EXAMPLES.items():
            with self.subTest(example=name):
                proc = cli("gen", ROOT / "examples" / name / "design.toml", "--check")
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                if name != "skid_buffer_x":
                    local = ROOT / "examples" / name / "gen" / model
                    self.assertEqual(local.read_bytes(), (BUNDLED / model).read_bytes())

    def test_inventory_uses_explicit_module(self):
        for name, (emitter, module, _model, cells, sha) in EXAMPLES.items():
            with self.subTest(example=name):
                cfg = load_config(ROOT / "examples" / name / "design.toml")
                result = inventory(cfg.netlist_image, module=cfg.netlist_module,
                                   emitter=cfg.emitter, sha256=cfg.netlist_sha256)
                self.assertTrue(result["ok"], result.get("message"))
                self.assertEqual(result["module"], module)
                self.assertEqual(result["cells"], cells)
                self.assertEqual(result["sha256"], sha)
                self.assertFalse(result.get("generic", False))

    def test_golden_diff_except_the_three_new_keys(self):
        for name, lines in GOLDEN.items():
            with self.subTest(example=name):
                text = (ROOT / "examples" / name / "design.toml").read_text(encoding="utf-8")
                for line in lines:
                    self.assertIn(line, text)
                self.assertEqual(text.count("emitter = "), 1)
                self.assertEqual(text.count("module = "), 1)
                self.assertEqual(text.count("out = "), 1)

    def test_cli_check_no_write_summary(self):
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        before = bundled_shas()
        for name in EXAMPLES:
            with self.subTest(example=name):
                design = ROOT / "examples" / name / "design.toml"
                proc = cli("check", design, "--no-write", timeout=1800)
                self.assertEqual(proc.returncode, 0, proc.stdout[-1500:] + proc.stderr[-1500:])
                report = json.loads((design.parent / "report.json").read_text())
                self.assertEqual(report["exit_code"], 0)
                self.assertEqual(report["design"], name)
                self.assertEqual(report["summary"]["PASS"], 4)
                self.assertEqual(report["summary"]["SKIP"], 1)
                self.assertEqual(report["summary"]["TIMEOUT"], 0)
                self.assertEqual(report["summary"]["UNKNOWN"], 0)
        self.assertEqual(bundled_shas(), before)


class GenericInventoryTests(unittest.TestCase):
    def test_unknown_module_gets_law_free_inventory(self):
        source = ROOT / "examples/skid_buffer_x/data/skid_dw1.json"
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            path = Path(tmp) / "acme_fifo.json"
            data = json.loads(source.read_text())
            data["modules"] = {"acme_fifo": data["modules"]["skid_buffer"]}
            path.write_text(json.dumps(data))
            digest = sha256(path)
            result = inventory(path, module="acme_fifo", emitter="none", sha256=digest)
            self.assertTrue(result["ok"])
            self.assertEqual(result["sha256"], digest)
            self.assertEqual(result["cells"], 32)
            self.assertTrue(result["generic"])
            self.assertEqual(result["laws_applied"], [])
            self.assertEqual(result["checked_assignments"], 0)
            self.assertGreater(len(result["state_regs"]), 0)
            self.assertGreater(len(result["clock_domains"]), 0)
            with self.assertRaises(Refusal):
                inventory(path, module="acme_fifo", emitter="none", sha256="0" * 64)

    def test_unknown_module_with_known_emitter_is_rejected(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp), emitter="fifo_d2", module="acme_fifo")
            proc = cli("gen", design / "design.toml")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertIn("netlist.module", proc.stderr)

    def test_emitter_none_pipeline_skips_all_steps_that_claim_laws(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp), emitter="none", module="acme_fifo",
                             extra="[crosscheck]\ntarget = \"none\"")
            self.assertEqual(cli("gen", design / "design.toml").returncode, 0)
            inv = cli("inventory", design / "design.toml")
            self.assertEqual(inv.returncode, 0, inv.stdout + inv.stderr)
            self.assertIn("49 cells", inv.stdout)
            self.assertEqual(cli("crosscheck", design / "design.toml").returncode, 0)


class UnpinnedTests(unittest.TestCase):
    def test_only_doctor_accepts_unpinned(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp), unpinned=True, copy_image=False)
            cfg = load_config(design / "design.toml")
            self.assertEqual(cfg.netlist_sha256, "unpinned")
            self.assertEqual(cfg.yosys_version, "unpinned")
            self.assertEqual(cfg.pipeline, "unpinned")
            for command in ("gen", "inventory", "crosscheck", "check"):
                with self.subTest(command=command):
                    proc = cli(command, design / "design.toml")
                    self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
                    self.assertIn("synth", proc.stderr)
            self.assertFalse((design / "report.json").exists())
            if yosys_mod.lean_available():
                proc = cli("doctor", design / "design.toml")
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                self.assertIn("UNPINNED", proc.stdout)

    def test_bad_sha_is_a_config_error(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue7-") as tmp:
            design = sandbox(Path(tmp), sha="deadbeef")
            with self.assertRaises(ConfigError):
                load_config(design / "design.toml")


if __name__ == "__main__":
    unittest.main()
