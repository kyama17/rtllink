"""issue #85: signoff inputs of a standalone RTL project outside the checkout.

``cfg.root`` still identifies the tool checkout (.lake / lean / tool pins),
while local RTL is hashed relative to ``cfg.inputs_root``.  The #47 binding
(tampering, frozen hashes, symlink / ``..`` containment) must keep working.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue85 -v
"""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod              # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from rtllink.config import ConfigError          # noqa: E402
from tests.test_signoff import fixture_report   # noqa: E402


def git(root: Path, *args: str) -> str:
    proc = subprocess.run(["git", *args], cwd=str(root), capture_output=True,
                          text=True)
    if proc.returncode != 0:
        raise AssertionError(f"git {args} failed: {(proc.stderr or proc.stdout).strip()}")
    return proc.stdout.strip()


def commit(root: Path) -> None:
    git(root, "init", "-q")
    git(root, "add", "-A")
    git(root, "-c", "user.email=test@example.invalid", "-c", "user.name=test",
        "commit", "-qm", "fixture")


def clear_caches() -> None:
    signoff_mod._git_info.cache_clear()
    signoff_mod._lean_info.cache_clear()
    signoff_mod._mathlib_info.cache_clear()


def _strip_issue145_gate(contract_path: Path) -> None:
    if not contract_path.is_file():
        return
    contract = json.loads(contract_path.read_text(encoding="utf-8"))
    for key in list(contract.get("signoff", {})):
        if key.startswith("lean_equivalence_"):
            del contract["signoff"][key]
    contract_path.write_text(json.dumps(contract, indent=2) + "\n",
                             encoding="utf-8")


def make_external(root: Path) -> Path:
    """A committed RTL project with no rtllink repo markers of its own."""
    design = root / "dogfood" / "sat_cnt"
    design.parent.mkdir(parents=True)
    shutil.copytree(EXAMPLE, design)
    _strip_issue145_gate(design / "contract.json")
    commit(design)
    return design


def load(design: Path):
    return cli_mod._load(design / "design.toml")


def write_bundle(design: Path, cfg, report: dict) -> dict:
    raw = signoff_mod.canonical(report)
    (design / "report.json").write_text(raw, encoding="utf-8")
    manifest = signoff_mod.build_manifest(
        cfg, report, report_sha256=signoff_mod.bytes_sha256(raw.encode("utf-8")))
    (design / "signoff.json").write_text(
        json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return manifest


class ExternalRootTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue85-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.design = make_external(self.tmp)
        clear_caches()

    def test_inputs_root_is_the_design_dir_while_tool_root_is_separate(self):
        cfg = load(self.design)
        self.assertEqual(cfg.inputs_root, self.design.resolve())
        self.assertNotEqual(cfg.root, cfg.inputs_root)

        report = fixture_report(cfg)
        manifest = write_bundle(self.design, cfg, report)
        files = manifest["body"]["pins"]["inputs"]["files"]
        paths = [entry["path"] for entry in files]
        self.assertEqual(paths, sorted(set(paths)))
        self.assertIn("rtl/prim_fifo_sync.sv", paths)
        self.assertIn("rtl/prim_fifo_sync_cnt.sv", paths)
        self.assertIn("shims/prim_util_pkg.sv", paths)
        for entry in files:
            self.assertEqual(entry["sha256"],
                             signoff_mod.file_sha256(self.design / entry["path"]))
        self.assertEqual(manifest["body"]["pins"]["inputs"]["sha256"],
                         signoff_mod.canonical_hash(files))
        self.assertNotIn("config:input_hash_mismatch",
                         signoff_mod.verify(self.design / "signoff.json")["reasons"])

    def test_tampered_external_rtl_is_detected_by_verify_and_regeneration(self):
        cfg = load(self.design)
        manifest = write_bundle(self.design, cfg, fixture_report(cfg))
        rtl = self.design / "rtl" / "prim_fifo_sync.sv"
        rtl.write_text(rtl.read_text(encoding="utf-8") + "// tamper\n", encoding="utf-8")
        clear_caches()

        assessment = signoff_mod.verify(self.design / "signoff.json")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:input_hash_mismatch", assessment["reasons"])

        with self.assertRaises(ConfigError) as caught:
            signoff_mod.build_manifest(
                cfg, fixture_report(cfg),
                report_sha256=signoff_mod.bytes_sha256(
                    signoff_mod.canonical(fixture_report(cfg)).encode("utf-8")))
        self.assertIn("source_dirty", str(caught.exception))

        # After the reviewer commits the change, a fresh manifest binds the new
        # hash; it is not silently blessed by the old one.
        commit(self.design)
        clear_caches()
        fresh = write_bundle(self.design, cfg, fixture_report(cfg))
        self.assertNotEqual(fresh["digest"], manifest["digest"])
        self.assertEqual(
            next(entry["sha256"] for entry in fresh["body"]["pins"]["inputs"]["files"]
                 if entry["path"] == "rtl/prim_fifo_sync.sv"),
            signoff_mod.file_sha256(rtl))

    def test_frozen_hash_still_wins_on_an_external_root(self):
        contract_path = self.design / "contract.json"
        contract = json.loads(contract_path.read_text(encoding="utf-8"))
        contract["frozen_hashes"]["rtl/prim_fifo_sync.sv"] = signoff_mod.file_sha256(
            self.design / "rtl" / "prim_fifo_sync.sv")
        contract_path.write_text(json.dumps(contract, indent=2) + "\n", encoding="utf-8")
        commit(self.design)  # the contract itself is a watched source
        clear_caches()
        cfg = load(self.design)
        write_bundle(self.design, cfg, fixture_report(cfg))

        rtl = self.design / "rtl" / "prim_fifo_sync.sv"
        rtl.write_text(rtl.read_text(encoding="utf-8") + "// tamper\n", encoding="utf-8")
        clear_caches()
        self.assertIn("config:input_hash_mismatch",
                      signoff_mod.verify(self.design / "signoff.json")["reasons"])
        with self.assertRaises(ConfigError) as caught:
            signoff_mod.build_manifest(
                cfg, fixture_report(cfg),
                report_sha256=signoff_mod.bytes_sha256(
                    signoff_mod.canonical(fixture_report(cfg)).encode("utf-8")))
        self.assertIn("frozen hash mismatch", str(caught.exception))

    def test_tool_side_pins_and_proofs_still_use_the_checkout_root(self):
        # A bundled contract copied into a standalone project still refers to
        # proof modules / vendored sources living in the tool checkout.
        cfg = load(self.design)
        manifest = write_bundle(self.design, cfg, fixture_report(cfg))
        reasons = manifest["assessment"]["reasons"]
        self.assertFalse([reason for reason in reasons
                          if reason.startswith("config:")], reasons)
        source_files = manifest["body"]["pins"]["source"]["files"]
        self.assertTrue(source_files)
        for item in source_files:
            self.assertIsNotNone(item["sha256"], item)
        proofs = manifest["body"]["proofs"]["proved"]
        self.assertTrue(proofs)
        for proof in proofs:
            self.assertIsNotNone(proof["module_sha256"], proof)
            self.assertTrue(proof["frozen_match"], proof)
        assessment = signoff_mod.verify(self.design / "signoff.json")
        self.assertFalse([reason for reason in assessment["reasons"]
                          if reason.startswith("config:")], assessment["reasons"])

    def test_symlink_and_dotdot_cannot_escape_the_inputs_root(self):
        outside = self.tmp / "outside.sv"
        outside.write_text("module outside; endmodule\n", encoding="utf-8")
        (self.design / "rtl" / "escape.sv").symlink_to(outside)
        path = self.design / "design.toml"
        original = path.read_text(encoding="utf-8")
        cfg = load(self.design)
        try:
            path.write_text(
                original.replace('sources = ["rtl/prim_fifo_sync.sv", '
                                 '"rtl/prim_fifo_sync_cnt.sv"]',
                                 'sources = ["rtl/escape.sv"]'),
                encoding="utf-8")
            with self.assertRaises(ConfigError) as caught:
                signoff_mod.project_inputs(load(self.design), {}, self.design.resolve())
            self.assertIn("input_hash_mismatch", str(caught.exception))

            path.write_text(original.replace(
                'sources = ["rtl/prim_fifo_sync.sv", "rtl/prim_fifo_sync_cnt.sv"]',
                'sources = ["../outside.sv"]'), encoding="utf-8")
            with self.assertRaises(ConfigError) as caught:
                signoff_mod.project_inputs(load(self.design), {}, self.design.resolve())
            self.assertIn("input_hash_mismatch", str(caught.exception))

            path.write_text(original.replace(
                'include_dirs = ["rtl", "shims"]',
                'include_dirs = [".."]'), encoding="utf-8")
            with self.assertRaises(ConfigError) as caught:
                signoff_mod.project_inputs(load(self.design), {}, self.design.resolve())
            self.assertIn("outside repository root", str(caught.exception))
        finally:
            path.write_text(original, encoding="utf-8")

    def test_explicit_inputs_root_is_validated_and_signs_off_end_to_end(self):
        path = self.design / "design.toml"
        original = path.read_text(encoding="utf-8")
        rtl = self.design / "rtl"
        shutil.copy2(self.design / "shims" / "prim_util_pkg.sv",
                     rtl / "prim_util_pkg.sv")
        explicit = (original
                    .replace('sources = ["rtl/prim_fifo_sync.sv", '
                             '"rtl/prim_fifo_sync_cnt.sv"]',
                             'sources = ["prim_fifo_sync.sv", '
                             '"prim_fifo_sync_cnt.sv"]')
                    .replace('include_dirs = ["rtl", "shims"]',
                             'include_dirs = ["."]')
                    .replace('shims = ["shims/prim_util_pkg.sv"]',
                             'shims = ["prim_util_pkg.sv"]')
                    + '\n[signoff]\ninputs_root = "rtl"\n')
        try:
            path.write_text(explicit, encoding="utf-8")
            cfg = load(self.design)
            self.assertEqual(cfg.inputs_root, rtl.resolve())
            self.assertEqual(cfg.source_base, rtl.resolve())
            self.assertEqual(cfg.root, ROOT.resolve())

            commit(self.design)
            clear_caches()
            manifest = write_bundle(self.design, cfg, fixture_report(cfg))
            paths = [entry["path"] for entry in
                     manifest["body"]["pins"]["inputs"]["files"]]
            self.assertIn("prim_fifo_sync.sv", paths)
            self.assertIn("prim_util_pkg.sv", paths)
            self.assertFalse(any(item.startswith("rtl/") for item in paths), paths)
            self.assertFalse([reason for reason in manifest["assessment"]["reasons"]
                              if reason.startswith("config:")],
                             manifest["assessment"]["reasons"])
            assessment = signoff_mod.verify(self.design / "signoff.json")
            self.assertFalse([reason for reason in assessment["reasons"]
                              if reason.startswith("config:")],
                             assessment["reasons"])

            path.write_text(original + '\n[signoff]\ninputs_root = "../outside"\n',
                            encoding="utf-8")
            with self.assertRaises(ConfigError) as caught:
                load(self.design)
            self.assertIn("inside", str(caught.exception))

            path.write_text(
                original + '\n[signoff]\ninputs_root = "/tmp/outside"\n',
                encoding="utf-8")
            with self.assertRaises(ConfigError) as caught:
                load(self.design)
            self.assertIn("relative", str(caught.exception))
        finally:
            path.write_text(original, encoding="utf-8")


class ExampleDigestTests(unittest.TestCase):
    """Bundled examples keep the historical checkout-root inputs and digest."""

    def test_bundled_example_uses_the_checkout_as_inputs_root(self):
        cfg = load(EXAMPLE)
        self.assertEqual(cfg.inputs_root, ROOT.resolve())
        self.assertEqual(cfg.root, cfg.inputs_root)
        inputs = signoff_mod.project_inputs(cfg, {}, ROOT.resolve())
        paths = [entry["path"] for entry in inputs["files"]]
        self.assertIn("examples/prim_fifo_sync/rtl/prim_fifo_sync.sv", paths)


if __name__ == "__main__":
    unittest.main()
