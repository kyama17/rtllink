"""issue #89: refuse silent re-signing of a sibling signoff manifest.

A standalone project outside a git checkout has neither #47's scoped
``source_dirty`` nor a declared ``frozen_hashes``.  ``verify-signoff`` already
rejects the stale manifest; this module proves that regenerating the manifest
no longer silently rebinds the changed inputs / netlist pin.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue89 -v
"""

from __future__ import annotations

import io
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod              # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from tests.test_signoff import fixture_report   # noqa: E402


def run_cli(argv: list[str], stdin: str = "") -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    fake_stdin = io.TextIOWrapper(io.BytesIO(stdin.encode("utf-8")))
    with mock.patch("sys.stdout", out), mock.patch("sys.stderr", err), \
            mock.patch("sys.stdin", fake_stdin):
        code = cli_mod.main(argv)
    return code, out.getvalue(), err.getvalue()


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


def make_project(tmp: Path) -> Path:
    """A copied example: no ``.git``, no sibling rtllink checkout markers.

    Earlier suites may leave generated artifacts in the bundled example.  A
    standalone project must start from a clean-checkout state: in particular a
    copied ``signoff.json`` records tool-root-relative ``pins.inputs`` and
    would trip the #89 guard on the legitimate first sign.  The bundled
    example itself is never modified here -- only the copy is cleaned.
    """
    design = tmp / "sat_cnt"
    shutil.copytree(EXAMPLE, design)
    _strip_issue145_gate(design / "contract.json")
    for name in ("signoff.json", "report.json", "report.md", "matrix.json",
                 "report.junit.xml"):
        generated = design / name
        if generated.is_file():
            generated.unlink()
    for pattern in ("*.vcd", "*.sarif"):
        for generated in design.glob(pattern):
            if generated.is_file():
                generated.unlink()
    clear_caches()
    return design


def report_text(cfg) -> str:
    return signoff_mod.canonical(fixture_report(cfg)) + "\n"


class StandaloneResignTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue89-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.design = make_project(self.tmp)
        self.config = self.design / "design.toml"
        self.path = self.design / "signoff.json"

    def sign(self, *extra: str, cfg=None, stdin: str | None = None):
        cfg = cfg if cfg is not None else cli_mod._load(self.config)
        payload = stdin if stdin is not None else report_text(cfg)
        argv = ["signoff", str(self.config), "--from", "-", "--gate", *extra]
        code, out, err = run_cli(argv, payload)
        return code, out, err, cfg

    def tamper_rtl(self) -> None:
        rtl = self.design / "rtl" / "prim_fifo_sync.sv"
        rtl.write_text(rtl.read_text(encoding="utf-8") + "\n// issue89 tamper\n",
                       encoding="utf-8")
        clear_caches()

    def repin(self) -> str:
        """Change the netlist image pin only, leaving RTL inputs untouched."""
        cfg = cli_mod._load(self.config)
        old = cfg.netlist_sha256
        image = cfg.netlist_image
        image.write_bytes(image.read_bytes() + b"\n")
        sha = signoff_mod.bytes_sha256(image.read_bytes())
        text = self.config.read_text(encoding="utf-8")
        self.config.write_text(
            text.replace(f'sha256 = "{old}"', f'sha256 = "{sha}"'),
            encoding="utf-8")
        contract_path = self.design / "contract.json"
        contract = json.loads(contract_path.read_text(encoding="utf-8"))
        contract["yosys_pin"]["json_sha256"] = sha
        for key in list(contract.get("frozen_hashes") or {}):
            if key.endswith("prim_fifo_d2_w8.json"):
                contract["frozen_hashes"][key] = sha
        contract_path.write_text(
            json.dumps(contract, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        clear_caches()
        return sha

    def test_clean_first_sign_then_tamper_is_refused_without_a_write(self):
        code, out, err, cfg = self.sign()
        self.assertEqual((code, err), (0, ""), out + err)
        before = self.path.read_bytes()
        old = json.loads(before)

        self.tamper_rtl()
        cfg = cli_mod._load(self.config)
        code, out, err, _ = self.sign(cfg=cfg)
        self.assertEqual(code, 2, out + err)
        self.assertEqual(out, "")
        self.assertEqual(self.path.read_bytes(), before)
        self.assertIn("config:input_hash_mismatch", err)
        self.assertIn("--allow-input-change", err)
        self.assertNotIn("digest=", out)

        # The stale manifest is still rejected exactly as before (#85 / #47).
        code, out, err = run_cli(["verify-signoff", str(self.path), "--json"])
        self.assertEqual(code, 2, out + err)
        reasons = json.loads(out)["assessment"]["reasons"]
        self.assertIn("config:input_hash_mismatch", reasons)

        # No new digest was minted anywhere on disk.
        for candidate in self.design.rglob("signoff.json"):
            self.assertEqual(json.loads(candidate.read_text())["digest"],
                             old["digest"])

    def test_json_refusal_names_reason_changed_fields_and_required_flag(self):
        self.sign()
        before = self.path.read_bytes()
        self.tamper_rtl()
        cfg = cli_mod._load(self.config)
        code, out, err, _ = self.sign("--json", cfg=cfg)
        self.assertEqual(code, 2, out + err)
        payload = json.loads(out)
        self.assertEqual(payload["reason"], "config:input_hash_mismatch")
        self.assertEqual(payload["required_flag"], "--allow-input-change")
        self.assertIn("inputs", payload["changed"])
        self.assertEqual(payload["signoff"], str(self.path))
        self.assertEqual(self.path.read_bytes(), before)

    def test_explicit_flag_allows_a_resign_after_an_input_change(self):
        self.sign()
        old = json.loads(self.path.read_text(encoding="utf-8"))
        self.tamper_rtl()
        cfg = cli_mod._load(self.config)
        code, out, err, _ = self.sign("--json", "--allow-input-change", cfg=cfg)
        self.assertEqual(code, 0, out + err)
        payload = json.loads(out)
        self.assertEqual(payload["resign"]["allowed_by"], "--allow-input-change")
        self.assertEqual(payload["resign"]["changed"], ["inputs"])

        fresh = json.loads(self.path.read_text(encoding="utf-8"))
        self.assertNotEqual(fresh["digest"], old["digest"])
        self.assertNotIn("resign", fresh["body"])
        recorded = {entry["path"]: entry["sha256"] for entry in
                    fresh["body"]["pins"]["inputs"]["files"]}
        rtl = self.design / "rtl" / "prim_fifo_sync.sv"
        self.assertEqual(recorded["rtl/prim_fifo_sync.sv"],
                         signoff_mod.file_sha256(rtl))
        code, out, err = run_cli(["verify-signoff", str(self.path), "--json"])
        self.assertEqual(code, 0, out + err)

    def test_netlist_pin_only_change_is_refused_and_flag_allows_repin(self):
        self.sign()
        before = self.path.read_bytes()
        old = json.loads(before)
        old_sha = old["body"]["pins"]["netlist"]["sha256"]
        new_sha = self.repin()
        self.assertNotEqual(new_sha, old_sha)
        cfg = cli_mod._load(self.config)
        same_inputs = signoff_mod.build_manifest(
            cfg, fixture_report(cfg),
            report_sha256=signoff_mod.bytes_sha256(
                signoff_mod.canonical(fixture_report(cfg)).encode("utf-8")))
        self.assertEqual(same_inputs["body"]["pins"]["inputs"],
                         old["body"]["pins"]["inputs"])

        code, out, err, _ = self.sign(cfg=cfg)
        self.assertEqual(code, 2, out + err)
        self.assertEqual(self.path.read_bytes(), before)
        self.assertIn("config:source_dirty", err)
        self.assertIn("--allow-input-change", err)

        code, out, err, _ = self.sign("--json", "--allow-input-change", cfg=cfg)
        self.assertEqual(code, 0, out + err)
        payload = json.loads(out)
        self.assertNotIn("inputs", payload["resign"]["changed"])
        self.assertTrue({"netlist", "pin_sha256"} <= set(
            payload["resign"]["changed"]))
        fresh = json.loads(self.path.read_text(encoding="utf-8"))
        self.assertEqual(fresh["body"]["pins"]["netlist"]["sha256"], new_sha)
        self.assertNotEqual(fresh["digest"], old["digest"])

    def test_unreadable_sibling_is_refused_and_flag_allows_recovery(self):
        self.sign()
        self.path.write_text("{not json\n", encoding="utf-8")
        broken = self.path.read_bytes()
        code, out, err, _ = self.sign()
        self.assertEqual(code, 2, out + err)
        self.assertEqual(self.path.read_bytes(), broken)
        self.assertIn("config:resign_manifest_invalid", err)
        self.assertIn("--allow-input-change", err)
        code, out, err, _ = self.sign("--allow-input-change")
        self.assertEqual((code, err), (0, ""), out + err)

    def test_sibling_with_empty_pins_fails_closed(self):
        # A pins object with none of the three comparable fields proves no
        # identity; unlike a pre-#47 manifest it must not silently pass.
        self.sign()
        empty = json.loads(self.path.read_text(encoding="utf-8"))
        empty["body"]["pins"] = {}
        empty["digest"] = signoff_mod.canonical_hash(empty["body"])
        self.path.write_text(json.dumps(empty, indent=2) + "\n",
                             encoding="utf-8")
        before = self.path.read_bytes()
        code, out, err, _ = self.sign()
        self.assertEqual(code, 2, out + err)
        self.assertEqual(self.path.read_bytes(), before)
        self.assertIn("config:resign_manifest_invalid", err)
        self.assertIn("--allow-input-change", err)
        code, out, err, _ = self.sign("--allow-input-change")
        self.assertEqual((code, err), (0, ""), out + err)

    def test_legacy_manifest_without_inputs_is_still_regenerable(self):
        self.sign()
        legacy = json.loads(self.path.read_text(encoding="utf-8"))
        legacy["body"]["pins"].pop("inputs")
        legacy["digest"] = signoff_mod.canonical_hash(legacy["body"])
        self.path.write_text(json.dumps(legacy, indent=2) + "\n",
                             encoding="utf-8")
        code, out, err, _ = self.sign()
        self.assertEqual((code, err), (0, ""), out + err)
        fresh = json.loads(self.path.read_text(encoding="utf-8"))
        self.assertIn("inputs", fresh["body"]["pins"])
        self.assertEqual(fresh["body"]["pins"]["netlist"],
                         legacy["body"]["pins"]["netlist"])

    def test_identical_regeneration_and_bundled_example_stay_allowed(self):
        code, out, err, _ = self.sign()
        self.assertEqual((code, err), (0, ""), out + err)
        first = json.loads(self.path.read_text(encoding="utf-8"))
        code, out, err, _ = self.sign()
        self.assertEqual((code, err), (0, ""), out + err)
        second = json.loads(self.path.read_text(encoding="utf-8"))
        self.assertEqual(second["digest"], first["digest"])
        self.assertNotIn("resign", second)

        # The bundled example itself must not gain a scaffold or a guard note.
        contract = json.loads((EXAMPLE / "contract.json").read_text())
        self.assertTrue(contract["frozen_hashes"])
        self.assertFalse(any(str(value).strip().lower().startswith("todo:")
                             for value in contract["frozen_hashes"].values()))


MATRIX_DECLARATION = '''
[matrix]
configs = [
  { id = "d2_w8", params = { Depth = 2, Width = 8 } },
  { id = "d4_w8", params = { Depth = 4, Width = 8 } },
]
'''


class MatrixResignTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue89-matrix-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.design = make_project(self.tmp)
        self.config = self.design / "design.toml"
        self.config.write_text(
            self.config.read_text(encoding="utf-8") + MATRIX_DECLARATION,
            encoding="utf-8")
        self.out = self.tmp / "matrix-out"
        patcher = mock.patch.object(
            cli_mod, "run_check",
            side_effect=lambda cfg, args, **_: (fixture_report(cfg), []))
        patcher.start()
        self.addCleanup(patcher.stop)

    def run_matrix(self, *extra: str) -> tuple[int, str, str]:
        return run_cli(["signoff-matrix", str(self.config), "--out-dir",
                        str(self.out), "--json", *extra])

    def test_matrix_guards_each_sibling_and_honours_the_same_flag(self):
        code, out, err = self.run_matrix()
        self.assertEqual((code, err), (0, ""), out + err)
        first = (self.out / "d2_w8" / "signoff.json").read_bytes()
        old = json.loads(first)

        rtl = self.design / "rtl" / "prim_fifo_sync.sv"
        rtl.write_text(rtl.read_text(encoding="utf-8") + "\n// tamper\n",
                       encoding="utf-8")
        clear_caches()
        code, out, err = self.run_matrix()
        self.assertEqual(code, 2, out + err)
        payload = json.loads(out)
        self.assertEqual(payload["reason"], "config:input_hash_mismatch")
        self.assertEqual(payload["required_flag"], "--allow-input-change")
        self.assertEqual((self.out / "d2_w8" / "signoff.json").read_bytes(),
                         first)

        code, out, err = self.run_matrix("--allow-input-change")
        self.assertEqual(code, 0, out + err)
        document = json.loads(out)
        self.assertTrue(document["resign"]["configs"])
        fresh = json.loads((self.out / "d2_w8" / "signoff.json").read_text())
        self.assertNotEqual(fresh["digest"], old["digest"])


if __name__ == "__main__":
    unittest.main()
