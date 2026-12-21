"""issue #113: actionable next steps for `doctor` / `signoff` outside a checkout.

Two contexts are simulated with a copied CLI package: a standalone PyPI wheel
(no checkout markers) and a source checkout (markers present).  Everything else
-- exit codes, canonical error lines, single-JSON output and the digest / pin
contract -- is asserted unchanged.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue113 -v
"""

from __future__ import annotations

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
EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod              # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from tests.test_doctor_default import expected_exit  # noqa: E402
from tests.test_signoff import fixture_report    # noqa: E402

WHEEL_GUIDANCE = (
    "no design.toml found; standalone PyPI wheel: run "
    "`rtllink init <dir>`, then `rtllink doctor <dir>/design.toml`"
)
CHECKOUT_GUIDANCE = "no design.toml found; source checkout: pass the bundled example"
GHCR_IMAGE = "ghcr.io/kyama17/rtllink:v0.5.15"

LAUNCHER = (
    "#!/usr/bin/env python3\n"
    "import sys\n"
    "from pathlib import Path\n"
    "sys.path.insert(0, str(Path(__file__).resolve().parent / 'cli'))\n"
    "from rtllink.cli import main\n"
    "raise SystemExit(main())\n"
)


def fake_tree(tmp: Path, *, checkout: bool) -> Path:
    """A CLI installation tree with or without rtllink checkout markers."""
    tree = tmp / ("checkout" if checkout else "wheel")
    package = tree / "cli" / "rtllink"
    package.mkdir(parents=True)
    for source in (ROOT / "cli" / "rtllink").glob("*.py"):
        shutil.copy2(source, package / source.name)
    (tree / "rtllink").write_text(LAUNCHER, encoding="utf-8")
    if checkout:
        # The markers are enough for find_repo_root_or_none(); examples/ is
        # deliberately absent so no default config resolves and the error path
        # is reached in both contexts.
        (tree / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n",
                                             encoding="utf-8")
        (tree / "pyproject.toml").write_text(
            '[project]\nname = "rtllink"\nversion = "0.5.15"\n', encoding="utf-8")
    return tree


def run(tree: Path, cwd: Path, *args: str) -> subprocess.CompletedProcess:
    env = {**os.environ, "RTLLINK_DEBUG": "0"}
    env.pop("PYTHONPATH", None)          # never borrow the checkout's modules
    return subprocess.run(
        [sys.executable, str(tree / "rtllink"), *map(str, args)],
        cwd=cwd, env=env, capture_output=True, text=True, timeout=120,
    )


def _strip_issue145_gate(contract_path: Path) -> None:
    if not contract_path.is_file():
        return
    contract = json.loads(contract_path.read_text(encoding="utf-8"))
    for key in list(contract.get("signoff", {})):
        if key.startswith("lean_equivalence_"):
            del contract["signoff"][key]
    contract_path.write_text(json.dumps(contract, indent=2) + "\n",
                             encoding="utf-8")


class DoctorContextTests(unittest.TestCase):
    def test_wheel_context_suggests_init_then_doctor(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-113-wheel-") as tmp:
            tree = fake_tree(Path(tmp), checkout=False)
            work = tree / "work"
            work.mkdir()
            proc = run(tree, work, "doctor")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertEqual(proc.stdout, "")
            self.assertEqual(proc.stderr.strip(), "error: " + WHEEL_GUIDANCE)
            self.assertNotIn("examples/", proc.stderr)
            self.assertNotIn("Traceback", proc.stderr)

    def test_checkout_context_points_at_the_bundled_example(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-113-checkout-") as tmp:
            tree = fake_tree(Path(tmp), checkout=True)
            work = tree / "work"
            work.mkdir()
            proc = run(tree, work, "doctor")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertEqual(proc.stdout, "")
            self.assertIn(CHECKOUT_GUIDANCE, proc.stderr)
            self.assertIn("examples/prim_fifo_sync/design.toml", proc.stderr)
            self.assertIn("rtllink doctor ", proc.stderr)
            self.assertNotIn("standalone PyPI wheel", proc.stderr)

    def test_wheel_with_an_explicit_config_still_works_and_stays_one_json(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-113-doctor-") as tmp:
            tree = fake_tree(Path(tmp), checkout=False)
            work = tree / "work"
            work.mkdir()
            self.assertEqual(run(tree, work, "init", "block").returncode, 0)
            design = work / "block"
            proc = run(tree, design, "doctor", "design.toml", "--json")
            self.assertEqual(proc.returncode, expected_exit(),
                             proc.stdout + proc.stderr)
            payload = json.loads(proc.stdout)   # exactly one object, no header
            self.assertEqual(payload["design_toml"], "design.toml")
            self.assertEqual(proc.stderr, "")


class SignoffGuidanceTests(unittest.TestCase):
    def test_gate_hints_name_the_environment_and_the_pin_reason(self):
        for reason, name in (
            ("config:toolchain_pin_missing", "toolchain_pin_missing"),
            ("config:version_mismatch", "version_mismatch"),
            ("config_error:mathlib_revision_missing", "mathlib_revision_missing"),
            ("config:toolchain_drift", "toolchain_drift"),
        ):
            with self.subTest(reason=reason):
                hints = signoff_mod.gate_hints([reason])
                joined = "\n".join(hints)
                self.assertTrue(hints)
                self.assertIn(name, joined)
                self.assertIn("source checkout", joined)
                self.assertIn(GHCR_IMAGE, joined)
                self.assertIn("pip install -e .", joined)

    def test_hints_are_display_only(self):
        reasons = ["config:version_mismatch"]
        snapshot = list(reasons)
        signoff_mod.gate_hints(reasons)
        self.assertEqual(reasons, snapshot)
        assessment = {"result": "FAIL", "reasons": reasons}
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertEqual(signoff_mod.gate_hints([]), [])

    def _wheel_design(self, tree: Path, work: Path, *, pins: bool) -> Path:
        shutil.copytree(EXAMPLE, work)
        _strip_issue145_gate(work / "contract.json")
        for generated in ("report.json", "signoff.json"):
            path = work / generated
            if path.exists():
                path.unlink()
        cfg = cli_mod._load(work / "design.toml")
        report = fixture_report(cfg)
        (work / "report.json").write_text(
            signoff_mod.canonical(report) + "\n", encoding="utf-8")
        if pins:
            (tree / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n",
                                                 encoding="utf-8")
            (tree / "lake-manifest.json").write_text(json.dumps({
                "packages": [{"name": "mathlib", "rev": "deadbeef"}],
            }), encoding="utf-8")
            (tree / "pyproject.toml").write_text(
                '[project]\nversion = "9.9.9"\n', encoding="utf-8")
            (tree / "lakefile.toml").write_text('version = "0.5.15"\n',
                                                encoding="utf-8")
        return work

    def test_missing_pins_error_points_at_checkout_or_ghcr(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-113-pins-") as tmp:
            tree = fake_tree(Path(tmp), checkout=False)
            work = tree / "work"
            self._wheel_design(tree, work, pins=False)
            for extra in ((), ("--json",)):
                with self.subTest(extra=extra):
                    proc = run(tree, work, "signoff", "design.toml",
                               "--gate", *extra)
                    self.assertEqual(proc.returncode, 2,
                                     proc.stdout + proc.stderr)
                    self.assertEqual(proc.stdout, "")
                    self.assertIn("error: toolchain_pin_missing", proc.stderr)
                    self.assertIn("hint: toolchain_pin_missing:", proc.stderr)
                    self.assertIn("source checkout", proc.stderr)
                    self.assertIn(GHCR_IMAGE, proc.stderr)

    def test_version_mismatch_error_points_at_checkout_or_ghcr(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-113-version-") as tmp:
            tree = fake_tree(Path(tmp), checkout=False)
            work = tree / "work"
            self._wheel_design(tree, work, pins=True)
            proc = run(tree, work, "signoff", "design.toml", "--gate")
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertEqual(proc.stdout, "")
            self.assertIn("error: version_mismatch", proc.stderr)
            self.assertIn("hint: version_mismatch:", proc.stderr)
            self.assertIn("source checkout", proc.stderr)
            self.assertIn(GHCR_IMAGE, proc.stderr)


class ReadmeTests(unittest.TestCase):
    def test_pypi_section_documents_the_boundary(self):
        text = (ROOT / "README.md").read_text(encoding="utf-8")
        start = text.index("### Install from PyPI")
        end = text.index("\n### ", start + 1) if "\n### " in text[start + 1:] \
            else len(text)
        section = text[start:end]
        self.assertIn("| Command / purpose | Wheel alone | "
                      "Source checkout or GHCR image |", section)
        self.assertIn("rtllink init my-block", section)
        self.assertIn("rtllink doctor design.toml", section)
        self.assertNotIn("rtllink doctor examples/prim_fifo_sync/design.toml",
                         section)
        self.assertIn(GHCR_IMAGE, section)
        self.assertIn("verify-signoff", section)
        self.assertIn("signoff --gate", section)
        self.assertIn("**not** copied\ninto the wheel", section)


class ExitContractRegressionTests(unittest.TestCase):
    @staticmethod
    def _body(**changes):
        body = {
            "gates": {"required_steps": ["inventory"]},
            "decisions": [{"step": "inventory", "status": "PASS", "ran": True}],
            "audit": {
                "vacuity": {"status": "PASS", "ok": True},
                "mutants": {"evaluated": 1, "total": 1, "killed": 1,
                            "independent": 1, "unknown": 0},
                "axioms": {"ok": True},
            },
            "non_claims": ["no X propagation"],
            "tcb": [{"id": "TCB-LEAN"}],
            "tools": {"lake_build": {"exit_code": 0}},
            "report_ref": {"source": "file", "exit_code": 0, "summary": {}},
        }
        for key, value in changes.items():
            body[key] = value
        return body

    def test_0_1_2_3_vocabulary_is_unchanged(self):
        mutants = dict(self._body()["audit"]["mutants"], killed=0)
        timeout = dict(self._body()["report_ref"]["summary"], TIMEOUT=1)
        cases = (
            (self._body(), 0),
            (self._body(audit={"vacuity": {"status": "PASS", "ok": True},
                               "mutants": mutants, "axioms": {"ok": True}}), 1),
            (self._body(report_ref={"source": "file", "exit_code": 2,
                                    "summary": {}}), 2),
            (self._body(report_ref={"source": "file", "exit_code": 0,
                                    "summary": timeout}), 3),
        )
        for body, expected in cases:
            with self.subTest(expected=expected):
                assessment = signoff_mod.evaluate_gate(body)
                self.assertEqual(signoff_mod.assessment_exit(assessment), expected)

    def test_verify_signoff_json_is_one_object_for_every_exit_code(self):
        for result, reasons, expected in (
            ("PASS", [], 0),
            ("FAIL", ["mutants_survived"], 1),
            ("FAIL", ["config:version_mismatch"], 2),
            ("UNRESOLVED", ["summary_timeout"], 3),
        ):
            with self.subTest(expected=expected):
                assessment = {"policy": signoff_mod.POLICY, "result": result,
                              "reasons": reasons}
                out, err = io.StringIO(), io.StringIO()
                with mock.patch.object(signoff_mod, "verify",
                                       return_value=assessment), \
                     mock.patch("sys.stdout", out), mock.patch("sys.stderr", err):
                    code = cli_mod.main(["verify-signoff", "signoff.json", "--json"])
                payload, end = json.JSONDecoder().raw_decode(out.getvalue())
                self.assertEqual(out.getvalue()[end:].strip(), "")
                self.assertEqual(code, expected)
                self.assertEqual(payload["assessment"], assessment)
                self.assertEqual(err.getvalue(), "")
                if expected == 2:
                    self.assertIn(GHCR_IMAGE, "\n".join(payload["hints"]))


if __name__ == "__main__":
    unittest.main()
