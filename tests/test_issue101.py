"""issue #101: two independent images, one kernel-checked equivalence proof.

The Python half is fixture-only (no Lean is run): it pins the two real image
bytes, binds the real proof file, and checks that signoff/verify recompute the
bytes, theorem declaration and sha256.  A separate, opt-in test typechecks the
proof with the pinned Lean toolchain when a built checkout is available.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue101 -v
"""

from __future__ import annotations

import copy
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod              # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402

EXAMPLE_REL = "examples/issue101_counter"
IMAGE_A = f"{EXAMPLE_REL}/data/counter_yosys.json"
IMAGE_B = f"{EXAMPLE_REL}/data/counter_slang.json"
EVIDENCE_REL = f"{EXAMPLE_REL}/evidence/lean/independent.json"
PROOF_REL = "lean/RTLLink/Spec/Gen/Issue101CounterEquiv.lean"
GEN_A_REL = "lean/RTLLink/Spec/Gen/CounterYosys.lean"
GEN_B_REL = "lean/RTLLink/Spec/Gen/CounterSlang.lean"
THEOREM = "issue101_counter_step_eq"
MODULE = "RTLLink.Spec.Gen.Issue101CounterEquiv"
SHA_A = "23c3e5f2faff7113541dfa8f47277b13b19fa07eed64234ebef0a347d562ca60"
SHA_B = "b7af5a2ced9aeef0206b6c9e385cc20bc173e2a93f5b24f85f3e58587cc53b3d"


def git(root: Path, *args: str) -> str:
    proc = subprocess.run(["git", *args], cwd=str(root), capture_output=True,
                          text=True)
    if proc.returncode != 0:
        raise AssertionError(f"git {args} failed: {(proc.stderr or proc.stdout).strip()}")
    return proc.stdout.strip()


def make_root(tmp: Path) -> Path:
    """A committed mini-checkout containing only issue #101's inputs."""
    root = tmp / "root"
    root.mkdir(parents=True)
    for name in ("lean-toolchain", "pyproject.toml", "lake-manifest.json",
                 "lakefile.toml"):
        shutil.copy2(ROOT / name, root / name)
    init = root / "cli" / "rtllink" / "__init__.py"
    init.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(ROOT / "cli" / "rtllink" / "__init__.py", init)
    for rel in (EXAMPLE_REL, "scripts", PROOF_REL, GEN_A_REL, GEN_B_REL):
        source, target = ROOT / rel, root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if source.is_dir():
            shutil.copytree(source, target)
        else:
            shutil.copy2(source, target)
    for stale in ("report.json", "signoff.json"):
        path = root / EXAMPLE_REL / stale
        if path.exists():
            path.unlink()
    git(root, "init", "-q")
    git(root, "add", "-A")
    git(root, "-c", "user.email=test@example.invalid", "-c", "user.name=test",
        "commit", "-qm", "issue101 fixture")
    return root


def example_report(cfg) -> dict:
    detail = {
        "vacuity_status": "OK", "vacuity_ok": True,
        "mutants_killed": 2, "mutants_total": 2, "mutants_evaluated": 2,
        "mutants_unknown": 0,
        "mutants": [
            {"file": "mut_no_increment.lean", "killed": True, "status": "fail"},
            {"file": "indep_reset_ignored.lean", "killed": True, "status": "fail"},
        ],
        "axioms": {"ok": True, "custom_axioms": [], "native_decide": False,
                   "bv_decide": False, "bv_decide_allowed": False},
    }
    steps = [
        report_mod.StepResult("inventory", report_mod.PASS,
                              detail={"sha256": cfg.netlist_sha256, "cells": 4}),
        report_mod.StepResult("gen", report_mod.PASS,
                              detail={"sha256": cfg.netlist_sha256, "checks": 29}),
        report_mod.StepResult("crosscheck", report_mod.PASS,
                              detail={"pass": True, "checks": 32, "ran": True}),
        report_mod.StepResult("audit", report_mod.PASS, detail=detail),
        report_mod.StepResult("xcheck", report_mod.SKIP, detail={}),
    ]
    return report_mod.build_report(cfg, steps)


class Issue101EvidenceTests(unittest.TestCase):
    """Real two-image evidence: distinct sha, kernel theorem, verify recompute."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue101-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_root(self.tmp)
        self.example = self.root / EXAMPLE_REL
        self.cfg = cli_mod._load(str(self.example / "design.toml"))
        self.report = example_report(self.cfg)
        self.clear()

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def commit_all(self):
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "issue101 update")

    def attachment(self) -> dict:
        return signoff_mod.load_lean_equivalence(
            self.root / EVIDENCE_REL, self.cfg, self.root)

    def manifest(self, **kwargs) -> dict:
        self.clear()
        raw = signoff_mod.canonical(self.report).encode("utf-8")
        return signoff_mod.build_manifest(
            self.cfg, self.report, report_sha256=signoff_mod.bytes_sha256(raw),
            **kwargs)

    def write_manifest(self, manifest: dict) -> None:
        (self.example / "report.json").write_text(
            signoff_mod.canonical(self.report), encoding="utf-8")
        (self.example / "signoff.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")

    def verify(self) -> dict:
        self.clear()
        return signoff_mod.verify(self.example / "signoff.json")

    def record(self, manifest: dict) -> dict:
        return manifest["body"]["evidence"]["lean_equivalence"]

    def test_images_are_real_pinned_and_distinct(self):
        sha_a = signoff_mod.bytes_sha256((ROOT / IMAGE_A).read_bytes())
        sha_b = signoff_mod.bytes_sha256((ROOT / IMAGE_B).read_bytes())
        self.assertEqual((sha_a, sha_b), (SHA_A, SHA_B))
        self.assertNotEqual(sha_a, sha_b)
        cfg_slang = cli_mod._load(str(ROOT / EXAMPLE_REL / "design.slang.toml"))
        self.assertEqual(cfg_slang.netlist_sha256, SHA_B)
        for rel in (GEN_A_REL, GEN_B_REL):
            text = (ROOT / rel).read_text(encoding="utf-8")
            self.assertIn("Generated by cli/rtllink/emit_generic.py", text)

    def test_independent_image_evidence_passes_required_gate(self):
        attachment = self.attachment()
        self.assertEqual(attachment["proof_kind"], "independent-image")
        self.assertEqual(attachment["theorem"], THEOREM)
        self.assertEqual([image["sha256"] for image in attachment["images"]],
                         [SHA_A, SHA_B])
        manifest = self.manifest(lean_equiv=attachment)
        self.assertEqual(manifest["assessment"]["result"], "PASS")
        self.assertNotIn("lean_equivalence_fixture",
                         manifest["assessment"]["reasons"])
        record = self.record(manifest)
        self.assertEqual(record["status"], "KERNEL_TYPECHECKED")
        self.assertEqual(record["proof_kind"], "independent-image")
        self.assertEqual(record["theorem"], THEOREM)
        self.assertEqual(record["module"], MODULE)
        self.assertEqual(record["path"], PROOF_REL)
        self.assertEqual(record["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"}))
        self.assertEqual([image["sha256"] for image in record["images"]],
                         [SHA_A, SHA_B])
        self.assertEqual(len([entry for entry in manifest["body"]["tcb"]
                              if entry.get("id") == signoff_mod.LEAN_EQUIV_TCB_ID]), 1)
        self.write_manifest(manifest)
        verified = self.verify()
        self.assertEqual(verified["result"], "PASS")

    def test_baseline_without_evidence_fails_required_gate(self):
        manifest = self.manifest()
        self.assertEqual(manifest["assessment"]["result"], "FAIL")
        self.assertIn("lean_equivalence_missing",
                      manifest["assessment"]["reasons"])

    def test_fixture_proof_kind_is_rejected_by_required_gate(self):
        document = json.loads((ROOT / EVIDENCE_REL).read_text(encoding="utf-8"))
        document["proof_kind"] = "fixture"
        document["images"][1] = {"path": IMAGE_A, "sha256": SHA_A}
        path = self.example / "evidence" / "lean" / "fixture.json"
        path.write_text(json.dumps(document, indent=2) + "\n", encoding="utf-8")
        attachment = signoff_mod.load_lean_equivalence(path, self.cfg, self.root)
        # The same-bytes stand-in is accepted as a fixture, but this contract
        # explicitly requires two independent images, so the gate must refuse.
        manifest = self.manifest(lean_equiv=attachment)
        self.assertEqual(manifest["assessment"]["result"], "FAIL")
        self.assertIn("lean_equivalence_independent_image_missing",
                      manifest["assessment"]["reasons"])

    def test_tampered_image_bytes_are_rejected_by_verify(self):
        manifest = self.manifest(lean_equiv=self.attachment())
        self.write_manifest(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        path = self.root / IMAGE_B
        with path.open("a", encoding="utf-8") as handle:
            handle.write("\n")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any("lean_equivalence" in reason
                            for reason in assessment["reasons"]),
                        assessment["reasons"])

    def test_missing_theorem_is_rejected_by_verify(self):
        manifest = self.manifest(lean_equiv=self.attachment())
        proof = self.root / PROOF_REL
        proof.write_text(proof.read_text(encoding="utf-8").replace(
            THEOREM, "renamedAway"), encoding="utf-8")
        document = json.loads((self.root / EVIDENCE_REL).read_text(encoding="utf-8"))
        document["lean_sha256"] = signoff_mod.bytes_sha256(proof.read_bytes())
        (self.root / EVIDENCE_REL).write_text(
            json.dumps(document, indent=2) + "\n", encoding="utf-8")
        self.commit_all()
        with self.assertRaises(signoff_mod.ConfigError):
            self.attachment()
        # A forged manifest with a recomputed digest still cannot bless the
        # missing theorem declaration.
        proof.write_text(proof.read_text(encoding="utf-8").replace(
            "renamedAway", THEOREM), encoding="utf-8")
        forged = copy.deepcopy(manifest)
        record = self.record(forged)
        record["sha256"] = signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"})
        forged["digest"] = signoff_mod.canonical_hash(forged["body"])
        forged["assessment"] = signoff_mod.evaluate_gate(forged["body"])
        self.write_manifest(forged)
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)


class Issue101KernelTests(unittest.TestCase):
    """Opt-in: typecheck the real proof with the pinned Lean toolchain."""

    def test_proof_is_kernel_typechecked(self):
        env = dict(os.environ)
        elan = str(Path.home() / ".elan" / "bin")
        env["PATH"] = f"{elan}:{env.get('PATH', '')}"
        try:
            proc = subprocess.run(
                ["lake", "env", "lean", PROOF_REL], cwd=str(ROOT), env=env,
                capture_output=True, text=True, timeout=300)
        except (OSError, subprocess.SubprocessError):
            self.skipTest("lake env lean unavailable")
        if proc.returncode != 0 and "unknown module prefix" in (proc.stderr or ""):
            self.skipTest("Lean build cache unavailable")
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)


if __name__ == "__main__":
    unittest.main()
