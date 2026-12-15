"""issue #130 stage 5: opt-in large-scale bv_decide evidence script.

The heavy proof is **not** executed: no Lean subprocess runs here.  The tests
exercise the script's dry-run / small-scale path and then feed its JSON through
the real #63 signoff/verify code (``load_bv_decide_proof`` -> ``build_manifest``
-> ``verify``), including byte / theorem / axiom / bundle tamper rejection.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue130_bvbench -v
"""

from __future__ import annotations

import copy
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SCRIPT_REL = "scripts/bvdecide_large.py"
FIXTURE_REL = "tests/fixtures/bvdecide/ScaleProofFixture.lean"
ATTEST_REL = "tests/fixtures/bvdecide/axioms.txt"
ADVISORY = "advisory / 補助証拠 (Python sampling; not exhaustiveness)"
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod              # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from rtllink.config import ConfigError          # noqa: E402


def git(root: Path, *args: str) -> str:
    proc = subprocess.run(["git", *args], cwd=str(root), capture_output=True,
                          text=True)
    if proc.returncode != 0:
        raise AssertionError(f"git {args} failed: {(proc.stderr or proc.stdout).strip()}")
    return proc.stdout.strip()


def _strip_issue145_gate(contract_path: Path) -> None:
    if not contract_path.is_file():
        return
    contract = json.loads(contract_path.read_text(encoding="utf-8"))
    for key in list(contract.get("signoff", {})):
        if key.startswith("lean_equivalence_"):
            del contract["signoff"][key]
    contract_path.write_text(json.dumps(contract, indent=2) + "\n",
                             encoding="utf-8")


def make_root(tmp: Path) -> Path:
    """A committed mini-checkout with the script, one example and the fixture."""
    root = tmp / "root"
    root.mkdir(parents=True)
    for name in ("lean-toolchain", "pyproject.toml", "lake-manifest.json",
                 "lakefile.toml"):
        shutil.copy2(ROOT / name, root / name)
    package = root / "cli" / "rtllink"
    package.mkdir(parents=True)
    for source in (ROOT / "cli" / "rtllink").glob("*.py"):
        shutil.copy2(source, package / source.name)
    for rel in ("examples/prim_fifo_sync", "external", "scripts",
                "lean/RTLLink/Spec/PrimFifoLink.lean",
                "tests/fixtures/bvdecide"):
        source, target = ROOT / rel, root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if source.is_dir():
            shutil.copytree(source, target)
        else:
            shutil.copy2(source, target)
    _strip_issue145_gate(root / "examples" / "prim_fifo_sync" / "contract.json")
    git(root, "init", "-q")
    git(root, "add", "-A")
    git(root, "-c", "user.email=test@example.invalid", "-c", "user.name=test",
        "commit", "-qm", "fixture")
    return root


def example_report(cfg) -> dict:
    """A PASS report built from StepResults; no check or Lean run."""
    detail = {
        "vacuity_status": "OK", "vacuity_ok": True,
        "mutants_killed": 5, "mutants_total": 5, "mutants_evaluated": 5,
        "mutants_unknown": 0,
        "mutants": [{"file": f"mutant_{index}.lean", "killed": True,
                     "status": "fail"} for index in range(3)]
                   + [{"file": "indep_count_mod_depth.lean", "killed": True,
                       "status": "fail"},
                      {"file": "indep_write_head.lean", "killed": True,
                       "status": "fail"}],
        "axioms": {"ok": True, "custom_axioms": [], "native_decide": False,
                   "bv_decide": False, "bv_decide_allowed": False},
    }
    steps = [
        report_mod.StepResult("inventory", report_mod.PASS,
                              detail={"sha256": cfg.netlist_sha256, "cells": 49}),
        report_mod.StepResult("gen", report_mod.PASS,
                              detail={"sha256": cfg.netlist_sha256, "checks": 128}),
        report_mod.StepResult("crosscheck", report_mod.PASS,
                              detail={"pass": True, "checks": 3884, "ran": True}),
        report_mod.StepResult("audit", report_mod.PASS, detail=detail),
        report_mod.StepResult("xcheck", report_mod.SKIP, detail={}),
    ]
    return report_mod.build_report(cfg, steps)


class ScriptTests(unittest.TestCase):
    """The script itself: small by default, no Lean, complete evidence fields."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-bvbench-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_root(self.tmp)

    def run_script(self, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(self.root / SCRIPT_REL), *args],
            cwd=str(self.root), capture_output=True, text=True, timeout=120,
            env={**os.environ, "PYTHONHASHSEED": "0"})

    def evidence(self, out: str) -> dict:
        return json.loads((self.root / out / "bvdecide_large.json").read_text())

    def test_dry_run_is_small_and_never_runs_lean(self):
        proc = self.run_script("--n", "8", "--out", "evidence/bvdecide/scale")
        self.assertEqual(proc.returncode, 0, proc.stderr[-1000:])
        self.assertNotIn("lake", proc.stderr)
        self.assertIn("dry run: no Lean executed", proc.stdout)
        doc = self.evidence("evidence/bvdecide/scale")
        self.assertEqual(doc["kind"], signoff_mod.BV_DECIDE_KIND)
        self.assertEqual(doc["schema_version"], signoff_mod.SCHEMA_VERSION)
        self.assertEqual(doc["proof_kind"], "scale-opt-in")
        self.assertIs(doc["kernel_checked"], False)
        self.assertIs(doc["scale"]["lean_executed"], False)
        self.assertIsNone(doc["scale"]["lean_exit"])
        self.assertEqual(doc["scale"]["n"], 8)
        self.assertEqual(doc["scale"]["cells"], 80)
        self.assertEqual(doc["scale"]["cones"], 17)
        self.assertEqual(doc["scale"]["projected_checks"], 18942)
        self.assertIn("wall_s", doc["scale"])
        self.assertIsInstance(doc["strategy"], dict)
        self.assertTrue(all(doc["strategy"][key] for key in
                            ("control_data_split", "copy_split", "cone_bv_decide")))
        self.assertEqual(doc["strategy"]["backend"], "bv_decide")
        self.assertEqual(doc["strategy"]["certificate"], "SAT+LRAT")
        self.assertEqual(doc["crosscheck"]["role"], "advisory")
        self.assertIn("advisory", doc["crosscheck"]["label"])
        self.assertEqual(doc["module"], "RTLLink.Spec.Gen.BvDecideScale")
        self.assertTrue(doc["theorem"].startswith("bvdecide_"))
        self.assertTrue(doc["axioms"])
        for axiom in doc["axioms"]:
            self.assertRegex(axiom, r"_native\.bv_decide\.ax_")
        self.assertIn("not measured", " ".join(doc["non_claims"]))

    def test_json_is_one_object_and_fields_are_bound(self):
        proc = self.run_script("--n", "8", "--out", "evidence/bvdecide/scale",
                               "--json")
        self.assertEqual(proc.returncode, 0, proc.stderr[-1000:])
        doc = json.loads(proc.stdout)  # exactly one JSON object on stdout
        self.assertEqual(doc["lean_sha256"],
                         signoff_mod.bytes_sha256(
                             (self.root / doc["path"]).read_bytes()))
        self.assertEqual(doc["axiom_attestation"]["sha256"],
                         signoff_mod.bytes_sha256(
                             (self.root / doc["axiom_attestation"]["path"]).read_bytes()))
        for theorem in doc["theorems"]:
            self.assertTrue(signoff_mod.lean_declares_theorem(
                (self.root / doc["path"]).read_text(), theorem["name"]))
            self.assertIn(theorem["name"], {item["name"] for item in doc["theorems"]})

    def test_fixture_mode_keeps_the_small_fixture_identity(self):
        proc = self.run_script("--fixture", "--design", "prim_fifo_sync",
                               "--top", "prim_fifo_sync",
                               "--out", "evidence/bvdecide/fixture")
        self.assertEqual(proc.returncode, 0, proc.stderr[-1000:])
        doc = self.evidence("evidence/bvdecide/fixture")
        self.assertEqual(doc["proof_kind"], "fixture")
        self.assertIs(doc["kernel_checked"], True)
        self.assertEqual(doc["module"], "RTLLink.Spec.Gen.BvDecideScaleFixture")
        self.assertEqual(doc["theorem"], "bvdecide_mask_next_control_copy0")
        self.assertEqual(len(doc["theorems"]), 4)
        self.assertEqual(doc["path"], "evidence/bvdecide/fixture/BvDecideScale.lean")
        self.assertEqual((self.root / doc["path"]).read_bytes(),
                         (self.root / FIXTURE_REL).read_bytes())
        self.assertEqual((self.root / doc["axiom_attestation"]["path"]).read_bytes(),
                         (self.root / ATTEST_REL).read_bytes())
        self.assertTrue(any("fixture" in note for note in doc["non_claims"]))

    def test_bad_arguments_are_clean_exit_two(self):
        for args in (("--copies", "0"), ("--n", "0"), ("--timeout", "0"),
                     ("--fixture", "--execute")):
            with self.subTest(args=args):
                proc = self.run_script(*args)
                self.assertEqual(proc.returncode, 2)
                self.assertIn("bvdecide_large:", proc.stderr)
                self.assertEqual(proc.stdout, "")

    def test_outside_repo_is_refused(self):
        proc = self.run_script("--n", "8", "--out", str(self.tmp / "outside"))
        self.assertEqual(proc.returncode, 2)
        self.assertIn("inside the repository", proc.stderr)


class SignoffTests(unittest.TestCase):
    """#63 projection / gate / verify round-trip from script-produced evidence."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-bvbench-verify-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_root(self.tmp)
        self.example = self.root / "examples" / "prim_fifo_sync"
        self.design = self.example / "design.toml"
        self.contract_file = self.example / "contract.json"
        self.cfg = cli_mod._load(str(self.design))
        self.report = example_report(self.cfg)
        self.evidence_rel = "evidence/bvdecide/fixture/bvdecide_large.json"
        self.evidence = self.root / self.evidence_rel
        proc = subprocess.run(
            [sys.executable, str(self.root / SCRIPT_REL), "--fixture",
             "--design", self.cfg.name, "--top", self.cfg.top,
             "--out", "evidence/bvdecide/fixture"],
            cwd=str(self.root), capture_output=True, text=True, timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stderr[-1000:])
        self.commit_all()

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def commit_all(self):
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "bvbench evidence")

    def set_contract(self, **changes):
        contract = json.loads(self.contract_file.read_text(encoding="utf-8"))
        contract["signoff"].update(changes)
        self.contract_file.write_text(
            json.dumps(contract, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        self.commit_all()
        self.clear()

    def attachment(self, path: Path | None = None) -> dict:
        return signoff_mod.load_bv_decide_proof(path or self.evidence,
                                                self.cfg, self.root)

    def manifest(self, **kwargs) -> dict:
        self.clear()
        raw = signoff_mod.canonical(self.report).encode("utf-8")
        return signoff_mod.build_manifest(
            self.cfg, self.report, report_sha256=signoff_mod.bytes_sha256(raw),
            **kwargs)

    def write_fixture(self, manifest: dict) -> None:
        (self.example / "report.json").write_text(
            signoff_mod.canonical(self.report), encoding="utf-8")
        (self.example / "signoff.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")

    def verify(self) -> dict:
        self.clear()
        return signoff_mod.verify(self.example / "signoff.json")

    def record(self, manifest: dict) -> dict:
        return manifest["body"]["evidence"]["bv_decide"]

    def test_fixture_evidence_is_bound_additive_and_advisory(self):
        baseline = self.manifest()
        self.assertNotIn("evidence", baseline["body"])
        manifest = self.manifest(bv_decide_proof=self.attachment())
        record = self.record(manifest)
        self.assertEqual(manifest["assessment"]["result"], "PASS")
        for note in ("bv_decide_fixture", "bv_decide_crosscheck_advisory"):
            self.assertIn(note, manifest["assessment"]["reasons"])
        self.assertEqual(record["theorem"], "bvdecide_mask_next_control_copy0")
        self.assertEqual(record["module"], "RTLLink.Spec.Gen.BvDecideScaleFixture")
        self.assertEqual(record["path"], "evidence/bvdecide/fixture/BvDecideScale.lean")
        self.assertEqual(record["status"], "KERNEL_TYPECHECKED")
        self.assertEqual(record["proof_kind"], "fixture")
        self.assertEqual(record["required"], False)
        self.assertEqual(record["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"}))
        self.assertEqual(record["bundle"], {
            "path": self.evidence_rel,
            "sha256": signoff_mod.bytes_sha256(self.evidence.read_bytes())})
        self.assertNotEqual(manifest["digest"], baseline["digest"])
        self.assertEqual(manifest["body"]["pins"], baseline["body"]["pins"])
        self.assertEqual(manifest["body"]["tools"]["pins_sha256"],
                         baseline["body"]["tools"]["pins_sha256"])
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_required_fixture_passes_and_missing_fails(self):
        self.set_contract(bv_decide_required=True)
        missing = self.manifest()
        self.assertEqual(missing["assessment"]["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(missing["assessment"]), 1)
        self.assertIn("bv_decide_missing", missing["assessment"]["reasons"])
        self.write_fixture(missing)
        self.assertEqual(self.verify()["result"], "FAIL")
        good = self.manifest(bv_decide_proof=self.attachment())
        self.assertEqual(good["assessment"]["result"], "PASS")
        self.assertIs(self.record(good)["required"], True)
        self.write_fixture(good)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_scale_opt_in_note_and_unverified_when_required(self):
        proc = subprocess.run(
            [sys.executable, str(self.root / SCRIPT_REL), "--n", "8",
             "--design", self.cfg.name, "--top", self.cfg.top,
             "--out", "evidence/bvdecide/scale"],
            cwd=str(self.root), capture_output=True, text=True, timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stderr[-1000:])
        scale_doc = self.root / "evidence/bvdecide/scale/bvdecide_large.json"
        self.commit_all()
        manifest = self.manifest(bv_decide_proof=self.attachment(scale_doc))
        self.assertEqual(manifest["assessment"]["result"], "PASS")
        self.assertIn("bv_decide_scale_opt_in", manifest["assessment"]["reasons"])
        self.assertEqual(self.record(manifest)["proof_kind"], "scale-opt-in")
        self.assertEqual(self.record(manifest)["status"], "UNVERIFIED")
        self.set_contract(bv_decide_required=True)
        unverified = self.manifest(bv_decide_proof=self.attachment(scale_doc))
        self.assertEqual(unverified["assessment"]["result"], "UNRESOLVED")
        self.assertEqual(signoff_mod.assessment_exit(unverified["assessment"]), 3)
        self.assertIn("bv_decide_unverified", unverified["assessment"]["reasons"])
        self.write_fixture(unverified)
        self.assertEqual(self.verify()["result"], "UNRESOLVED")

    def test_lean_bytes_tamper_rejected(self):
        manifest = self.manifest(bv_decide_proof=self.attachment())
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        path = self.root / "evidence/bvdecide/fixture/BvDecideScale.lean"
        with path.open("a", encoding="utf-8") as handle:
            handle.write("\n-- tampered after the proof was signed\n")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:bv_decide_sha256_mismatch", assessment["reasons"])

    def test_attestation_bytes_tamper_rejected(self):
        manifest = self.manifest(bv_decide_proof=self.attachment())
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        path = self.root / "evidence/bvdecide/fixture/axioms.txt"
        with path.open("a", encoding="utf-8") as handle:
            handle.write("\nbvdecide_mask_next_control_copy0._native.bv_decide.ax_9_9\n")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any("bv_decide" in reason and "config:" in reason
                            for reason in assessment["reasons"]),
                        assessment["reasons"])

    def test_evidence_bundle_bytes_tamper_rejected(self):
        manifest = self.manifest(bv_decide_proof=self.attachment())
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        document = json.loads(self.evidence.read_text(encoding="utf-8"))
        document["non_claims"].append("tampered claim")
        self.evidence.write_text(json.dumps(document, indent=2) + "\n",
                                 encoding="utf-8")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any("bundle" in reason or "bv_decide" in reason
                            for reason in assessment["reasons"]),
                        assessment["reasons"])

    def test_theorem_declaration_tamper_rejected(self):
        """A forged record with recomputed hashes still cannot bless a missing theorem."""
        theorem = "bvdecide_mask_next_control_copy0"
        manifest = self.manifest(bv_decide_proof=self.attachment())
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        lean = self.root / "evidence/bvdecide/fixture/BvDecideScale.lean"
        lean.write_text(lean.read_text(encoding="utf-8").replace(
            theorem, "renamedAway"), encoding="utf-8")
        document = json.loads(self.evidence.read_text(encoding="utf-8"))
        document["lean_sha256"] = signoff_mod.bytes_sha256(lean.read_bytes())
        self.evidence.write_text(canonical(document) + "\n", encoding="utf-8")
        forged = copy.deepcopy(manifest)
        record = self.record(forged)
        record["lean_sha256"] = document["lean_sha256"]
        record["sha256"] = signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"})
        forged["digest"] = signoff_mod.canonical_hash(forged["body"])
        forged["assessment"] = signoff_mod.evaluate_gate(forged["body"])
        self.write_fixture(forged)
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any("bv_decide" in reason for reason in
                            assessment["reasons"]), assessment["reasons"])

    def test_cli_json_and_exit_contract(self):
        parser = cli_mod.build_parser()
        args = parser.parse_args(["signoff", "design.toml",
                                  "--bv-decide-proof", "fixture.json"])
        self.assertEqual(args.bv_decide_proof, "fixture.json")
        raw = (signoff_mod.canonical(self.report) + "\n").encode("utf-8")

        def run(*extra: str) -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with patch.object(sys, "stdin", io.TextIOWrapper(io.BytesIO(raw))), \
                 patch.object(cli_mod, "_atomic_write"), \
                 patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.main(["signoff", str(self.design), "--from", "-",
                                     "--gate", "--json", *extra])
            return code, out.getvalue(), err.getvalue()

        code, out, err = run("--bv-decide-proof", str(self.evidence))
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)
        self.assertEqual(self.record(payload)["status"], "KERNEL_TYPECHECKED")
        self.assertIn("bv_decide_fixture", payload["assessment"]["reasons"])

        bad = self.tmp / "bad.json"
        bad.write_text("{}", encoding="utf-8")
        self.clear()
        code, out, err = run("--bv-decide-proof", str(bad))
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("bv_decide proof", err)

        good = self.manifest(bv_decide_proof=self.attachment())
        self.write_fixture(good)

        def verify_cli() -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.main(["verify-signoff",
                                     str(self.example / "signoff.json"), "--json"])
            return code, out.getvalue(), err.getvalue()

        self.clear()
        code, out, err = verify_cli()
        self.assertEqual((code, err), (0, ""))
        self.assertEqual(json.loads(out)["assessment"]["result"], "PASS")
        path = self.root / "evidence/bvdecide/fixture/BvDecideScale.lean"
        with path.open("a", encoding="utf-8") as handle:
            handle.write("\n-- cli tamper\n")
        self.commit_all()
        self.clear()
        code, out, err = verify_cli()
        self.assertEqual(code, 2)
        self.assertIn("config:bv_decide_sha256_mismatch",
                      json.loads(out)["assessment"]["reasons"])


def canonical(value) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False)


if __name__ == "__main__":
    unittest.main()
