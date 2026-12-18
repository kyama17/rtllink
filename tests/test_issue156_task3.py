"""issue #156 Task 3: explicit clr_i=1 theorem for unmodified prim_fifo_sync models.

Pins the new kernel proof module, standalone copy, assembly script, evidence
JSON, contract additive pins, CI wiring and additive signoff verification /
tamper detection.  No Lean binary is required by default; one opt-in-friendly
test runs `lean` when the pinned toolchain is available.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue156_task3 -v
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

from rtllink import cli as cli_mod  # noqa: E402
from rtllink import report as report_mod  # noqa: E402
from rtllink import signoff as signoff_mod  # noqa: E402
from rtllink.signoff import ConfigError  # noqa: E402

EX = ROOT / "examples" / "prim_fifo_sync"
EVIDENCE = EX / "evidence" / "lean" / "clr_condition.json"
EVIDENCE_REL = "examples/prim_fifo_sync/evidence/lean/clr_condition.json"
LEAN = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimFifoSyncClr.lean"
LEAN_COPY = EX / "evidence" / "lean" / "PrimFifoSyncClr.lean"
SCRIPT = ROOT / "scripts" / "build-prim-fifo-sync-clr-proof.py"
IMAGE_A = EX / "data" / "prim_fifo_sync_indep_unmodified.json"
IMAGE_B = EX / "data" / "prim_fifo_sync_slang_unmodified.json"
IMAGE_C = EX / "data" / "prim_fifo_sync_sv2v_unmodified.json"
GEN_A = EX / "gen" / "PrimFifoSyncIndep.lean"
GEN_B = EX / "gen" / "PrimFifoSync.lean"
GEN_C = EX / "gen" / "PrimFifoSyncSv2v.lean"

SHA_A = "041a735ca1551d79e250701a7f369ff8f809b863b39e7660b3f9013b28b26968"
SHA_B = "3329472a20db4574a1b48e34fe8484b8b73d9ad4aab973fb97f09936a7ec9cea"
SHA_C = "ba518a83a4f702f3b04da8ad329418b1597086362ff489497b2f2826aadb4497"
SHA_GEN_A = "d42bb18428d1e9c1faa1cbb8d786637b096ddbba5b50f87ddc6e2a84e332ff33"
SHA_GEN_B = "d0a6328e00198b1564b3ac16ca92155fb0f053a270bcb658de6440493a1c7e89"
SHA_GEN_C = "26f80266707869c695b2b9610b04e8d0171e1fe91e3ee1edbd3d680db6ff712d"
SHA_LEAN = "1040d337ab2241de1cd2b94e222f7064b49d48f5ac085e5e3a9c340f27d5e5f2"

MODULE = "RTLLink.Spec.Gen.PrimFifoSyncClr"
MAIN_THEOREM = "primfifo_clr_step"
WHITELIST = ["propext", "Classical.choice", "Quot.sound"]
THEOREMS = [
    "primfifo_clr_step",
    "primfifo_clr_pointers",
    "primfifo_clr_under_rst",
    "primfifo_clr_storage_eq",
    "primfifo_clr_out_eq",
    "primfifo_indep_clr_step",
    "primfifo_indep_clr_pointers",
    "primfifo_indep_clr_under_rst",
    "primfifo_indep_clr_storage_eq",
    "primfifo_indep_clr_out_eq",
    "primfifo_sv2v_clr_step",
    "primfifo_sv2v_clr_pointers",
    "primfifo_sv2v_clr_under_rst",
    "primfifo_sv2v_clr_storage_eq",
    "primfifo_sv2v_clr_out_eq",
]


def sha256(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git(root: Path, *args: str) -> str:
    proc = subprocess.run(["git", *args], cwd=str(root), capture_output=True,
                          text=True)
    if proc.returncode != 0:
        raise AssertionError(f"git {args} failed: {proc.stderr or proc.stdout}")
    return proc.stdout.strip()


class ProofAndEvidencePinTests(unittest.TestCase):
    def test_models_images_and_proof_hashes_are_pinned(self):
        for path, sha in ((IMAGE_A, SHA_A), (IMAGE_B, SHA_B),
                          (IMAGE_C, SHA_C), (GEN_A, SHA_GEN_A),
                          (GEN_B, SHA_GEN_B), (GEN_C, SHA_GEN_C),
                          (LEAN, SHA_LEAN), (LEAN_COPY, SHA_LEAN)):
            with self.subTest(path=path.name):
                self.assertEqual(sha256(path), sha)
        self.assertEqual(LEAN.read_bytes(), LEAN_COPY.read_bytes())

    def test_proof_has_no_forbidden_constructs_and_prints_all_axioms(self):
        text = LEAN.read_text(encoding="utf-8")
        code = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code = "\n".join(line for line in code.splitlines()
                         if not line.lstrip().startswith("--"))
        for token in ("sorry", "native_decide", "bv_decide", "axiom "):
            self.assertNotIn(token, code)
        for name in THEOREMS:
            self.assertIn(f"theorem {name}", text, name)
            self.assertIn(f"#print axioms {name}", text, name)
        # The theorem types quantify over all states/inputs and only assume
        # clr_i = 1#1; storage is compared to the clr_i=0 step, not zeroed.
        self.assertIn("(s : BSt) (i : BIn) (h : i.clr_i = 1#1)", text)
        self.assertIn("(s : ASt) (i : AIn) (h : i.clr_i = 1#1)", text)
        self.assertIn("(s : CSt) (i : CIn) (h : i.clr_i = 1#1)", text)
        self.assertIn("(PrimFifoSync.step s (bZero i)).r__driver_gen_normal_fifo_storage_0", text)
        self.assertIn("(PrimFifoSyncIndep.step s (aZero i)).r__driver_gen_normal_fifo_storage_0", text)
        self.assertIn("(PrimFifoSyncSv2v.step s (cZero i)).r_genblk1_gen_normal_fifo_storage", text)

    def test_evidence_json_records_models_axioms_and_semantics(self):
        doc = json.loads(EVIDENCE.read_text(encoding="utf-8"))
        self.assertEqual(doc["schema_version"], 1)
        self.assertEqual(doc["kind"], "rtllink.clr-condition")
        self.assertEqual(doc["design"], "prim_fifo_sync")
        self.assertEqual(doc["top"], "prim_fifo_sync")
        self.assertEqual(doc["theorem"], MAIN_THEOREM)
        self.assertEqual(doc["module"], MODULE)
        self.assertEqual(doc["lean_sha256"], SHA_LEAN)
        self.assertEqual(doc["proof_kind"], "unmodified-emitted-model-clr")
        self.assertIs(doc["kernel_checked"], True)
        self.assertIs(doc["no_new_axiom"], True)
        self.assertIs(doc["native_decide"], False)
        self.assertIs(doc["bv_decide"], False)
        self.assertEqual(doc["axiom_whitelist"], WHITELIST)
        self.assertEqual([i["sha256"] for i in doc["images"]],
                         [SHA_A, SHA_B, SHA_C])
        self.assertEqual([i["model_sha256"] for i in doc["images"]],
                         [SHA_GEN_A, SHA_GEN_B, SHA_GEN_C])
        self.assertEqual([i["cells"] for i in doc["images"]], [47, 53, 49])
        self.assertEqual(sorted(doc["theorems"]), sorted(THEOREMS))
        self.assertEqual(sorted(doc["axioms_observed"]), sorted(THEOREMS))
        for name, axioms in doc["axioms_observed"].items():
            self.assertTrue(set(axioms) <= set(WHITELIST), name)
        self.assertEqual(doc["axioms_observed"][MAIN_THEOREM], WHITELIST)
        self.assertIn("0#2", doc["semantics"]["clr_i_pointers"])
        self.assertIn("NOT cleared", doc["semantics"]["clr_i_storage"])
        self.assertIn("rst_ni", doc["semantics"]["clr_i_under_rst"])
        self.assertEqual(doc["measurement"]["exit_code"], 0)
        self.assertTrue(any("storage is explicitly shown NOT to be cleared"
                            in item for item in doc["non_claims"]))
        self.assertTrue(any("not a connection to an abstract flush"
                            in item for item in doc["non_claims"]))
        self.assertTrue(any("all exclusions/non-goals" in item
                            for item in doc["non_claims"]))

    def test_contract_adds_clr_pins_without_changing_existing_gate(self):
        contract = json.loads((EX / "contract.json").read_text(encoding="utf-8"))
        gates = contract["signoff"]
        self.assertIs(gates["lean_equivalence_required"], True)
        self.assertIs(gates["lean_equivalence_independent_image_required"], True)
        self.assertEqual(gates["lean_equivalence_theorem"],
                         "primfifo_step_eq")
        self.assertIs(gates["lean_equivalence_frontend_required"], False)
        self.assertEqual(gates["lean_equivalence_frontend_theorem"],
                         "primfifo_sv2v_vs_indep_step_eq")
        self.assertIs(gates["lean_equivalence_clr_required"], False)
        self.assertEqual(gates["lean_equivalence_clr_theorem"], MAIN_THEOREM)
        self.assertEqual(gates["lean_equivalence_clr_module"], MODULE)
        self.assertEqual(gates["lean_equivalence_clr_lean_sha256"], SHA_LEAN)
        self.assertEqual(sorted(gates["lean_equivalence_clr_theorems"]),
                         sorted(THEOREMS))
        self.assertEqual(
            [(i["sha256"], i["model_sha256"])
             for i in gates["lean_equivalence_clr_images"]],
            [(SHA_A, SHA_GEN_A), (SHA_B, SHA_GEN_B), (SHA_C, SHA_GEN_C)])
        self.assertEqual(len(contract["non_claims"]), 13)
        self.assertTrue(any("quantify over all inputs including clr_i"
                            in item for item in contract["non_claims"]))
        # Existing frozen hashes / evidence / version stay unchanged.
        for rel, expected in (contract.get("frozen_hashes") or {}).items():
            self.assertEqual(sha256(ROOT / rel), expected, rel)
        old_evidence = json.loads(
            (EX / "evidence" / "lean" / "independent.json").read_text(
                encoding="utf-8"))
        self.assertEqual([i["sha256"] for i in old_evidence["images"]],
                         [SHA_B, SHA_A])
        pyproject = (ROOT / "pyproject.toml").read_text(encoding="utf-8")
        self.assertRegex(pyproject, r'(?m)^version = "0\.5\.13"$')

    def test_assembly_script_reproduces_both_lean_files(self):
        proc = subprocess.run(
            [sys.executable, str(SCRIPT), "--check"], cwd=ROOT,
            capture_output=True, text=True, timeout=60)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn(SHA_LEAN, proc.stdout)

    def test_ci_lean_proof_and_signoff_gate_wire_clr_evidence(self):
        ci = (ROOT / ".github" / "workflows" / "ci.yml").read_text(
            encoding="utf-8")
        self.assertIn("PrimFifoSyncClr.lean", ci)
        self.assertIn("--clr-condition", ci)
        self.assertIn(EVIDENCE_REL, ci)
        self.assertIn("PrimFifoSyncClr.{name}", ci)
        self.assertIn("primfifo_clr_step", ci)
        self.assertIn("build-prim-fifo-sync-clr-proof.py --check", ci)

    def test_lean_typechecks_when_toolchain_is_available(self):
        lean = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
        try:
            proc = subprocess.run(
                [lean, str(LEAN_COPY)], cwd=ROOT, capture_output=True,
                text=True, timeout=120)
        except (OSError, subprocess.SubprocessError):
            self.skipTest("lean unavailable")
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        flat = " ".join(proc.stdout.split())
        for name in THEOREMS:
            needle = (f"{MODULE}.{name}' depends on axioms: "
                      "[propext, Classical.choice, Quot.sound]")
            self.assertIn(needle, flat)
        self.assertNotIn("sorryAx", flat)
        self.assertNotIn("_native.bv_decide", flat)


# ---------------------------------------------------------------------------
# Additive signoff gate / verify tests (fixture report, no Lean execution)
# ---------------------------------------------------------------------------

def example_report(cfg) -> dict:
    detail = {
        "vacuity_status": "OK", "vacuity_ok": True,
        "mutants_killed": 5, "mutants_total": 5, "mutants_evaluated": 5,
        "mutants_unknown": 0,
        "mutants": [
            {"file": "mut_pass.lean", "killed": True, "status": "fail"},
            {"file": "mut_full.lean", "killed": True, "status": "fail"},
            {"file": "mut_wrap.lean", "killed": True, "status": "fail"},
            {"file": "indep_count_mod_depth.lean", "killed": True, "status": "fail"},
            {"file": "indep_write_head.lean", "killed": True, "status": "fail"},
        ],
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


def make_root(tmp: Path) -> Path:
    root = tmp / "root"
    root.mkdir(parents=True)
    for name in ("lean-toolchain", "pyproject.toml", "lake-manifest.json",
                 "lakefile.toml"):
        shutil.copy2(ROOT / name, root / name)
    init = root / "cli" / "rtllink" / "__init__.py"
    init.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(ROOT / "cli" / "rtllink" / "__init__.py", init)
    for rel in ("examples/prim_fifo_sync", "external", "scripts",
                "lean/RTLLink/Machine.lean",
                "lean/RTLLink/Protocol/SyncFifo.lean",
                "lean/RTLLink/Spec/RtlSyncFifo.lean",
                "lean/RTLLink/Spec/PrimFifoLink.lean",
                "lean/RTLLink/Spec/Gen/PrimFifoD2.lean",
                "lean/RTLLink/Spec/Gen/PrimFifoSyncEquiv.lean",
                "lean/RTLLink/Spec/Gen/PrimFifoSyncFrontendEquiv.lean",
                "lean/RTLLink/Spec/Gen/PrimFifoSyncClr.lean"):
        source, target = ROOT / rel, root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if source.is_dir():
            shutil.copytree(source, target)
        else:
            shutil.copy2(source, target)
    for stale in ("report.json", "signoff.json"):
        path = root / "examples" / "prim_fifo_sync" / stale
        if path.exists():
            path.unlink()
    git(root, "init", "-q")
    git(root, "add", "-A")
    git(root, "-c", "user.email=test@example.invalid", "-c", "user.name=test",
        "commit", "-qm", "issue156 task3 fixture")
    return root


class ClrSignoffTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue156t3-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_root(self.tmp)
        self.example = self.root / "examples" / "prim_fifo_sync"
        self.cfg = cli_mod._load(str(self.example / "design.toml"))
        self.contract = signoff_mod.load_contract(self.cfg)
        self.report = example_report(self.cfg)
        self.clear()

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def commit_all(self):
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "issue156 task3 update")

    def attachments(self):
        lean = signoff_mod.load_lean_equivalence(
            self.root / "examples/prim_fifo_sync/evidence/lean/independent.json",
            self.cfg, self.root, contract=self.contract)
        frontend = signoff_mod.load_frontend_equivalence(
            self.root / "examples/prim_fifo_sync/evidence/lean/frontend_equivalence.json",
            self.cfg, self.root, contract=self.contract)
        clr = signoff_mod.load_clr_condition(
            self.root / EVIDENCE_REL, self.cfg, self.root,
            contract=self.contract)
        return lean, frontend, clr

    def manifest(self, **kwargs):
        self.clear()
        raw = signoff_mod.canonical(self.report).encode("utf-8")
        return signoff_mod.build_manifest(
            self.cfg, self.report,
            report_sha256=signoff_mod.bytes_sha256(raw), **kwargs)

    def write_manifest(self, manifest):
        (self.example / "report.json").write_text(
            signoff_mod.canonical(self.report), encoding="utf-8")
        (self.example / "signoff.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")

    def verify(self):
        self.clear()
        return signoff_mod.verify(self.example / "signoff.json")

    def test_loader_rejects_tampered_lean_model_and_image(self):
        _, _, clr = self.attachments()
        self.assertEqual(clr["theorem"], MAIN_THEOREM)
        self.assertEqual(clr["proof_kind"], "unmodified-emitted-model-clr")
        self.assertEqual([i["sha256"] for i in clr["images"]],
                         [SHA_A, SHA_B, SHA_C])
        self.assertEqual([i["model_sha256"] for i in clr["images"]],
                         [SHA_GEN_A, SHA_GEN_B, SHA_GEN_C])
        # Lean file tamper.
        lean_path = self.root / "lean" / "RTLLink" / "Spec" / "Gen" / \
            "PrimFifoSyncClr.lean"
        original = lean_path.read_text(encoding="utf-8")
        lean_path.write_text(original + "\n-- tamper\n", encoding="utf-8")
        with self.assertRaises(ConfigError) as ctx:
            signoff_mod.load_clr_condition(
                self.root / EVIDENCE_REL, self.cfg, self.root,
                contract=self.contract)
        self.assertIn("clr_condition_sha256_mismatch", str(ctx.exception))
        lean_path.write_text(original, encoding="utf-8")
        # Model file tamper.
        model = self.root / "examples/prim_fifo_sync/gen/PrimFifoSyncSv2v.lean"
        model_bytes = model.read_bytes()
        model.write_bytes(model_bytes + b"\n-- tamper\n")
        with self.assertRaises(ConfigError) as ctx2:
            signoff_mod.load_clr_condition(
                self.root / EVIDENCE_REL, self.cfg, self.root,
                contract=self.contract)
        self.assertIn("clr_condition_model_sha256_mismatch", str(ctx2.exception))
        model.write_bytes(model_bytes)
        # Image file tamper.
        image = self.root / "examples/prim_fifo_sync/data" / \
            "prim_fifo_sync_slang_unmodified.json"
        image_bytes = image.read_bytes()
        image.write_bytes(image_bytes + b"\n")
        with self.assertRaises(ConfigError) as ctx3:
            signoff_mod.load_clr_condition(
                self.root / EVIDENCE_REL, self.cfg, self.root,
                contract=self.contract)
        self.assertIn("clr_condition_image_sha256_mismatch",
                      str(ctx3.exception))
        image.write_bytes(image_bytes)

    def test_signoff_and_verify_include_clr_evidence(self):
        lean, frontend, clr = self.attachments()
        manifest = self.manifest(lean_equiv=lean, frontend_equiv=frontend,
                                 clr_condition=clr)
        self.assertEqual(manifest["assessment"]["result"], "PASS",
                         manifest["assessment"]["reasons"])
        record = manifest["body"]["evidence"]["clr_condition"]
        self.assertEqual(record["status"], "KERNEL_TYPECHECKED")
        self.assertEqual(record["theorem"], MAIN_THEOREM)
        self.assertEqual([i["sha256"] for i in record["images"]],
                         [SHA_A, SHA_B, SHA_C])
        self.assertEqual(record["proof_kind"], "unmodified-emitted-model-clr")
        self.assertEqual(record["axioms_observed"][MAIN_THEOREM], WHITELIST)
        tcb_ids = [entry["id"] for entry in manifest["body"]["tcb"]]
        self.assertIn("TCB-CLR-CONDITION", tcb_ids)
        self.write_manifest(manifest)
        verified = self.verify()
        self.assertEqual(verified["result"], "PASS", verified["reasons"])

        # Existing v0.5.13 invocation without --clr-condition still passes.
        old = self.manifest(lean_equiv=lean, frontend_equiv=frontend)
        self.assertEqual(old["assessment"]["result"], "PASS",
                         old["assessment"]["reasons"])
        self.assertNotIn("clr_condition", old["body"].get("evidence", {}))

        # Tampering the model after signoff is rejected by verify (exit 2).
        self.write_manifest(manifest)
        model = self.root / "examples/prim_fifo_sync/gen/PrimFifoSync.lean"
        model.write_text(model.read_text(encoding="utf-8") + "\n-- tamper\n",
                         encoding="utf-8")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any("clr_condition" in reason
                            for reason in assessment["reasons"]),
                        assessment["reasons"])

    def test_evidence_bundle_tamper_is_rejected_by_verify(self):
        lean, frontend, clr = self.attachments()
        manifest = self.manifest(lean_equiv=lean, frontend_equiv=frontend,
                                 clr_condition=clr)
        self.write_manifest(manifest)
        evidence = self.root / EVIDENCE_REL
        doc = json.loads(evidence.read_text(encoding="utf-8"))
        doc["semantics"]["summary"] += " tampered"
        evidence.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any("clr_condition" in reason
                            for reason in assessment["reasons"]),
                        assessment["reasons"])

    def test_required_clr_gate_fails_when_missing(self):
        lean, frontend, _ = self.attachments()
        body = self.manifest(lean_equiv=lean,
                             frontend_equiv=frontend)["body"]
        self.assertNotIn("clr_condition", body.get("evidence", {}))
        body["gates"]["lean_equivalence_clr_required"] = True
        assessment = signoff_mod.evaluate_gate(body)
        self.assertIn("clr_condition_missing", assessment["reasons"])

    def test_check_no_report_does_not_pollute_example(self):
        env = dict(os.environ, PYTHONPATH=str(ROOT / "cli"))
        elan = str(Path.home() / ".elan" / "bin")
        if elan not in env.get("PATH", ""):
            env["PATH"] = f"{elan}:{env.get('PATH', '')}"
        proc = subprocess.run(
            [sys.executable, str(ROOT / "rtllink"), "check",
             str(self.example / "design.sv2v.toml"),
             "--no-write", "--no-report"],
            cwd=str(self.root), env=env, capture_output=True, text=True,
            timeout=300)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertFalse((self.example / "report.json").exists())


if __name__ == "__main__":
    unittest.main()
