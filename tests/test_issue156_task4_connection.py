"""issue #156 Task 4 (second half): spec-transfer connection evidence.

Pins the generic refinement/spec-transfer layer and the concrete connection
from legacy PrimFifoD2 functional-spec statements to the three unmodified
prim_fifo_sync emitted models.  Covers proof/evidence/contract pins, CI wiring
and additive signoff verification / tamper detection.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue156_task4_connection -v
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
EVIDENCE = EX / "evidence" / "lean" / "spec_connection.json"
EVIDENCE_REL = "examples/prim_fifo_sync/evidence/lean/spec_connection.json"
LEAN = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimFifoSyncSpecLink.lean"
LEAN_COPY = EX / "evidence" / "lean" / "PrimFifoSyncSpecLink.lean"
SCRIPT = ROOT / "scripts" / "build-prim-fifo-sync-spec-link-proof.py"
IMAGE_A = EX / "data" / "prim_fifo_sync_indep_unmodified.json"
IMAGE_B = EX / "data" / "prim_fifo_sync_slang_unmodified.json"
IMAGE_C = EX / "data" / "prim_fifo_sync_sv2v_unmodified.json"
GEN_A = EX / "gen" / "PrimFifoSyncIndep.lean"
GEN_B = EX / "gen" / "PrimFifoSync.lean"
GEN_C = EX / "gen" / "PrimFifoSyncSv2v.lean"
LEGACY_D2 = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimFifoD2.lean"
LEGACY_LINK = ROOT / "lean" / "RTLLink" / "Spec" / "PrimFifoLink.lean"

SHA_A = "041a735ca1551d79e250701a7f369ff8f809b863b39e7660b3f9013b28b26968"
SHA_B = "3329472a20db4574a1b48e34fe8484b8b73d9ad4aab973fb97f09936a7ec9cea"
SHA_C = "ba518a83a4f702f3b04da8ad329418b1597086362ff489497b2f2826aadb4497"
SHA_GEN_A = "d42bb18428d1e9c1faa1cbb8d786637b096ddbba5b50f87ddc6e2a84e332ff33"
SHA_GEN_B = "d0a6328e00198b1564b3ac16ca92155fb0f053a270bcb658de6440493a1c7e89"
SHA_GEN_C = "26f80266707869c695b2b9610b04e8d0171e1fe91e3ee1edbd3d680db6ff712d"
SHA_D2 = "eeef047326df3ebdceff51ae8c8394f3ee6b4011ce1ea609287435d6d2c54d0b"
SHA_LINK = "e727d9881c0b3fadcb90e60ea22f9b5c1837766d9db858f9c945c0fc42d2915d"
SHA_LEAN = "0b0934c4eb8ce467ff78e90473b327c0311683f4942cb487d6efa8eafee614c2"

MODULE = "RTLLink.Spec.Gen.PrimFifoSyncSpecLink"
MAIN_THEOREM = "primfifo_one_step_transfer_B"
WHITELIST = ["propext", "Classical.choice", "Quot.sound"]
THEOREMS = [
    "d2_inv_post", "d2_inv_step", "d2_one_step", "d2_out", "d2Run_inv",
    "primfifo_spec_step_B", "primfifo_spec_out_B", "primfifo_spec_inv_step_B",
    "primfifo_one_step_transfer_B", "primfifo_out_transfer_B",
    "primfifo_spec_init_B", "primfifo_spec_run_B", "primfifo_spec_eval_B",
    "primfifo_spec_step_A", "primfifo_spec_out_A", "primfifo_spec_inv_step_A",
    "primfifo_one_step_transfer_A", "primfifo_out_transfer_A",
    "primfifo_spec_init_A", "primfifo_spec_run_A", "primfifo_spec_eval_A",
    "primfifo_spec_step_C", "primfifo_spec_out_C", "primfifo_spec_inv_step_C",
    "primfifo_one_step_transfer_C", "primfifo_out_transfer_C",
    "primfifo_spec_init_C", "primfifo_spec_run_C", "primfifo_spec_eval_C",
    "primfifo_refinement_B", "primfifo_refinement_A", "primfifo_refinement_C",
]
GENERIC = [
    "RTLLink.Spec.SpecTransfer.Refinement.run",
    "RTLLink.Spec.SpecTransfer.Refinement.property_transfer",
    "RTLLink.Spec.SpecTransfer.Refinement.invariant_transfer",
    "RTLLink.Spec.SpecTransfer.Refinement.eval_transfer",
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
    def test_models_images_legacy_and_proof_hashes_are_pinned(self):
        for path, sha in ((IMAGE_A, SHA_A), (IMAGE_B, SHA_B),
                          (IMAGE_C, SHA_C), (GEN_A, SHA_GEN_A),
                          (GEN_B, SHA_GEN_B), (GEN_C, SHA_GEN_C),
                          (LEGACY_D2, SHA_D2), (LEGACY_LINK, SHA_LINK),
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
        for name in GENERIC:
            short = name.rsplit(".", 1)[-1]
            self.assertIn(f"theorem Refinement.{short}", text)
            self.assertIn(f"#print axioms {name}", text)
        # Key assumptions and transferred legacy statements appear verbatim.
        self.assertIn("(hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1)", text)
        self.assertIn("rtlFifoStep 1 (toRtl (decodeB s)) (mapInputB i)", text)
        self.assertIn("rtlFifoOut 1 (toRtl (decodeA s)) (mapInputA i)", text)
        self.assertIn("rtlFifoStep 1 (toRtl (decodeC s)) (mapInputC i)", text)

    def test_evidence_json_records_assumptions_axioms_and_nonclaims(self):
        doc = json.loads(EVIDENCE.read_text(encoding="utf-8"))
        self.assertEqual(doc["schema_version"], 1)
        self.assertEqual(doc["kind"], "rtllink.spec-connection")
        self.assertEqual(doc["design"], "prim_fifo_sync")
        self.assertEqual(doc["top"], "prim_fifo_sync")
        self.assertEqual(doc["theorem"], MAIN_THEOREM)
        self.assertEqual(doc["module"], MODULE)
        self.assertEqual(doc["lean_sha256"], SHA_LEAN)
        self.assertEqual(doc["proof_kind"], "spec-transfer-connection")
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
        self.assertEqual(doc["legacy"]["adapted_model_sha256"], SHA_D2)
        self.assertEqual(doc["legacy"]["link_sha256"], SHA_LINK)
        self.assertEqual(doc["legacy"]["theorem"], "primFifo_one_step")
        self.assertEqual(sorted(doc["theorems"]), sorted(THEOREMS))
        self.assertEqual(doc["generic_theorems"], GENERIC)
        self.assertEqual(sorted(doc["axioms_observed"]),
                         sorted(THEOREMS + GENERIC))
        for name, axioms in doc["axioms_observed"].items():
            self.assertTrue(set(axioms) <= set(WHITELIST), name)
        self.assertEqual(doc["axioms_observed"][MAIN_THEOREM], WHITELIST)
        self.assertEqual(doc["axioms_observed"]["d2_inv_post"],
                         ["propext", "Quot.sound"])
        for name in GENERIC:
            self.assertEqual(doc["axioms_observed"][name], [])
        self.assertIn("clr_i = 0#1", doc["assumptions"]["input"])
        self.assertIn("rst_ni = 1#1", doc["assumptions"]["input"])
        self.assertIn("rst_ni", doc["assumptions"]["init_sv2v"])
        self.assertEqual(doc["measurement"]["exit_code"], 0)
        self.assertTrue(any("clr_i=1 behavior is not transferred" in item
                            for item in doc["non_claims"]))
        self.assertTrue(any("Raw init equality to legacy gPost" in item
                            for item in doc["non_claims"]))
        self.assertTrue(any("formula-identical mirror" in item
                            for item in doc["non_claims"]))

    def test_contract_adds_spec_connection_pins_without_changing_existing(self):
        contract = json.loads((EX / "contract.json").read_text(encoding="utf-8"))
        gates = contract["signoff"]
        self.assertIs(gates["lean_equivalence_required"], True)
        self.assertEqual(gates["lean_equivalence_theorem"], "primfifo_step_eq")
        self.assertIs(gates["lean_equivalence_clr_required"], False)
        self.assertEqual(gates["lean_equivalence_clr_theorem"],
                         "primfifo_clr_step")
        self.assertIs(gates["lean_equivalence_spec_connection_required"], False)
        self.assertEqual(gates["lean_equivalence_spec_connection_theorem"],
                         MAIN_THEOREM)
        self.assertEqual(gates["lean_equivalence_spec_connection_module"], MODULE)
        self.assertEqual(
            gates["lean_equivalence_spec_connection_lean_sha256"], SHA_LEAN)
        self.assertEqual(sorted(gates["lean_equivalence_spec_connection_theorems"]),
                         sorted(THEOREMS))
        self.assertEqual(
            [(i["sha256"], i["model_sha256"])
             for i in gates["lean_equivalence_spec_connection_images"]],
            [(SHA_A, SHA_GEN_A), (SHA_B, SHA_GEN_B), (SHA_C, SHA_GEN_C)])
        legacy = gates["lean_equivalence_spec_connection_legacy"]
        self.assertEqual(legacy["adapted_model_sha256"], SHA_D2)
        self.assertEqual(legacy["link_sha256"], SHA_LINK)
        self.assertEqual(legacy["theorem"], "primFifo_one_step")
        self.assertEqual(legacy["output_theorem"], "primFifo_out")
        self.assertEqual(len(contract["non_claims"]), 13)
        for rel, expected in (contract.get("frozen_hashes") or {}).items():
            self.assertEqual(sha256(ROOT / rel), expected, rel)
        pyproject = (ROOT / "pyproject.toml").read_text(encoding="utf-8")
        self.assertRegex(pyproject, r'(?m)^version = "0\.5\.13"$')

    def test_assembly_script_reproduces_both_lean_files(self):
        proc = subprocess.run(
            [sys.executable, str(SCRIPT), "--check"], cwd=ROOT,
            capture_output=True, text=True, timeout=60)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn(SHA_LEAN, proc.stdout)

    def test_ci_lean_proof_and_signoff_gate_wire_spec_connection(self):
        ci = (ROOT / ".github" / "workflows" / "ci.yml").read_text(
            encoding="utf-8")
        self.assertIn("PrimFifoSyncSpecLink.lean", ci)
        self.assertIn("--spec-connection", ci)
        self.assertIn(EVIDENCE_REL, ci)
        self.assertIn("PrimFifoSyncSpecLink.{name}", ci)
        self.assertIn("primfifo_one_step_transfer_B", ci)
        self.assertIn("build-prim-fifo-sync-spec-link-proof.py --check", ci)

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
            if name == "d2_inv_post":
                needle = (f"{MODULE}.{name}' depends on axioms: "
                          "[propext, Quot.sound]")
            else:
                needle = (f"{MODULE}.{name}' depends on axioms: "
                          "[propext, Classical.choice, Quot.sound]")
            self.assertIn(needle, flat, name)
        for name in GENERIC:
            self.assertIn(f"'{name}' does not depend on any axioms", flat)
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
                "lean/RTLLink/Spec/Gen/PrimFifoSyncClr.lean",
                "lean/RTLLink/Spec/Gen/PrimFifoSyncSpecLink.lean"):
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
        "commit", "-qm", "issue156 task4 fixture")
    return root


class SpecConnectionSignoffTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue156t4-"))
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
            "-c", "user.name=test", "commit", "-qm", "issue156 task4 update")

    def attachments(self):
        lean = signoff_mod.load_lean_equivalence(
            self.root / "examples/prim_fifo_sync/evidence/lean/independent.json",
            self.cfg, self.root, contract=self.contract)
        frontend = signoff_mod.load_frontend_equivalence(
            self.root / "examples/prim_fifo_sync/evidence/lean/frontend_equivalence.json",
            self.cfg, self.root, contract=self.contract)
        clr = signoff_mod.load_clr_condition(
            self.root / "examples/prim_fifo_sync/evidence/lean/clr_condition.json",
            self.cfg, self.root, contract=self.contract)
        spec = signoff_mod.load_spec_connection(
            self.root / EVIDENCE_REL, self.cfg, self.root,
            contract=self.contract)
        return lean, frontend, clr, spec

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

    def test_loader_rejects_tampered_lean_model_image_and_legacy(self):
        _, _, _, spec = self.attachments()
        self.assertEqual(spec["theorem"], MAIN_THEOREM)
        self.assertEqual(spec["proof_kind"], "spec-transfer-connection")
        self.assertEqual([i["sha256"] for i in spec["images"]],
                         [SHA_A, SHA_B, SHA_C])
        self.assertEqual([i["model_sha256"] for i in spec["images"]],
                         [SHA_GEN_A, SHA_GEN_B, SHA_GEN_C])
        self.assertEqual(spec["legacy"]["link_sha256"], SHA_LINK)
        self.assertEqual(spec["generic_theorems"], GENERIC)
        # Lean file tamper.
        lean_path = self.root / "lean" / "RTLLink" / "Spec" / "Gen" / \
            "PrimFifoSyncSpecLink.lean"
        original = lean_path.read_text(encoding="utf-8")
        lean_path.write_text(original + "\n-- tamper\n", encoding="utf-8")
        with self.assertRaises(ConfigError) as ctx:
            signoff_mod.load_spec_connection(
                self.root / EVIDENCE_REL, self.cfg, self.root,
                contract=self.contract)
        self.assertIn("spec_connection_sha256_mismatch", str(ctx.exception))
        lean_path.write_text(original, encoding="utf-8")
        # Model file tamper.
        model = self.root / "examples/prim_fifo_sync/gen/PrimFifoSyncSv2v.lean"
        model_bytes = model.read_bytes()
        model.write_bytes(model_bytes + b"\n-- tamper\n")
        with self.assertRaises(ConfigError) as ctx2:
            signoff_mod.load_spec_connection(
                self.root / EVIDENCE_REL, self.cfg, self.root,
                contract=self.contract)
        self.assertIn("spec_connection_model_sha256_mismatch",
                      str(ctx2.exception))
        model.write_bytes(model_bytes)
        # Image file tamper.
        image = self.root / "examples/prim_fifo_sync/data" / \
            "prim_fifo_sync_slang_unmodified.json"
        image_bytes = image.read_bytes()
        image.write_bytes(image_bytes + b"\n")
        with self.assertRaises(ConfigError) as ctx3:
            signoff_mod.load_spec_connection(
                self.root / EVIDENCE_REL, self.cfg, self.root,
                contract=self.contract)
        self.assertIn("spec_connection_image_sha256_mismatch",
                      str(ctx3.exception))
        image.write_bytes(image_bytes)
        # Legacy link tamper.
        link = self.root / "lean" / "RTLLink" / "Spec" / "PrimFifoLink.lean"
        link_bytes = link.read_bytes()
        link.write_bytes(link_bytes + b"\n-- tamper\n")
        with self.assertRaises(ConfigError) as ctx4:
            signoff_mod.load_spec_connection(
                self.root / EVIDENCE_REL, self.cfg, self.root,
                contract=self.contract)
        self.assertIn("spec_connection_legacy_sha256_mismatch",
                      str(ctx4.exception))
        link.write_bytes(link_bytes)

    def test_signoff_and_verify_include_spec_connection_evidence(self):
        lean, frontend, clr, spec = self.attachments()
        manifest = self.manifest(lean_equiv=lean, frontend_equiv=frontend,
                                 clr_condition=clr, spec_connection=spec)
        self.assertEqual(manifest["assessment"]["result"], "PASS",
                         manifest["assessment"]["reasons"])
        record = manifest["body"]["evidence"]["spec_connection"]
        self.assertEqual(record["status"], "KERNEL_TYPECHECKED")
        self.assertEqual(record["theorem"], MAIN_THEOREM)
        self.assertEqual(record["proof_kind"], "spec-transfer-connection")
        self.assertEqual(record["legacy"]["theorem"], "primFifo_one_step")
        self.assertEqual(record["axioms_observed"][MAIN_THEOREM], WHITELIST)
        tcb_ids = [entry["id"] for entry in manifest["body"]["tcb"]]
        self.assertIn("TCB-SPEC-CONNECTION", tcb_ids)
        self.write_manifest(manifest)
        verified = self.verify()
        self.assertEqual(verified["result"], "PASS", verified["reasons"])

        # Existing v0.5.13 invocation without --spec-connection still passes.
        old = self.manifest(lean_equiv=lean, frontend_equiv=frontend,
                            clr_condition=clr)
        self.assertEqual(old["assessment"]["result"], "PASS",
                         old["assessment"]["reasons"])
        self.assertNotIn("spec_connection", old["body"].get("evidence", {}))

        # Tampering the Lean proof after signoff is rejected by verify (exit 2).
        self.write_manifest(manifest)
        lean_path = self.root / "lean" / "RTLLink" / "Spec" / "Gen" / \
            "PrimFifoSyncSpecLink.lean"
        lean_path.write_text(lean_path.read_text(encoding="utf-8") + "\n-- tamper\n",
                             encoding="utf-8")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any("spec_connection" in reason
                            for reason in assessment["reasons"]),
                        assessment["reasons"])

    def test_evidence_bundle_tamper_is_rejected_by_verify(self):
        lean, frontend, clr, spec = self.attachments()
        manifest = self.manifest(lean_equiv=lean, frontend_equiv=frontend,
                                 clr_condition=clr, spec_connection=spec)
        self.write_manifest(manifest)
        evidence = self.root / EVIDENCE_REL
        doc = json.loads(evidence.read_text(encoding="utf-8"))
        doc["assumptions"]["summary"] += " tampered"
        evidence.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any("spec_connection" in reason
                            for reason in assessment["reasons"]),
                        assessment["reasons"])

    def test_project_gates_preserves_task2_task3_task4_pins_additively(self):
        import copy
        gates = signoff_mod.project_gates(self.cfg, self.contract)
        contract_gates = self.contract["signoff"]
        # Task 2 frontend pins.
        self.assertEqual(gates["lean_equivalence_frontend_images"],
                         contract_gates["lean_equivalence_frontend_images"])
        self.assertEqual(gates["lean_equivalence_frontend_theorem"],
                         contract_gates["lean_equivalence_frontend_theorem"])
        self.assertEqual(
            gates["lean_equivalence_frontend_lean_sha256"],
            contract_gates["lean_equivalence_frontend_lean_sha256"])
        # Task 3 clr pins (the restored additive projection row).
        self.assertIn("lean_equivalence_clr_images", gates)
        self.assertEqual(
            gates["lean_equivalence_clr_images"],
            [{"path": i["path"], "sha256": i["sha256"],
              "module": i["module"], "model_path": i["model_path"],
              "model_sha256": i["model_sha256"]}
             for i in contract_gates["lean_equivalence_clr_images"]])
        self.assertEqual(gates["lean_equivalence_clr_theorem"],
                         contract_gates["lean_equivalence_clr_theorem"])
        self.assertEqual(
            gates["lean_equivalence_clr_lean_sha256"],
            contract_gates["lean_equivalence_clr_lean_sha256"])
        # Task 4 spec-connection pins coexist without dropping Task 2/3.
        self.assertEqual(
            gates["lean_equivalence_spec_connection_images"],
            contract_gates["lean_equivalence_spec_connection_images"])
        self.assertEqual(
            gates["lean_equivalence_spec_connection_legacy"],
            contract_gates["lean_equivalence_spec_connection_legacy"])
        self.assertEqual(
            gates["lean_equivalence_spec_connection_lean_sha256"],
            contract_gates["lean_equivalence_spec_connection_lean_sha256"])
        # Pre-Task-4 contract (main / v0.5.13 shape) still projects the Task 2/3
        # pins and omits only the new Task 4 keys, preserving old manifests.
        old_contract = copy.deepcopy(self.contract)
        for key in list(old_contract["signoff"]):
            if key.startswith("lean_equivalence_spec_connection_"):
                del old_contract["signoff"][key]
        old_gates = signoff_mod.project_gates(self.cfg, old_contract)
        self.assertNotIn("lean_equivalence_spec_connection_images", old_gates)
        self.assertEqual(old_gates["lean_equivalence_clr_images"],
                         gates["lean_equivalence_clr_images"])
        self.assertEqual(old_gates["lean_equivalence_frontend_images"],
                         gates["lean_equivalence_frontend_images"])
        # The restored clr image pins are actually enforced by the loader.
        bad_contract = copy.deepcopy(self.contract)
        bad_contract["signoff"]["lean_equivalence_clr_images"][0]["sha256"] = "0" * 64
        with self.assertRaises(ConfigError) as ctx:
            signoff_mod.load_clr_condition(
                self.root / "examples/prim_fifo_sync/evidence/lean/clr_condition.json",
                self.cfg, self.root, contract=bad_contract)
        self.assertIn("clr_condition_image_mismatch", str(ctx.exception))

    def test_required_spec_connection_gate_fails_when_missing(self):
        lean, frontend, clr, _ = self.attachments()
        body = self.manifest(lean_equiv=lean, frontend_equiv=frontend,
                             clr_condition=clr)["body"]
        self.assertNotIn("spec_connection", body.get("evidence", {}))
        body["gates"]["lean_equivalence_spec_connection_required"] = True
        assessment = signoff_mod.evaluate_gate(body)
        self.assertIn("spec_connection_missing", assessment["reasons"])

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
