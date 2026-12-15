"""issue #62: Lean equivalence theorem as hash-bound sign-off evidence.

Fixtures only: no Lean is executed and no checked-in example is modified.
The fixture theorem in ``lean/RTLLink/Spec/Gen/LeanEquivFixture.lean`` is a
stand-in for a second image; these tests never claim otherwise.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_lean_equivalence -v
"""

from __future__ import annotations

import copy
import io
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod              # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from rtllink.config import ConfigError           # noqa: E402

LEAN_REL = "lean/RTLLink/Spec/Gen/LeanEquivFixture.lean"
IMAGE_REL = "examples/prim_fifo_sync/data/prim_fifo_d2_w8.json"
THEOREM = "genA_step_eq_genB_step"
MODULE = "RTLLink.Spec.Gen.LeanEquivFixture"


def git(root: Path, *args: str) -> str:
    proc = subprocess.run(["git", *args], cwd=str(root), capture_output=True,
                          text=True)
    if proc.returncode != 0:
        raise AssertionError(f"git {args} failed: {(proc.stderr or proc.stdout).strip()}")
    return proc.stdout.strip()


def make_root(tmp: Path) -> Path:
    """A committed mini-checkout with one example and the fixture theorem."""
    root = tmp / "root"
    root.mkdir(parents=True)
    for name in ("lean-toolchain", "pyproject.toml", "lake-manifest.json",
                 "lakefile.toml"):
        shutil.copy2(ROOT / name, root / name)
    init = root / "cli" / "rtllink" / "__init__.py"
    init.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(ROOT / "cli" / "rtllink" / "__init__.py", init)
    for rel in ("examples/prim_fifo_sync", "external", "scripts", LEAN_REL,
                "lean/RTLLink/Spec/PrimFifoLink.lean"):
        source, target = ROOT / rel, root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if source.is_dir():
            shutil.copytree(source, target)
        else:
            shutil.copy2(source, target)
    # Issue #145 raised the real prim_fifo_sync contract gate.  This module
    # isolates the #62 fixture-proof mechanics, so strip those declarations in
    # the sandbox copy and keep testing fixture vs independent-image behaviour
    # via set_contract().
    contract_path = root / "examples" / "prim_fifo_sync" / "contract.json"
    contract = json.loads(contract_path.read_text(encoding="utf-8"))
    for key in list(contract.get("signoff", {})):
        if key.startswith("lean_equivalence_"):
            del contract["signoff"][key]
    contract_path.write_text(json.dumps(contract, indent=2) + "\n", encoding="utf-8")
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


class LeanEquivEvidenceTests(unittest.TestCase):
    """#62: proof-present PASS, tamper/missing theorem FAIL, required gating."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-lean-equiv-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_root(self.tmp)
        self.example = self.root / "examples" / "prim_fifo_sync"
        self.design = self.example / "design.toml"
        self.contract_file = self.example / "contract.json"
        self.cfg = cli_mod._load(str(self.design))
        self.report = example_report(self.cfg)
        self.evidence = self.example / "evidence" / "lean" / "fixture.json"
        self.evidence.parent.mkdir(parents=True, exist_ok=True)
        self.clear()

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def commit_all(self):
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "lean equiv fixture")

    def set_contract(self, **changes):
        contract = json.loads(self.contract_file.read_text(encoding="utf-8"))
        contract["signoff"].update(changes)
        self.contract_file.write_text(
            json.dumps(contract, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        self.commit_all()
        self.clear()

    def write_evidence(self, **overrides) -> Path:
        document = {
            "schema_version": 1,
            "kind": signoff_mod.LEAN_EQUIV_KIND,
            "design": self.cfg.name,
            "top": self.cfg.top,
            "theorem": THEOREM,
            "module": MODULE,
            "lean_sha256": signoff_mod.bytes_sha256(
                (self.root / LEAN_REL).read_bytes()),
            "images": [
                {"path": IMAGE_REL, "sha256": self.cfg.netlist_sha256},
                # Fixture: the same pinned image emitted twice, not a second
                # independent image.
                {"path": IMAGE_REL, "sha256": self.cfg.netlist_sha256},
            ],
            "proof_kind": "fixture",
            "kernel_checked": True,
            "non_claims": [
                "fixture: same JSON emitted twice; no second independent image",
                "no claim about Yosys, patch, shim or emitter correctness",
            ],
        }
        document.update(overrides)
        self.evidence.write_text(
            json.dumps(document, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        return self.evidence

    def attachment(self) -> dict:
        return signoff_mod.load_lean_equivalence(
            self.evidence, self.cfg, self.root)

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
        return manifest["body"]["evidence"]["lean_equivalence"]

    def test_fixture_evidence_is_bound_additive_and_visible(self):
        baseline = self.manifest()
        self.assertEqual(baseline["assessment"]["result"], "PASS")
        self.assertNotIn("evidence", baseline["body"])
        self.assertEqual(len(baseline["body"]["tcb"]), 4)
        path = self.write_evidence()
        manifest = self.manifest(lean_equiv=self.attachment())
        record = self.record(manifest)
        self.assertEqual(manifest["assessment"]["result"], "PASS")
        self.assertIn("lean_equivalence_fixture",
                      manifest["assessment"]["reasons"])
        self.assertEqual(record["theorem"], THEOREM)
        self.assertEqual(record["module"], MODULE)
        self.assertEqual(record["path"], LEAN_REL)
        self.assertEqual(record["status"], "KERNEL_TYPECHECKED")
        self.assertEqual(record["proof_kind"], "fixture")
        self.assertEqual(record["required"], False)
        self.assertEqual(record["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"}))
        self.assertEqual(record["bundle"], {
            "path": "examples/prim_fifo_sync/evidence/lean/fixture.json",
            "sha256": signoff_mod.bytes_sha256(path.read_bytes())})
        self.assertEqual([image["sha256"] for image in record["images"]],
                         [self.cfg.netlist_sha256] * 2)
        tcb = manifest["body"]["tcb"]
        self.assertEqual(len(tcb), 5)
        self.assertEqual(tcb[-1]["id"], signoff_mod.LEAN_EQUIV_TCB_ID)
        for token in ("Yosys", "patch", "shim", "emitter P1-P9", "Lean kernel"):
            self.assertIn(token, tcb[-1]["description"])
        self.assertEqual(tcb[-1]["registered"],
                         [entry["id"] for entry in baseline["body"]["tcb"]])
        self.assertNotEqual(manifest["digest"], baseline["digest"])
        for key in ("pin_sha256", "inputs"):
            self.assertEqual(manifest["body"]["pins"][key],
                             baseline["body"]["pins"][key])
        self.assertEqual(manifest["body"]["tools"]["pins_sha256"],
                         baseline["body"]["tools"]["pins_sha256"])
        self.assertEqual(manifest["body"]["triage"], baseline["body"]["triage"])
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_required_pass_and_missing_fail(self):
        self.set_contract(lean_equivalence_required=True)
        missing = self.manifest()
        self.assertEqual(missing["assessment"]["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(missing["assessment"]), 1)
        self.assertIn("lean_equivalence_missing", missing["assessment"]["reasons"])
        self.write_fixture(missing)
        self.assertEqual(self.verify()["result"], "FAIL")
        self.write_evidence()
        good = self.manifest(lean_equiv=self.attachment())
        self.assertEqual(good["assessment"]["result"], "PASS")
        self.assertEqual(self.record(good)["required"], True)
        self.write_fixture(good)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_modified_lean_file_fails_verify(self):
        self.set_contract(lean_equivalence_required=True)
        self.write_evidence()
        manifest = self.manifest(lean_equiv=self.attachment())
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        path = self.root / LEAN_REL
        with path.open("a", encoding="utf-8") as handle:
            handle.write("\n-- tampered after the proof was signed\n")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:lean_equivalence_sha256_mismatch",
                      assessment["reasons"])

    def test_missing_theorem_is_rejected(self):
        self.write_evidence(theorem="no_such_theorem")
        with self.assertRaises(ConfigError):
            self.attachment()
        # A forged body with a recomputed digest cannot bless a theorem that
        # is no longer in the Lean file.
        self.write_evidence()
        manifest = self.manifest(lean_equiv=self.attachment())
        lean_path = self.root / LEAN_REL
        lean_path.write_text(
            lean_path.read_text(encoding="utf-8").replace(THEOREM, "renamedAway"),
            encoding="utf-8")
        document = json.loads(self.evidence.read_text(encoding="utf-8"))
        document["lean_sha256"] = signoff_mod.bytes_sha256(lean_path.read_bytes())
        self.evidence.write_text(json.dumps(document, indent=2) + "\n",
                                 encoding="utf-8")
        forged = copy.deepcopy(manifest)
        record = self.record(forged)
        record["sha256"] = signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"})
        forged["digest"] = signoff_mod.canonical_hash(forged["body"])
        forged["assessment"] = signoff_mod.evaluate_gate(forged["body"])
        self.write_fixture(forged)
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any("lean_equivalence" in reason
                            for reason in assessment["reasons"]),
                        assessment["reasons"])

    def test_unverified_proof_is_unresolved(self):
        self.set_contract(lean_equivalence_required=True)
        self.write_evidence(kernel_checked=False)
        manifest = self.manifest(lean_equiv=self.attachment())
        assessment = manifest["assessment"]
        self.assertEqual(assessment["result"], "UNRESOLVED")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 3)
        self.assertIn("lean_equivalence_unverified", assessment["reasons"])
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "UNRESOLVED")

    def test_forged_status_is_rejected_by_verify(self):
        self.set_contract(lean_equivalence_required=True)
        self.write_evidence(kernel_checked=False)
        manifest = self.manifest(lean_equiv=self.attachment())
        forged = copy.deepcopy(manifest)
        record = self.record(forged)
        record["status"] = "KERNEL_TYPECHECKED"
        record["sha256"] = signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"})
        forged["digest"] = signoff_mod.canonical_hash(forged["body"])
        forged["assessment"] = signoff_mod.evaluate_gate(forged["body"])
        self.assertEqual(forged["assessment"]["result"], "PASS")
        self.write_fixture(forged)
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:lean_equivalence_changed", assessment["reasons"])

    def test_independent_image_requirement_rejects_fixture(self):
        self.set_contract(lean_equivalence_required=True,
                          lean_equivalence_independent_image_required=True)
        self.write_evidence()
        manifest = self.manifest(lean_equiv=self.attachment())
        assessment = manifest["assessment"]
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 1)
        self.assertIn("lean_equivalence_independent_image_missing",
                      assessment["reasons"])
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "FAIL")

    def test_contract_binding_of_theorem_and_module(self):
        self.set_contract(lean_equivalence_required=True,
                          lean_equivalence_theorem=THEOREM,
                          lean_equivalence_module=MODULE)
        self.write_evidence()
        manifest = self.manifest(lean_equiv=self.attachment())
        self.assertEqual(manifest["assessment"]["result"], "PASS")
        self.set_contract(lean_equivalence_required=True,
                          lean_equivalence_theorem="another_theorem",
                          lean_equivalence_module=MODULE)
        with self.assertRaises(ConfigError):
            self.manifest(lean_equiv=self.attachment())

    def test_cli_json_and_exit_contract(self):
        parser = cli_mod.build_parser()
        args = parser.parse_args(["signoff", "design.toml",
                                  "--lean-equiv", "fixture.json"])
        self.assertEqual(args.lean_equiv, "fixture.json")
        self.assertIsNone(parser.parse_args(["signoff", "design.toml"]).lean_equiv)
        raw = (signoff_mod.canonical(self.report) + "\n").encode("utf-8")

        def run(*extra: str) -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with patch.object(sys, "stdin", io.TextIOWrapper(io.BytesIO(raw))), \
                 patch.object(cli_mod, "_atomic_write"), \
                 patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.main(["signoff", str(self.design), "--from", "-",
                                     "--gate", "--json", *extra])
            return code, out.getvalue(), err.getvalue()

        self.write_evidence()
        code, out, err = run("--lean-equiv", str(self.evidence))
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)  # exactly one JSON object
        self.assertEqual(payload["kind"], "rtllink.signoff")
        self.assertEqual(self.record(payload)["status"], "KERNEL_TYPECHECKED")

        self.set_contract(lean_equivalence_required=True)
        self.clear()
        code, out, err = run()  # required without evidence
        self.assertEqual((code, err), (1, ""))
        self.assertEqual(json.loads(out)["assessment"]["result"], "FAIL")

        self.write_evidence(kernel_checked=False)
        self.clear()
        code, out, err = run("--lean-equiv", str(self.evidence))
        self.assertEqual((code, err), (3, ""))
        self.assertEqual(json.loads(out)["assessment"]["result"], "UNRESOLVED")

        bad = self.tmp / "bad.json"
        bad.write_text("{}", encoding="utf-8")
        self.clear()
        code, out, err = run("--lean-equiv", str(bad))
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("lean equivalence", err)

        self.write_evidence(kernel_checked=True)
        self.clear()
        good = self.manifest(lean_equiv=self.attachment())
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
        path = self.root / LEAN_REL
        with path.open("a", encoding="utf-8") as handle:
            handle.write("\n-- cli tamper\n")
        self.commit_all()
        self.clear()
        code, out, err = verify_cli()
        self.assertEqual(code, 2)
        self.assertIn("config:lean_equivalence_sha256_mismatch",
                      json.loads(out)["assessment"]["reasons"])


if __name__ == "__main__":
    unittest.main()
