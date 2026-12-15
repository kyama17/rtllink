"""issue #58: direct single-clock / two-valued SVA-to-Lean proof evidence.

Fixtures only: no Lean is executed and no checked-in example is modified.  The
Lean file is ``lean/RTLLink/Spec/SvaLeanFixture.lean``, emitted by
``signoff.emit_sva_lean`` from the emitter's own ``PORT_ATOMS`` signal map.
These tests never claim a real RTL assertion has been proved.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_sva_lean -v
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
from rtllink import emit_lean                   # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from rtllink.config import ConfigError           # noqa: E402

LEAN_REL = "lean/RTLLink/Spec/SvaLeanFixture.lean"
MODULE = "RTLLink.Spec.SvaLeanFixture"
PROPERTIES = ["req_i |-> ready_i", "req_i |-> ##1 ready_i", "!req_i || ready_i"]
THEOREM = "sva_req_imply_ready_delay1_witness"
WITNESS_PROPERTY = "req_i |-> ##1 ready_i"
EVIDENCE_REL = "examples/prim_fifo_sync/evidence/sva_lean/fixture.json"
WITNESS_REL = "examples/prim_fifo_sync/evidence/sva_lean/witness.json"
SVA_LOG_REL = "examples/prim_fifo_sync/evidence/sva/sby_d2_w8/sby.log"
SVA_EVIDENCE_REL = "examples/prim_fifo_sync/evidence/sva/sby_d2_w8/sva.json"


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
    """A committed mini-checkout with one example and the SVA fixture module."""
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


class SvaLeanEvidenceTests(unittest.TestCase):
    """#58: witness-present PASS, witness-missing/vacuous UNRESOLVED, tamper FAIL."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-sva-lean-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_root(self.tmp)
        self.example = self.root / "examples" / "prim_fifo_sync"
        self.design = self.example / "design.toml"
        self.contract_file = self.example / "contract.json"
        self.cfg = cli_mod._load(str(self.design))
        self.report = example_report(self.cfg)
        self.evidence = self.root / EVIDENCE_REL
        self.witness = self.root / WITNESS_REL
        self.evidence.parent.mkdir(parents=True, exist_ok=True)
        self.clear()
        self.write_witness()

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def commit_all(self):
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "sva lean fixture")

    def set_contract(self, **changes):
        contract = json.loads(self.contract_file.read_text(encoding="utf-8"))
        contract["signoff"].update(changes)
        self.contract_file.write_text(
            json.dumps(contract, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        self.commit_all()
        self.clear()

    def write_witness(self, **overrides) -> Path:
        document = {
            "schema_version": 1,
            "kind": signoff_mod.SVA_LEAN_WITNESS_KIND,
            "property": WITNESS_PROPERTY,
            "antecedent": "req_i",
            "cycle": 0,
            "reached": True,
            "frames": [
                {"cycle": 0, "signals": {"req_i": True, "ready_i": False}},
                {"cycle": 1, "signals": {"req_i": False, "ready_i": True}},
            ],
        }
        document.update(overrides)
        self.witness.write_text(
            json.dumps(document, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        return self.witness

    def write_evidence(self, **overrides) -> Path:
        lowered = signoff_mod.emit_sva_lean(PROPERTIES)
        document = {
            "schema_version": 1,
            "kind": signoff_mod.SVA_LEAN_KIND,
            "design": self.cfg.name,
            "top": self.cfg.top,
            "theorem": THEOREM,
            "theorems": [item["theorem"] for item in lowered["properties"]],
            "module": MODULE,
            "lean_sha256": signoff_mod.bytes_sha256(
                (self.root / LEAN_REL).read_bytes()),
            "properties": list(PROPERTIES),
            "signal_map": lowered["signal_map"],
            "subset": lowered["subset"],
            "operators": lowered["operators"],
            "witness": {
                "path": WITNESS_REL,
                "sha256": signoff_mod.bytes_sha256(self.witness.read_bytes()),
            },
            "proof_kind": "fixture",
            "kernel_checked": True,
            "non_claims": [
                "fixture: emitter signal map on a synthetic frame trace",
                "no real RTL assertion, multiple clock, X value or $past claim",
            ],
        }
        document.update(overrides)
        self.evidence.write_text(
            json.dumps(document, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        return self.evidence

    def attachment(self) -> dict:
        return signoff_mod.load_sva_lean(self.evidence, self.cfg, self.root)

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
        return manifest["body"]["evidence"]["sva_lean"]

    def test_lowering_uses_emitter_signal_map_and_matches_fixture(self):
        lowered = signoff_mod.emit_sva_lean(PROPERTIES)
        self.assertEqual(lowered["signal_map"],
                         {"req_i": "req", "ready_i": "ready"})
        self.assertEqual(lowered["signal_map"]["req_i"],
                         emit_lean.PORT_ATOMS["req_i"])
        self.assertEqual(lowered["signal_map"]["ready_i"],
                         emit_lean.PORT_ATOMS["ready_i"])
        self.assertEqual(lowered["lean"], (ROOT / LEAN_REL).read_text(encoding="utf-8"))
        self.assertEqual(lowered["subset"]["single_clock"], True)
        self.assertEqual(lowered["subset"]["two_valued"], True)
        self.assertEqual(lowered["subset"]["past_operator"], False)
        self.assertIn(THEOREM, [item["theorem"] for item in lowered["properties"]])
        with self.assertRaises(ConfigError):
            signoff_mod.emit_sva_lean(["clk_i |-> ready_i"])  # clock is not a bit
        with self.assertRaises(ConfigError):
            signoff_mod.emit_sva_lean(["$past(req_i) |-> ready_i"])

    def test_fixture_evidence_is_bound_additive_and_visible(self):
        baseline = self.manifest()
        self.assertEqual(baseline["assessment"]["result"], "PASS")
        self.assertNotIn("evidence", baseline["body"])
        self.assertEqual(len(baseline["body"]["tcb"]), 4)
        self.write_evidence()
        good = self.manifest(sva_lean=self.attachment())
        self.assertEqual(good["assessment"]["result"], "PASS")
        self.assertIn("sva_lean_fixture", good["assessment"]["reasons"])
        record = self.record(good)
        self.assertEqual(record["required"], False)
        self.assertEqual(record["status"], "KERNEL_TYPECHECKED")
        self.assertEqual(record["theorem"], THEOREM)
        self.assertEqual(record["signal_map"],
                         {"req_i": "req", "ready_i": "ready"})
        self.assertEqual(record["witness"]["reached"], True)
        self.assertEqual(record["witness"]["cycle"], 0)
        self.assertEqual(record["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"}))
        self.assertEqual(record["bundle"], {
            "path": EVIDENCE_REL,
            "sha256": signoff_mod.bytes_sha256(self.evidence.read_bytes())})
        self.assertEqual(len(good["body"]["tcb"]), 5)
        self.assertIn(signoff_mod.SVA_LEAN_TCB_ID,
                      [entry["id"] for entry in good["body"]["tcb"]])
        self.assertNotEqual(baseline["digest"], good["digest"])
        self.assertEqual(baseline["body"]["pins"], good["body"]["pins"])
        self.assertEqual(baseline["body"]["triage"], good["body"]["triage"])
        self.write_fixture(good)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_required_pass_missing_and_unverified(self):
        self.set_contract(sva_lean_required=True)
        missing = self.manifest()
        self.assertEqual(missing["assessment"]["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(missing["assessment"]), 1)
        self.assertIn("sva_lean_missing", missing["assessment"]["reasons"])
        self.write_fixture(missing)
        self.assertEqual(self.verify()["result"], "FAIL")

        self.write_evidence()
        good = self.manifest(sva_lean=self.attachment())
        self.assertEqual(good["assessment"]["result"], "PASS")
        self.assertEqual(signoff_mod.assessment_exit(good["assessment"]), 0)
        self.write_fixture(good)
        self.assertEqual(self.verify()["result"], "PASS")

        self.write_evidence(kernel_checked=False)
        unverified = self.manifest(sva_lean=self.attachment())
        self.assertEqual(unverified["assessment"]["result"], "UNRESOLVED")
        self.assertEqual(signoff_mod.assessment_exit(unverified["assessment"]), 3)
        self.assertIn("sva_lean_unverified", unverified["assessment"]["reasons"])
        self.write_fixture(unverified)
        self.assertEqual(self.verify()["result"], "UNRESOLVED")

    def test_witness_missing_and_vacuous_are_unresolved(self):
        self.set_contract(sva_lean_required=True)
        self.write_evidence(witness=None)
        missing = self.manifest(sva_lean=self.attachment())
        self.assertEqual(missing["assessment"]["result"], "UNRESOLVED")
        self.assertEqual(signoff_mod.assessment_exit(missing["assessment"]), 3)
        self.assertIn("sva_lean_witness_missing", missing["assessment"]["reasons"])
        self.write_fixture(missing)
        self.assertEqual(self.verify()["result"], "UNRESOLVED")

        self.write_witness(reached=False, frames=[
            {"cycle": 0, "signals": {"req_i": False, "ready_i": False}},
            {"cycle": 1, "signals": {"req_i": False, "ready_i": True}},
        ])
        self.write_evidence()
        vacuous = self.manifest(sva_lean=self.attachment())
        self.assertEqual(vacuous["assessment"]["result"], "UNRESOLVED")
        self.assertEqual(signoff_mod.assessment_exit(vacuous["assessment"]), 3)
        self.assertIn("sva_lean_vacuous", vacuous["assessment"]["reasons"])
        self.write_fixture(vacuous)
        self.assertEqual(self.verify()["result"], "UNRESOLVED")

    def test_modified_proof_and_witness_fail_verify(self):
        self.set_contract(sva_lean_required=True)
        self.write_evidence()
        manifest = self.manifest(sva_lean=self.attachment())
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        with (self.root / LEAN_REL).open("a", encoding="utf-8") as handle:
            handle.write("\n-- tampered after the proof was signed\n")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:sva_lean_sha256_mismatch", assessment["reasons"])

        # Restore the proof, then tamper only the witness bytes.
        git(self.root, "checkout", "--", LEAN_REL)
        self.clear()
        with self.witness.open("a", encoding="utf-8") as handle:
            handle.write("\n")
        self.commit_all()
        self.write_evidence()
        manifest = self.manifest(sva_lean=self.attachment())
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        with self.witness.open("a", encoding="utf-8") as handle:
            handle.write("\n-- tampered witness\n")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any("sva_lean_witness" in reason
                            for reason in assessment["reasons"]),
                        assessment["reasons"])

    def test_wrong_signal_map_subset_or_theorem_is_a_config_error(self):
        self.write_evidence()
        with self.assertRaises(ConfigError):
            signoff_mod.load_sva_lean(
                self.write_evidence(signal_map={"req_i": "other"}),
                self.cfg, self.root)
        with self.assertRaises(ConfigError):
            signoff_mod.load_sva_lean(
                self.write_evidence(subset={"single_clock": False}),
                self.cfg, self.root)
        with self.assertRaises(ConfigError):
            signoff_mod.load_sva_lean(
                self.write_evidence(properties=["$past(req_i) |-> ready_i"]),
                self.cfg, self.root)
        with self.assertRaises(ConfigError):
            signoff_mod.load_sva_lean(
                self.write_evidence(theorem="no_such_theorem",
                                    theorems=["no_such_theorem"]),
                self.cfg, self.root)

    def test_contract_bindings_and_forged_record(self):
        self.set_contract(sva_lean_required=True, sva_lean_theorem=THEOREM,
                          sva_lean_module=MODULE)
        self.write_evidence()
        good = self.manifest(sva_lean=self.attachment())
        self.assertEqual(good["assessment"]["result"], "PASS")
        self.set_contract(sva_lean_required=True,
                          sva_lean_theorem="another_theorem")
        with self.assertRaises(ConfigError):
            self.manifest(sva_lean=self.attachment())

        self.set_contract(sva_lean_required=True, sva_lean_theorem=THEOREM)
        # Forge a witness into a body whose evidence bundle has none: the
        # digest and assessment can be recomputed, but verify re-projects the
        # bundle and must reject the fabricated witness.
        self.write_evidence(witness=None)
        manifest = self.manifest(sva_lean=self.attachment())
        forged = copy.deepcopy(manifest)
        record = self.record(forged)
        record["witness"] = {
            "path": WITNESS_REL,
            "sha256": signoff_mod.bytes_sha256(self.witness.read_bytes()),
            "property": WITNESS_PROPERTY,
            "antecedent": "req_i", "consequent": "ready_i", "delay": 1,
            "cycle": 0, "reached": True, "frames": [],
        }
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
        self.assertTrue(any("sva_lean" in reason
                            for reason in assessment["reasons"]),
                        assessment["reasons"])

    def test_external_sva_evidence_coexists(self):
        """#59 external evidence and #58 direct proof are independent fields."""
        self.set_contract(sva_lean_required=True, sva_evidence_required=True)
        log = self.root / SVA_LOG_REL
        log.parent.mkdir(parents=True, exist_ok=True)
        log.write_text("[sby] engine=smtbmc\n[sby] DONE\n", encoding="utf-8")
        external = self.root / SVA_EVIDENCE_REL
        external.write_text(json.dumps({
            "schema_version": 1, "kind": signoff_mod.SVA_EVIDENCE_KIND,
            "design": self.cfg.name, "top": self.cfg.top,
            "tool": "sby", "version": "1.1", "command": "sby -f x.sby",
            "result": "PASS", "generated_at": "2026-12-09T00:00:00Z",
            "log": "sby.log",
        }, indent=2) + "\n", encoding="utf-8")
        self.write_evidence()
        manifest = self.manifest(sva_evidence=external,
                                 sva_lean=self.attachment())
        self.assertEqual(manifest["assessment"]["result"], "PASS")
        coverage_sva = manifest["body"]["coverage"]["sva"]
        self.assertEqual(coverage_sva["status"], "EXTERNAL_EVIDENCE")
        self.assertEqual(coverage_sva["evidence"]["status"], "PASS")
        self.assertEqual(self.record(manifest)["status"], "KERNEL_TYPECHECKED")
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_cli_json_and_exit_contract(self):
        parser = cli_mod.build_parser()
        args = parser.parse_args(["signoff", "design.toml", "--sva-lean", "fixture.json"])
        self.assertEqual(args.sva_lean, "fixture.json")
        self.assertIsNone(parser.parse_args(["signoff", "design.toml"]).sva_lean)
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
        code, out, err = run("--sva-lean", str(self.evidence))
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)  # exactly one JSON object
        self.assertEqual(payload["kind"], "rtllink.signoff")
        self.assertEqual(self.record(payload)["status"], "KERNEL_TYPECHECKED")

        self.set_contract(sva_lean_required=True)
        self.clear()
        code, out, err = run()
        self.assertEqual((code, err), (1, ""))
        self.assertEqual(json.loads(out)["assessment"]["result"], "FAIL")

        self.write_evidence(witness=None)
        self.clear()
        code, out, err = run("--sva-lean", str(self.evidence))
        self.assertEqual((code, err), (3, ""))
        self.assertEqual(json.loads(out)["assessment"]["result"], "UNRESOLVED")

        bad = self.tmp / "bad.json"
        bad.write_text("{}", encoding="utf-8")
        self.clear()
        code, out, err = run("--sva-lean", str(bad))
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("sva lean", err)

        self.write_evidence()
        good = self.manifest(sva_lean=self.attachment())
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
        with (self.root / LEAN_REL).open("a", encoding="utf-8") as handle:
            handle.write("\n-- cli tamper\n")
        self.commit_all()
        self.clear()
        code, out, err = verify_cli()
        self.assertEqual(code, 2)
        self.assertIn("config:sva_lean_sha256_mismatch",
                      json.loads(out)["assessment"]["reasons"])


if __name__ == "__main__":
    unittest.main()
