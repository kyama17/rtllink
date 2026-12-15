"""epic #14 PR-S1: deterministic sign-off manifest, gate truth table, verification.

No Lean is executed: reports are fixtures built from ``report.StepResult``.
Run with:  PYTHONPATH=cli python3 -m unittest tests.test_signoff -v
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
from contextlib import redirect_stderr
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod              # noqa: E402
from rtllink import equivalence as equivalence_mod  # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from rtllink.config import ConfigError           # noqa: E402
from tests.test_version import EXPECTED as RTLLINK_VERSION  # noqa: E402

# Drift fixtures derive a different version from the shared pin, so releases
# only need to update tests.test_version.EXPECTED.
def bump_patch(version: str) -> str:
    stem, _, patch = version.rpartition(".")
    return f"{stem}.{int(patch) + 1}" if patch.isdigit() else f"{version}.1"


DRIFT_VERSION = bump_patch(RTLLINK_VERSION)

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
DESIGN = EXAMPLE / "design.toml"
IMAGE_SHA = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"


def load_cfg():
    return cli_mod._load(DESIGN)


def fixture_steps(cfg, *, audit_status=report_mod.PASS, killed=5, unknown=0,
                  capped=False, vacuity_ok=True, custom_axioms=(), native=False,
                  crosscheck_ran=True, skip_all=False):
    """Five check steps; every deviation from PASS is explicit."""
    detail = {
        "vacuity_status": "OK" if vacuity_ok else "FAIL",
        "vacuity_ok": vacuity_ok,
        "mutants_killed": killed,
        "mutants_total": 5,
        "mutants_evaluated": killed + (5 - killed - unknown),
        "mutants_unknown": unknown,
        # The bundled prim_fifo_sync contract declares two independent mutants;
        # keep them in the fixture even when one mutant is UNKNOWN.
        "mutants": [
            {"file": name, "killed": index < killed,
             "status": "fail" if index < killed else "ok"}
            for index, name in enumerate(
                [f"mutant_{i}.lean" for i in range(3 - unknown)]
                + ["indep_count_mod_depth.lean", "indep_write_head.lean"])
        ],
        "axioms": {
            "ok": not custom_axioms and not native,
            "custom_axioms": list(custom_axioms),
            "native_decide": native,
            "bv_decide": False,
            "bv_decide_allowed": False,
        },
    }
    if capped:
        detail["mutants_capped"] = True
    audit_status = audit_status if audit_status in report_mod.UNRESOLVED else \
        report_mod.PASS if audit_status == report_mod.PASS else report_mod.FAIL
    if audit_status in report_mod.UNRESOLVED:
        detail["vacuity_status"] = audit_status
        detail["vacuity_ok"] = None
    if audit_status == report_mod.FAIL and vacuity_ok:
        detail["vacuity_status"] = "FAIL"
        detail["vacuity_ok"] = False
    return [
        report_mod.StepResult("inventory", report_mod.SKIP if skip_all else report_mod.PASS,
                              detail={"sha256": cfg.netlist_sha256, "cells": 49}),
        report_mod.StepResult("gen", report_mod.SKIP if skip_all else report_mod.PASS,
                              detail={"sha256": cfg.netlist_sha256, "checks": 128}),
        report_mod.StepResult("crosscheck",
                              report_mod.SKIP if skip_all else report_mod.PASS,
                              detail={"pass": not skip_all and crosscheck_ran,
                                      "checks": 0 if skip_all else 3884,
                                      "ran": crosscheck_ran and not skip_all}),
        report_mod.StepResult("audit", report_mod.SKIP if skip_all else audit_status,
                              detail={} if skip_all else detail),
        report_mod.StepResult("xcheck", report_mod.SKIP, detail={}),
    ]


def fixture_report(cfg, **kwargs) -> dict:
    steps = fixture_steps(cfg, **kwargs)
    report = report_mod.build_report(cfg, steps)
    # build_report's exit_code follows the steps; keep fixture and report_ref
    # consistent with the audit's tri-state without running Lean.
    if kwargs.get("audit_status") in report_mod.UNRESOLVED:
        report["exit_code"] = 3
        report["summary"][kwargs["audit_status"]] = 1
    return report


def default_lean_equiv(cfg):
    """Attach the real #145 evidence for the real prim_fifo_sync contract.

    Fixture sandboxes strip the #145 gate declarations, so this is a no-op
    there; it keeps legacy #47/#51/#53/#59 fixture tests focused on their own
    features after prim_fifo_sync graduated to a required independent-image
    evidence gate.
    """
    contract = signoff_mod.load_contract(cfg)
    gates = signoff_mod.project_gates(cfg, contract)
    if not gates.get("lean_equivalence_required"):
        return None
    evidence = cfg.example_dir / "evidence" / "lean" / "independent.json"
    if not evidence.is_file():
        return None
    return signoff_mod.load_lean_equivalence(
        evidence, cfg, cfg.root, contract=contract)


def manifest_for(cfg, report, **kwargs):
    if "lean_equiv" not in kwargs:
        kwargs["lean_equiv"] = default_lean_equiv(cfg)
    raw = signoff_mod.canonical(report).encode("utf-8")
    return signoff_mod.build_manifest(
        cfg, report, report_sha256=signoff_mod.bytes_sha256(raw), **kwargs)


def fixture_dir(tmp: Path, manifest: dict, report: dict, cfg=None) -> Path:
    """A standalone example dir: manifest, report and design.toml siblings."""
    tmp.mkdir(parents=True, exist_ok=True)
    (tmp / "design.toml").write_text(DESIGN.read_text(encoding="utf-8"), encoding="utf-8")
    (tmp / "report.json").write_text(
        signoff_mod.canonical(report), encoding="utf-8")
    (tmp / "signoff.json").write_text(
        json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return tmp


def git(root: Path, *args: str) -> str:
    proc = subprocess.run(["git", *args], cwd=str(root), capture_output=True,
                          text=True)
    if proc.returncode != 0:
        raise AssertionError(f"git {args} failed: {(proc.stderr or proc.stdout).strip()}")
    return proc.stdout.strip()


def _strip_prim_fifo_lean_gate(root: Path, example: str = "prim_fifo_sync") -> None:
    contract_path = root / "examples" / example / "contract.json"
    if not contract_path.is_file():
        return
    contract = json.loads(contract_path.read_text(encoding="utf-8"))
    for key in list(contract.get("signoff", {})):
        if key.startswith("lean_equivalence_"):
            del contract["signoff"][key]
    contract_path.write_text(json.dumps(contract, indent=2) + "\n",
                             encoding="utf-8")


def make_git_root(tmp: Path) -> Path:
    """A committed mini-checkout with real RTL / patch / build scripts."""
    root = tmp / "root"
    root.mkdir(parents=True)
    for name in ("lean-toolchain", "pyproject.toml", "lake-manifest.json",
                 "lakefile.toml"):
        shutil.copy2(ROOT / name, root / name)
    # Issue #51: the third version declaration is part of the toolchain pin.
    init_src = ROOT / "cli" / "rtllink" / "__init__.py"
    init_dst = root / "cli" / "rtllink" / "__init__.py"
    init_dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(init_src, init_dst)
    for rel in ("examples/prim_fifo_sync", "external", "scripts",
                "lean/RTLLink/Spec/PrimFifoLink.lean"):
        source = ROOT / rel
        target = root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if source.is_dir():
            shutil.copytree(source, target)
        else:
            shutil.copy2(source, target)
    _strip_prim_fifo_lean_gate(root)
    git(root, "init", "-q")
    git(root, "add", "-A")
    git(root, "-c", "user.email=test@example.invalid", "-c", "user.name=test",
        "commit", "-qm", "fixture")
    return root


def make_example_git_root(tmp: Path, name: str,
                          extra: tuple[str, ...] = ()) -> Path:
    """A committed mini-checkout for one bundled example (issue #53)."""
    root = tmp / "root"
    root.mkdir(parents=True)
    for filename in ("lean-toolchain", "pyproject.toml", "lake-manifest.json",
                     "lakefile.toml"):
        shutil.copy2(ROOT / filename, root / filename)
    init_dst = root / "cli" / "rtllink" / "__init__.py"
    init_dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(ROOT / "cli" / "rtllink" / "__init__.py", init_dst)
    for rel in (f"examples/{name}", "external", "scripts", *extra):
        source, target = ROOT / rel, root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if source.is_dir():
            shutil.copytree(source, target)
        else:
            shutil.copy2(source, target)
    _strip_prim_fifo_lean_gate(root, name)
    git(root, "init", "-q")
    git(root, "add", "-A")
    git(root, "-c", "user.email=test@example.invalid", "-c", "user.name=test",
        "commit", "-qm", "fixture")
    return root


class DeterminismTests(unittest.TestCase):
    def test_digest_is_canonical_body_and_stable(self):
        cfg = load_cfg()
        report = fixture_report(cfg)
        first = manifest_for(cfg, report)
        second = manifest_for(cfg, report)
        # generated_at is metadata: changing it must not move the digest.
        first["generated_at"] = "2000-01-01T00:00:00+00:00"
        second["generated_at"] = "2099-01-01T00:00:00+00:00"
        self.assertEqual(first["body"], second["body"])
        self.assertEqual(first["digest"], second["digest"])
        self.assertEqual(first["digest"], signoff_mod.canonical_hash(first["body"]))
        self.assertEqual(first["schema_version"], 1)
        self.assertEqual(first["kind"], "rtllink.signoff")
        # The manifest clock is metadata.  Issue #59 adds a *recorded* time
        # under coverage.sva.evidence, but it comes from the external result
        # file, never from build_manifest(); without evidence it stays null.
        self.assertNotIn("generated_at", signoff_mod.canonical(
            {key: value for key, value in first["body"].items()
             if key != "coverage"}))
        self.assertIsNone(
            first["body"]["coverage"]["sva"]["evidence"]["generated_at"])
        self.assertNotIn("assessment", signoff_mod.canonical(first["body"]))

    def test_detail_hash_excludes_time_and_message(self):
        step = {"name": "audit", "status": "PASS",
                "message": "audit PASS at 12:00", "elapsed_s": 1.5,
                "detail": {"vacuity_ok": True, "mutants_killed": 5,
                           "message": "ran in /some/path", "wall_s": 9,
                           "timestamp": "2026-12-07T00:00:00"}}
        other = copy.deepcopy(step)
        other["message"] = "audit PASS at 01:00"
        other["elapsed_s"] = 99.0
        other["detail"].update(message="different", wall_s=0, timestamp="1999")
        self.assertEqual(signoff_mod.detail_hash(step),
                         signoff_mod.detail_hash(other))

    def test_sabotage_changes_digest_and_assessment(self):
        cfg = load_cfg()
        killed = manifest_for(cfg, fixture_report(cfg, killed=5))
        sabotaged = manifest_for(cfg, fixture_report(cfg, killed=4))
        self.assertNotEqual(killed["digest"], sabotaged["digest"])
        self.assertEqual(killed["assessment"]["result"], "PASS")
        self.assertEqual(sabotaged["assessment"]["result"], "FAIL")
        self.assertIn("mutants_survived", sabotaged["assessment"]["reasons"])


class VerifyTests(unittest.TestCase):
    def setUp(self):
        self.cfg = load_cfg()
        self.report = fixture_report(self.cfg)
        self.manifest = manifest_for(self.cfg, self.report)
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-signoff-"))
        self.dir = fixture_dir(self.tmp, self.manifest, self.report)
        self.patcher = patch.object(signoff_mod, "load_config", return_value=self.cfg)
        self.patcher.start()
        self.addCleanup(self.patcher.stop)

    def verify(self):
        return signoff_mod.verify(self.dir / "signoff.json")

    def test_valid_manifest_verifies(self):
        assessment = self.verify()
        self.assertEqual(assessment, self.manifest["assessment"])
        self.assertEqual(signoff_mod.assessment_exit(assessment), 0)

    def test_tampered_body_is_detected(self):
        tampered = copy.deepcopy(self.manifest)
        tampered["body"]["pins"]["netlist"]["sha256"] = "0" * 64
        (self.dir / "signoff.json").write_text(
            json.dumps(tampered, indent=2), encoding="utf-8")
        assessment = self.verify()
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:digest_mismatch", assessment["reasons"])

    def test_tampered_theorem_and_non_claims_are_detected(self):
        for field, recompute in (("proofs", True), ("non_claims", True),
                                 ("tools", False)):
            with self.subTest(field=field):
                tampered = copy.deepcopy(self.manifest)
                if field == "proofs":
                    tampered["body"]["proofs"]["proved"][0]["name"] = "fake_theorem"
                elif field == "non_claims":
                    tampered["body"]["non_claims"].pop()
                else:
                    tampered["body"]["tools"]["rtllink"]["version"] = "9.9.9"
                if recompute:
                    tampered["digest"] = signoff_mod.canonical_hash(tampered["body"])
                (self.dir / "signoff.json").write_text(
                    json.dumps(tampered, indent=2), encoding="utf-8")
                assessment = self.verify()
                self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
                self.assertTrue(any(r.startswith("config:") for r in
                                    assessment["reasons"]), assessment["reasons"])

    def test_report_ref_hash_mismatch(self):
        (self.dir / "report.json").write_text('{"exit_code": 0}\n', encoding="utf-8")
        assessment = self.verify()
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:report_ref_mismatch", assessment["reasons"])

    def test_assessment_tamper_is_detected(self):
        tampered = copy.deepcopy(self.manifest)
        tampered["assessment"]["result"] = "FAIL"
        (self.dir / "signoff.json").write_text(
            json.dumps(tampered, indent=2), encoding="utf-8")
        assessment = self.verify()
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:assessment_mismatch", assessment["reasons"])

    def test_stale_report_detected_in_verify(self):
        stale_cfg = replace(self.cfg, params={**self.cfg.params, "Width": 16})
        with patch.object(signoff_mod, "load_config", return_value=stale_cfg):
            assessment = self.verify()
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:stale_report:design_mismatch", assessment["reasons"])

    def stdin_manifest(self):
        """A manifest built from `--from -`: no on-disk report is required."""
        raw = (signoff_mod.canonical(self.report) + "\n").encode("utf-8")
        return signoff_mod.build_manifest(
            self.cfg, self.report, report_sha256=signoff_mod.bytes_sha256(raw),
            report_path="<stdin>", report_source="stdin",
            report_inline=raw.decode("utf-8"),
            lean_equiv=default_lean_equiv(self.cfg))

    def test_stdin_manifest_verifies_without_report_file(self):
        manifest = self.stdin_manifest()
        ref = manifest["body"]["report_ref"]
        self.assertEqual(ref["source"], "stdin")
        self.assertEqual(ref["path"], "<stdin>")
        self.assertEqual(ref["sha256"],
                         signoff_mod.bytes_sha256(ref["inline"].encode("utf-8")))
        self.assertEqual(ref["inline"],
                         signoff_mod.canonical_report(self.report))
        self.assertIn("report_source:stdin", manifest["assessment"]["reasons"])
        directory = fixture_dir(self.tmp / "stdin", manifest, self.report)
        (directory / "report.json").unlink()
        assessment = signoff_mod.verify(directory / "signoff.json")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 0)
        self.assertEqual(assessment, manifest["assessment"])

    def test_stdin_inline_tamper_is_detected(self):
        for field, reason in (("inline", "report_ref_inline_nondeterministic"),
                              ("sha256", "report_ref_mismatch")):
            with self.subTest(field=field):
                tampered = copy.deepcopy(self.stdin_manifest())
                if field == "inline":
                    tampered["body"]["report_ref"]["inline"] += " "
                else:
                    tampered["body"]["report_ref"]["sha256"] = "0" * 64
                tampered["digest"] = signoff_mod.canonical_hash(tampered["body"])
                directory = fixture_dir(self.tmp / f"tamper-{field}", tampered,
                                        self.report)
                (directory / "report.json").unlink()
                assessment = signoff_mod.verify(directory / "signoff.json")
                self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
                self.assertIn("config:" + reason, assessment["reasons"])

    def test_stdin_digest_is_stable_across_timestamps(self):
        """The pipe carries a projection, not raw stdout with timestamps."""
        first = fixture_report(self.cfg)
        second = copy.deepcopy(first)
        second["timestamp"] = "2099-01-01T00:00:00+00:00"
        second["steps"][0]["elapsed_s"] = 99.0
        second["steps"][0]["message"] = "different timing and path"
        built = []
        for report in (first, second):
            built.append(signoff_mod.build_manifest(
                self.cfg, report, report_sha256="0" * 64,
                report_path="<stdin>", report_source="stdin",
                report_inline=signoff_mod.canonical(report),
                lean_equiv=default_lean_equiv(self.cfg)))
        self.assertEqual(built[0]["digest"], built[1]["digest"])
        self.assertEqual(built[0]["body"]["report_ref"],
                         built[1]["body"]["report_ref"])
        self.assertNotIn("timestamp", built[0]["body"]["report_ref"]["inline"])

    def test_legacy_manifest_without_source_uses_sibling_report(self):
        legacy = copy.deepcopy(self.manifest)
        del legacy["body"]["report_ref"]["source"]
        legacy["digest"] = signoff_mod.canonical_hash(legacy["body"])
        directory = fixture_dir(self.tmp / "legacy", legacy, self.report)
        assessment = signoff_mod.verify(directory / "signoff.json")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 0)

    def test_pre47_dirty_true_manifest_is_not_failed_by_source_dirty(self):
        """Old `dirty=true` counted generated artifacts; it is not a verdict."""
        legacy = copy.deepcopy(self.manifest)
        del legacy["body"]["pins"]["inputs"]
        legacy["body"]["tools"]["rtllink"]["dirty"] = True
        legacy["digest"] = signoff_mod.canonical_hash(legacy["body"])
        legacy["assessment"] = signoff_mod.evaluate_gate(legacy["body"])
        directory = fixture_dir(self.tmp / "legacy-dirty", legacy, self.report)
        assessment = signoff_mod.verify(directory / "signoff.json")
        self.assertEqual(assessment, legacy["assessment"])
        self.assertEqual(signoff_mod.assessment_exit(assessment), 0)
        self.assertNotIn("config:source_dirty", assessment["reasons"])


class GateTruthTableTests(unittest.TestCase):
    def setUp(self):
        self.cfg = load_cfg()

    def gate(self, **kwargs):
        manifest = manifest_for(self.cfg, fixture_report(self.cfg, **kwargs))
        assessment = signoff_mod.evaluate_gate(manifest["body"])
        return assessment, signoff_mod.assessment_exit(assessment)

    def test_pass(self):
        assessment, code = self.gate()
        self.assertEqual((code, assessment["result"]), (0, "PASS"))
        self.assertEqual(assessment["reasons"], [])

    def test_all_skip_is_rejected(self):
        assessment, code = self.gate(skip_all=True)
        self.assertEqual((code, assessment["result"]), (1, "FAIL"))
        for step in signoff_mod.DEFAULT_REQUIRED_STEPS:
            self.assertIn(f"required_step_missing:{step}", assessment["reasons"])

    def test_crosscheck_not_run_is_rejected(self):
        assessment, code = self.gate(crosscheck_ran=False)
        self.assertEqual((code, assessment["result"]), (1, "FAIL"))
        self.assertIn("required_step_missing:crosscheck", assessment["reasons"])
        self.assertIn("crosscheck_excluded", assessment["reasons"])

    def test_timeout_and_unknown_are_unresolved(self):
        for status in report_mod.UNRESOLVED:
            with self.subTest(status=status):
                assessment, code = self.gate(audit_status=status)
                self.assertEqual((code, assessment["result"]), (3, "UNRESOLVED"))
                self.assertIn(f"unresolved_step:audit", assessment["reasons"])
                self.assertNotEqual(assessment["result"], "PASS")

    def test_mutant_failures(self):
        cases = {
            "survived": (dict(killed=4), "mutants_survived"),
            "unknown": (dict(killed=4, unknown=1), "mutants_unknown"),
            "capped": (dict(capped=True), "mutants_capped"),
        }
        for label, (kwargs, reason) in cases.items():
            with self.subTest(case=label):
                assessment, code = self.gate(**kwargs)
                self.assertIn(reason, assessment["reasons"])
                if label == "unknown":
                    self.assertEqual(assessment["result"], "UNRESOLVED")
                    self.assertEqual(code, 3)
                else:
                    self.assertEqual(code, 1)

    def test_vacuity_and_axiom_failures(self):
        for kwargs, reason in (
            (dict(vacuity_ok=False), "vacuity_fail"),
            (dict(custom_axioms=["evil"]), "custom_axiom:evil"),
            (dict(native=True), "native_decide"),
        ):
            with self.subTest(reason=reason):
                assessment, code = self.gate(**kwargs)
                self.assertEqual(code, 1)
                self.assertIn(reason, assessment["reasons"])

    def test_failed_report_step(self):
        report = fixture_report(self.cfg)
        report["exit_code"] = 1
        report["summary"]["FAIL"] = 1
        report["steps"][0]["status"] = report_mod.FAIL
        assessment = signoff_mod.evaluate_gate(
            manifest_for(self.cfg, report)["body"])
        self.assertEqual(signoff_mod.assessment_exit(assessment), 1)
        self.assertIn("required_step_failed:inventory", assessment["reasons"])

    def test_config_exit_codes(self):
        for kwargs, code in (
            (dict(netlist_sha256="unpinned"), 2),
            (dict(netlist_sha256="1" * 64), 2),
        ):
            with self.subTest(case=kwargs["netlist_sha256"]):
                with self.assertRaises(ConfigError):
                    manifest_for(replace(self.cfg, **kwargs), fixture_report(self.cfg))

    def test_report_exit_2_is_config(self):
        report = fixture_report(self.cfg)
        report["exit_code"] = 2
        assessment = signoff_mod.evaluate_gate(
            manifest_for(self.cfg, report)["body"])
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:report_exit_2", assessment["reasons"])

    def test_lake_build_failure_is_not_pass(self):
        manifest = manifest_for(
            self.cfg, fixture_report(self.cfg),
            lake_build={"exit_code": 1, "source": "cli"})
        assessment = signoff_mod.evaluate_gate(manifest["body"])
        self.assertEqual(signoff_mod.assessment_exit(assessment), 1)
        self.assertIn("lake_build_failed", assessment["reasons"])

    def test_raised_timeout_is_recorded_not_hidden(self):
        manifest = manifest_for(self.cfg, fixture_report(self.cfg))
        manifest["body"]["gates"]["timeout_source"] = "cli"
        assessment = signoff_mod.evaluate_gate(manifest["body"])
        self.assertEqual(assessment["result"], "PASS")
        self.assertIn("timeout_source:cli", assessment["reasons"])


class ProjectionTests(unittest.TestCase):
    def setUp(self):
        self.cfg = load_cfg()

    def test_projection_fields(self):
        manifest = manifest_for(self.cfg, fixture_report(self.cfg))
        body = manifest["body"]
        self.assertEqual(body["design"]["claim_target"], "adapted-netlist")
        self.assertTrue(body["design"]["configurations"][0]["params"]["Depth"] == 2)
        self.assertEqual(body["pins"]["netlist"]["sha256"], IMAGE_SHA)
        self.assertTrue(body["pins"]["netlist"]["modified"])
        self.assertEqual(body["pins"]["pin_sha256"],
                         signoff_mod.canonical_hash({k: body["pins"][k] for k in
                                                     ("netlist", "source", "artifacts")}))
        self.assertEqual(body["proofs"]["required"], ["primFifo_one_step"])
        self.assertEqual(body["coverage"]["sva"]["status"], "OUT_OF_SCOPE")
        self.assertTrue(body["non_claims"])
        self.assertEqual(body["gates"]["required_steps"],
                         list(signoff_mod.DEFAULT_REQUIRED_STEPS))
        self.assertGreaterEqual(len(body["tcb"]), 4)
        self.assertEqual(body["scope"]["crosscheck"], "included")

    def test_contract_non_claims_are_verbatim(self):
        contract = signoff_mod.load_contract(self.cfg)
        manifest = manifest_for(self.cfg, fixture_report(self.cfg))
        self.assertEqual(manifest["body"]["non_claims"], contract["non_claims"])
        self.assertEqual(manifest["body"]["report_ref"]["source"], "file")

    def test_invalid_report_source_is_rejected(self):
        with self.assertRaises(ConfigError):
            manifest_for(self.cfg, fixture_report(self.cfg),
                         report_source="pipe", report_inline="{}")
        with self.assertRaises(ConfigError):
            manifest_for(self.cfg, fixture_report(self.cfg),
                         report_source="stdin", report_inline=None)

    def test_unpinned_design_is_exit_2(self):
        with self.assertRaises(ConfigError):
            signoff_mod.build_manifest(
                replace(self.cfg, netlist_sha256="unpinned"),
                fixture_report(self.cfg), report_sha256="0" * 64)


class CliContractTests(unittest.TestCase):
    def test_parser_accepts_both_commands(self):
        parser = cli_mod.build_parser()
        args = parser.parse_args(["signoff", "design.toml", "--gate", "--from", "-",
                                  "--lake-build-exit", "0"])
        self.assertEqual(args.command, "signoff")
        self.assertEqual(args.from_, "-")
        self.assertTrue(args.gate)
        self.assertEqual(args.lake_build_exit, 0)
        args = parser.parse_args(["verify-signoff", "signoff.json"])
        self.assertEqual(args.command, "verify-signoff")
        self.assertEqual(args.signoff, "signoff.json")

    def test_signoff_from_stdin_gate(self):
        cfg = load_cfg()
        report = fixture_report(cfg)
        raw = (signoff_mod.canonical(report) + "\n").encode("utf-8")
        args = SimpleNamespace(
            config=DESIGN, from_="-", gate=True, json=False,
            lake_build_exit=None,
            lean_equiv=str(EXAMPLE / "evidence" / "lean" / "independent.json"))
        stdin = io.TextIOWrapper(io.BytesIO(raw))
        captured = {}
        with patch.object(sys, "stdin", stdin), \
             patch.object(cli_mod, "_atomic_write",
                          side_effect=lambda p, text: captured.update(path=p, text=text)):
            out, err = io.StringIO(), io.StringIO()
            with patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.cmd_signoff(args)
        self.assertEqual(code, 0)
        self.assertEqual(captured["path"], EXAMPLE / "signoff.json")
        written = json.loads(captured["text"])
        self.assertEqual(written["digest"], signoff_mod.canonical_hash(written["body"]))
        self.assertIn("signoff prim_fifo_sync: PASS", out.getvalue())
        self.assertEqual(err.getvalue(), "")

    def test_signoff_from_path_is_manifest_relative(self):
        report = fixture_report(load_cfg())
        with patch.object(signoff_mod, "load_report",
                          return_value=(report, signoff_mod.canonical(report).encode())):
            result = cli_mod._signoff_report_source(
                load_cfg(), str(EXAMPLE / "report.json"))
        self.assertEqual(result[2], "report.json")
        self.assertEqual(result[3], "file")
        self.assertIsNone(result[4])

    def test_signoff_json_is_one_object(self):
        cfg = load_cfg()
        report = fixture_report(cfg)
        raw = (signoff_mod.canonical(report) + "\n").encode("utf-8")
        args = SimpleNamespace(
            config=DESIGN, from_="-", gate=True, json=True, lake_build_exit=0,
            lean_equiv=str(EXAMPLE / "evidence" / "lean" / "independent.json"))
        with patch.object(sys, "stdin", io.TextIOWrapper(io.BytesIO(raw))), \
             patch.object(cli_mod, "_atomic_write"):
            out, err = io.StringIO(), io.StringIO()
            with patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.cmd_signoff(args)
        self.assertEqual(code, 0)
        payload = json.loads(out.getvalue())
        self.assertEqual(payload["kind"], "rtllink.signoff")
        self.assertEqual(err.getvalue(), "")

    def test_verify_signoff_command(self):
        cfg = load_cfg()
        report = fixture_report(cfg)
        manifest = manifest_for(cfg, report)
        with tempfile.TemporaryDirectory(prefix="rtllink-verify-cli-") as tmp:
            directory = fixture_dir(Path(tmp), manifest, report)
            with patch.object(signoff_mod, "load_config", return_value=cfg):
                out, err = io.StringIO(), io.StringIO()
                with patch("sys.stdout", out), patch("sys.stderr", err):
                    code = cli_mod.cmd_verify_signoff(
                        SimpleNamespace(signoff=directory / "signoff.json", json=False))
        self.assertEqual(code, 0)
        self.assertIn("verify-signoff", out.getvalue())
        self.assertIn("PASS", out.getvalue())
        self.assertEqual(err.getvalue(), "")

    def test_stdin_pipeline_manifest_verifies_without_report_file(self):
        cfg = load_cfg()
        report = fixture_report(cfg)
        raw = (signoff_mod.canonical(report) + "\n").encode("utf-8")
        args = SimpleNamespace(
            config=DESIGN, from_="-", gate=True, json=False, lake_build_exit=0,
            lean_equiv=str(EXAMPLE / "evidence" / "lean" / "independent.json"))
        captured = {}
        with patch.object(sys, "stdin", io.TextIOWrapper(io.BytesIO(raw))), \
             patch.object(cli_mod, "_atomic_write",
                          side_effect=lambda p, text: captured.update(text=text)):
            out, err = io.StringIO(), io.StringIO()
            with patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.cmd_signoff(args)
        self.assertEqual(code, 0)
        manifest = json.loads(captured["text"])
        self.assertEqual(manifest["body"]["report_ref"]["source"], "stdin")
        with tempfile.TemporaryDirectory(prefix="rtllink-stdin-cli-") as tmp:
            directory = fixture_dir(Path(tmp), manifest, report)
            (directory / "report.json").unlink()
            with patch.object(signoff_mod, "load_config", return_value=cfg):
                out, err = io.StringIO(), io.StringIO()
                with patch("sys.stdout", out), patch("sys.stderr", err):
                    verify_code = cli_mod.cmd_verify_signoff(
                        SimpleNamespace(signoff=directory / "signoff.json",
                                        json=False))
        self.assertEqual(verify_code, 0)
        self.assertIn("PASS", out.getvalue())
        self.assertEqual(err.getvalue(), "")


class CiWorkflowTests(unittest.TestCase):
    def test_two_stage_gate_is_wired(self):
        text = (ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
        self.assertIn("--from - --gate", text)
        self.assertIn("--lake-build-exit", text)
        self.assertIn("upload-artifact@v4", text)
        self.assertIn("path: examples/prim_fifo_sync/signoff.json", text)
        self.assertIn("download-artifact@v4", text)
        self.assertIn("needs: [m0, lean-proof]", text)
        self.assertIn("verify-signoff examples/prim_fifo_sync/signoff.json", text)
        self.assertNotIn("if: always()", text)
        # A failed `lake build` must fail stage 1, not be swallowed.
        self.assertIn('exit "$code"', text)

    def test_artifact_is_restored_into_example_dir(self):
        """A single-file upload sits at the artifact root (v4 LCA rule)."""
        text = (ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
        block = text.split("uses: actions/download-artifact@v4", 1)[1]
        block = block.split("- name: Verify sign-off manifest", 1)[0]
        self.assertIn("path: examples/prim_fifo_sync", block)
        self.assertNotIn("path: .", block)
        self.assertIn("verify-signoff examples/prim_fifo_sync/signoff.json", text)


class EquivalenceManifestTests(unittest.TestCase):
    """epic #14 S3: equivalence evidence is additive; gate stays signoff-v1."""

    def setUp(self):
        self.cfg = load_cfg()
        self.report = fixture_report(self.cfg)
        self.result = equivalence_mod.make_result({
            "status": "PASS",
            "reason": None,
            "images": [
                {"path": "data/pinned.json", "sha256": IMAGE_SHA,
                 "module": "prim_fifo_sync", "cells": 49,
                 "census": {"$mux": 11}, "ports": {}, "registers": [],
                 "unsupported": []},
                {"path": "second.json", "sha256": "a" * 64,
                 "module": "prim_fifo_sync", "cells": 49,
                 "census": {"$mux": 11}, "ports": {}, "registers": [],
                 "unsupported": []},
            ],
            "observation_boundary": {"outputs": ["y[0]"], "registers": []},
            "vector_selection": {"mode": "sampled", "selected": 8, "seed": 1},
            "checks": 8,
            "mismatches": [],
            "mismatches_omitted": 0,
            "unsupported": [],
            "notes": [],
            "non_claims": [],
            "tcb_delta": "test evidence",
        })

    def test_additive_field_keeps_existing_projection_and_verdict(self):
        base = manifest_for(self.cfg, self.report)
        with_eq = manifest_for(self.cfg, self.report, equivalence=self.result)
        self.assertEqual(with_eq["body"]["equivalence"], self.result)
        self.assertNotEqual(with_eq["digest"], base["digest"])
        self.assertEqual(with_eq["assessment"], base["assessment"])
        for key, value in base["body"].items():
            self.assertEqual(with_eq["body"][key], value, key)
        self.assertTrue(with_eq["body"]["pins"]["netlist"]["modified"])
        # #145 adds the TCB-LEAN-EQUIV entry alongside the four base entries.
        self.assertEqual(len(with_eq["body"]["tcb"]), 5)
        self.assertEqual(with_eq["body"]["non_claims"],
                         signoff_mod.load_contract(self.cfg)["non_claims"])
        self.assertEqual(with_eq["digest"],
                         signoff_mod.canonical_hash(with_eq["body"]))

    def test_verify_accepts_and_detects_tampered_equivalence(self):
        manifest = manifest_for(self.cfg, self.report, equivalence=self.result)
        with tempfile.TemporaryDirectory(prefix="rtllink-eq-signoff-") as tmp:
            directory = fixture_dir(Path(tmp), manifest, self.report)
            with patch.object(signoff_mod, "load_config", return_value=self.cfg):
                assessment = signoff_mod.verify(directory / "signoff.json")
            self.assertEqual(assessment["result"], "PASS")

            bad = copy.deepcopy(manifest)
            bad["body"]["equivalence"]["report"]["checks"] = 99
            bad["digest"] = signoff_mod.canonical_hash(bad["body"])
            (directory / "signoff.json").write_text(
                json.dumps(bad, indent=2, ensure_ascii=False), encoding="utf-8")
            with patch.object(signoff_mod, "load_config", return_value=self.cfg):
                assessment = signoff_mod.verify(directory / "signoff.json")
            self.assertEqual(assessment["result"], "FAIL")
            self.assertTrue(any("equivalence_digest_mismatch" in reason
                                for reason in assessment["reasons"]))

    def test_invalid_result_is_config_error(self):
        bad = copy.deepcopy(self.result)
        bad["digest"] = "0" * 64
        with self.assertRaises(ConfigError):
            manifest_for(self.cfg, self.report, equivalence=bad)
        bad = copy.deepcopy(self.result)
        bad["report"]["status"] = "NOPE"
        with self.assertRaises(ConfigError):
            manifest_for(self.cfg, self.report, equivalence=bad)

    def test_foreign_image_is_config_error(self):
        for field, value in (("sha256", "b" * 64), ("module", "other_module")):
            with self.subTest(field=field):
                foreign = copy.deepcopy(self.result["report"])
                foreign["images"][0][field] = value
                with self.assertRaises(ConfigError) as caught:
                    manifest_for(self.cfg, self.report,
                                 equivalence=equivalence_mod.make_result(foreign))
                self.assertIn("equivalence_image_mismatch", str(caught.exception))
        with redirect_stderr(io.StringIO()):
            code = cli_mod.report_error(
                ConfigError("equivalence_image_mismatch: foreign image"))
        self.assertEqual(code, 2)

    def test_verify_rejects_foreign_equivalence_image(self):
        manifest = manifest_for(self.cfg, self.report, equivalence=self.result)
        foreign = copy.deepcopy(self.result["report"])
        foreign["images"][0]["sha256"] = "b" * 64
        bad = copy.deepcopy(manifest)
        bad["body"]["equivalence"] = equivalence_mod.make_result(foreign)
        bad["digest"] = signoff_mod.canonical_hash(bad["body"])
        with tempfile.TemporaryDirectory(prefix="rtllink-eq-origin-") as tmp:
            directory = fixture_dir(Path(tmp), bad, self.report)
            with patch.object(signoff_mod, "load_config", return_value=self.cfg):
                assessment = signoff_mod.verify(directory / "signoff.json")
        self.assertEqual(assessment["result"], "FAIL")
        self.assertTrue(any("equivalence_image_mismatch" in reason
                            for reason in assessment["reasons"]))

    def test_cli_signoff_equivalence_helper_checks_origin(self):
        foreign = copy.deepcopy(self.result["report"])
        foreign["images"][0]["sha256"] = "c" * 64
        with tempfile.TemporaryDirectory(prefix="rtllink-eq-cli-") as tmp:
            path = Path(tmp) / "eq.json"
            path.write_text(json.dumps(equivalence_mod.make_result(foreign)),
                            encoding="utf-8")
            with self.assertRaises(ConfigError) as caught:
                cli_mod._signoff_equivalence(str(path), self.cfg)
        self.assertIn("equivalence_image_mismatch", str(caught.exception))

    def test_cli_accepts_equivalence_flag(self):
        args = cli_mod.build_parser().parse_args(
            ["signoff", "design.toml", "--equivalence", "eq.json"])
        self.assertEqual(args.equivalence, "eq.json")
        missing = cli_mod.build_parser().parse_args(["signoff", "design.toml"])
        self.assertIsNone(missing.equivalence)


class InputPinTests(unittest.TestCase):
    """issue #47: bind the actual local inputs, not just the netlist JSON."""

    RTL = "examples/prim_fifo_sync/rtl/prim_fifo_sync.sv"
    LOCAL_SHIM = "examples/prim_fifo_sync/shims/prim_util_pkg.sv"
    VENDORED_SHIM = "external/opentitan/shim/prim_util_pkg.sv"
    PATCH = "external/opentitan/patches/prim_fifo_sync.patch"
    BUILD = "scripts/build-prim-fifo-sync.sh"

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-inputs-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_git_root(self.tmp)
        self.example = self.root / "examples" / "prim_fifo_sync"
        self.design = self.example / "design.toml"
        self.cfg = cli_mod._load(str(self.design))
        self.report = fixture_report(self.cfg)
        self.clear()
        self.manifest = manifest_for(self.cfg, self.report)
        self.assertEqual(self.manifest["assessment"]["result"], "PASS")
        self.assertEqual(signoff_mod.assessment_exit(self.manifest["assessment"]), 0)
        fixture_dir(self.example, self.manifest, self.report)

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def entries(self) -> list[dict]:
        return self.manifest["body"]["pins"]["inputs"]["files"]

    def entry(self, rel: str) -> dict:
        return next(e for e in self.entries() if e["path"] == rel)

    def tamper(self, rel: str, comment: str) -> None:
        with (self.root / rel).open("a", encoding="utf-8") as fh:
            fh.write(comment + "\n")

    def commit_all(self) -> None:
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "changed source")

    def write_manifest(self, manifest: dict) -> None:
        (self.example / "signoff.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")

    def verify(self) -> dict:
        self.clear()
        return signoff_mod.verify(self.example / "signoff.json")

    def test_inputs_cover_local_rtl_shims_patch_and_build_scripts(self):
        paths = [e["path"] for e in self.entries()]
        self.assertEqual(paths, sorted(set(paths)))
        for rel in (self.RTL, "examples/prim_fifo_sync/rtl/prim_fifo_sync_cnt.sv",
                    self.LOCAL_SHIM, self.PATCH, self.VENDORED_SHIM, self.BUILD,
                    "scripts/build-prim-arbiter-ppc.sh",
                    "scripts/build-prim-fifo-async.sh"):
            self.assertIn(rel, paths, rel)
        for entry in self.entries():
            self.assertEqual(entry["sha256"],
                             signoff_mod.file_sha256(self.root / entry["path"]))
        self.assertEqual(
            self.manifest["body"]["pins"]["inputs"]["sha256"],
            signoff_mod.canonical_hash(self.entries()))
        # The legacy projection stays byte-compatible with pre-#47 manifests.
        pins = self.manifest["body"]["pins"]
        self.assertEqual(pins["pin_sha256"], signoff_mod.canonical_hash(
            {k: pins[k] for k in ("netlist", "source", "artifacts")}))
        self.assertFalse(self.manifest["body"]["tools"]["rtllink"]["dirty"])
        self.assertEqual(self.manifest["digest"],
                         signoff_mod.canonical_hash(self.manifest["body"]))

    def test_tampered_rtl_changes_digest_and_invalidates_old_manifest(self):
        before = self.entry(self.RTL)["sha256"]
        self.tamper(self.RTL, "// tamper")
        after = signoff_mod.file_sha256(self.root / self.RTL)
        self.assertNotEqual(before, after)

        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:input_hash_mismatch", assessment["reasons"])
        self.assertIn("config:source_dirty", assessment["reasons"])

        with self.assertRaises(ConfigError) as caught:
            self.clear()
            manifest_for(self.cfg, self.report)
        self.assertIn("source_dirty", str(caught.exception))

        # A committed change is a new design: signoff is possible again, but
        # the old pin / digest no longer describes it.
        self.commit_all()
        self.clear()
        fresh = manifest_for(self.cfg, self.report)
        self.assertNotEqual(fresh["digest"], self.manifest["digest"])
        self.assertEqual(next(e for e in fresh["body"]["pins"]["inputs"]["files"]
                              if e["path"] == self.RTL)["sha256"], after)
        self.write_manifest(fresh)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_tampered_local_shim_is_detected(self):
        before = self.entry(self.LOCAL_SHIM)["sha256"]
        self.tamper(self.LOCAL_SHIM, "// tamper")
        self.assertNotEqual(before,
                            signoff_mod.file_sha256(self.root / self.LOCAL_SHIM))
        assessment = self.verify()
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:input_hash_mismatch", assessment["reasons"])
        self.assertNotEqual(
            signoff_mod.project_inputs(self.cfg, signoff_mod.load_contract(self.cfg),
                                       self.root, strict=False)["sha256"],
            self.manifest["body"]["pins"]["inputs"]["sha256"])

    def test_tampered_patch_vendored_shim_and_build_script_are_config_errors(self):
        cases = ((self.PATCH, "# tamper"), (self.VENDORED_SHIM, "// tamper"),
                 (self.BUILD, "# tamper"))
        contract = signoff_mod.load_contract(self.cfg)
        for rel, comment in cases:
            with self.subTest(input=rel):
                original = (self.root / rel).read_bytes()
                self.tamper(rel, comment)
                assessment = self.verify()
                self.assertEqual(assessment["result"], "FAIL")
                self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
                self.assertIn("config:input_hash_mismatch", assessment["reasons"])
                recomputed = signoff_mod.project_inputs(self.cfg, contract,
                                                        self.root, strict=False)
                self.assertNotEqual(
                    recomputed["sha256"],
                    self.manifest["body"]["pins"]["inputs"]["sha256"])
                # Regenerating cannot bless a file pinned by frozen_hashes.
                with self.assertRaises(ConfigError) as caught:
                    signoff_mod.project_inputs(self.cfg, contract, self.root)
                self.assertIn("input_hash_mismatch", str(caught.exception))
                (self.root / rel).write_bytes(original)
                self.clear()

    def test_generated_artifacts_are_not_source_dirty(self):
        for rel in ("report.json", "signoff.json", "xcheck_counterexample.vcd",
                    "gen/PrimFifoD2.lean"):
            path = self.example / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("generated\n", encoding="utf-8")
        self.clear()
        fresh = manifest_for(self.cfg, self.report)
        self.assertFalse(fresh["body"]["tools"]["rtllink"]["dirty"])
        self.assertEqual(fresh["assessment"]["result"], "PASS")

        # A recorded dirty flag is a config-level gate failure.
        forged = copy.deepcopy(fresh)
        forged["body"]["tools"]["rtllink"]["dirty"] = True
        forged["digest"] = signoff_mod.canonical_hash(forged["body"])
        self.write_manifest(forged)
        assessment = self.verify()
        self.assertIn("config:source_dirty", assessment["reasons"])
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)

        # A watched source file is dirty even though generated files are not.
        self.tamper("examples/prim_fifo_sync/design.toml", "# tamper")
        self.clear()
        with self.assertRaises(ConfigError) as caught:
            manifest_for(self.cfg, self.report)
        self.assertIn("source_dirty", str(caught.exception))

    def test_cli_json_is_one_object_and_exit_contract_is_kept(self):
        raw = (signoff_mod.canonical(self.report) + "\n").encode("utf-8")
        argv = ["signoff", str(self.design), "--from", "-", "--gate", "--json"]

        def run() -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with patch.object(sys, "stdin", io.TextIOWrapper(io.BytesIO(raw))), \
                 patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.main(argv)
            return code, out.getvalue(), err.getvalue()

        self.clear()
        code, out, err = run()
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        payload = json.loads(out)  # a single JSON object, no extra stdout
        self.assertEqual(payload["kind"], "rtllink.signoff")
        self.assertIn("inputs", payload["body"]["pins"])

        self.tamper(self.RTL, "// tamper")
        self.clear()
        code, out, err = run()
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("source_dirty", err)


class ToolchainPinTests(unittest.TestCase):
    """issue #51: bind the toolchain that made the sign-off decision."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-toolchain-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_git_root(self.tmp)
        self.example = self.root / "examples" / "prim_fifo_sync"
        self.design = self.example / "design.toml"
        self.cfg = cli_mod._load(str(self.design))
        self.report = fixture_report(self.cfg)
        self.clear()
        self.manifest = manifest_for(self.cfg, self.report)
        self.assertEqual(self.manifest["assessment"]["result"], "PASS")
        self.assertEqual(signoff_mod.assessment_exit(self.manifest["assessment"]), 0)
        fixture_dir(self.example, self.manifest, self.report)

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def write_manifest(self, manifest: dict) -> None:
        (self.example / "signoff.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")

    def generated(self) -> dict:
        self.clear()
        return manifest_for(self.cfg, self.report)

    def verify(self) -> dict:
        self.clear()
        return signoff_mod.verify(self.example / "signoff.json")

    def test_pins_are_recorded_bound_and_digest_protected(self):
        tools = self.manifest["body"]["tools"]
        self.assertEqual(tools["lean"]["toolchain"],
                         (self.root / "lean-toolchain").read_text().strip())
        data = json.loads((self.root / "lake-manifest.json").read_text())
        revision = next(p["rev"] for p in data["packages"]
                        if p["name"] == "mathlib")
        self.assertEqual(tools["mathlib"]["revision"], revision)
        self.assertEqual(tools["rtllink"]["version"], RTLLINK_VERSION)
        expected = {
            "lean": {"toolchain": tools["lean"]["toolchain"]},
            "mathlib": {"revision": revision},
            "rtllink": {"version": RTLLINK_VERSION},
        }
        self.assertEqual(tools["pins_sha256"],
                         signoff_mod.canonical_hash(expected))
        self.assertEqual(self.manifest["digest"],
                         signoff_mod.canonical_hash(self.manifest["body"]))
        self.assertEqual(self.verify()["result"], "PASS")

        # A recorded pin cannot be swapped while keeping the digest intact.
        bad = copy.deepcopy(self.manifest)
        bad["body"]["tools"]["lean"]["toolchain"] = "leanprover/lean4:v9.9.9"
        bad["digest"] = signoff_mod.canonical_hash(bad["body"])
        self.write_manifest(bad)
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertIn("config:toolchain_drift", assessment["reasons"])
        self.assertIn("config:tool_pins_sha256_mismatch", assessment["reasons"])

    def test_changed_lean_toolchain_rejects_old_manifest(self):
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.99.0\n")
        assessment = self.verify()
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:toolchain_drift", assessment["reasons"])
        fresh = self.generated()
        self.assertEqual(fresh["body"]["tools"]["lean"]["toolchain"],
                         "leanprover/lean4:v4.99.0")
        self.assertNotEqual(fresh["digest"], self.manifest["digest"])
        self.write_manifest(fresh)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_changed_lake_manifest_rejects_old_manifest(self):
        path = self.root / "lake-manifest.json"
        data = json.loads(path.read_text(encoding="utf-8"))
        for package in data["packages"]:
            if package["name"] == "mathlib":
                package["rev"] = "0" * 40
        path.write_text(json.dumps(data), encoding="utf-8")
        assessment = self.verify()
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:mathlib_revision_drift", assessment["reasons"])
        fresh = self.generated()
        self.assertEqual(fresh["body"]["tools"]["mathlib"]["revision"], "0" * 40)
        self.assertNotEqual(fresh["digest"], self.manifest["digest"])
        self.write_manifest(fresh)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_single_version_declaration_change_is_a_config_error(self):
        declarations = ("pyproject.toml", "lakefile.toml",
                        "cli/rtllink/__init__.py")
        for rel in declarations:
            with self.subTest(declaration=rel):
                path = self.root / rel
                original = path.read_text(encoding="utf-8")
                path.write_text(original.replace(RTLLINK_VERSION, DRIFT_VERSION),
                                encoding="utf-8")
                assessment = self.verify()
                self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
                self.assertIn("config:version_drift", assessment["reasons"])
                with self.assertRaises(ConfigError) as caught:
                    self.generated()
                self.assertIn("version_mismatch", str(caught.exception))
                path.write_text(original, encoding="utf-8")
                self.clear()

    def test_all_three_version_declarations_bump_invalidates_old_manifest(self):
        for rel in ("pyproject.toml", "lakefile.toml",
                    "cli/rtllink/__init__.py"):
            path = self.root / rel
            path.write_text(path.read_text(encoding="utf-8").replace(
                RTLLINK_VERSION, DRIFT_VERSION), encoding="utf-8")
        assessment = self.verify()
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:version_drift", assessment["reasons"])
        fresh = self.generated()
        self.assertEqual(fresh["body"]["tools"]["rtllink"]["version"], DRIFT_VERSION)
        self.assertNotEqual(fresh["digest"], self.manifest["digest"])
        self.write_manifest(fresh)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_missing_pin_files_are_config_errors_at_generation(self):
        for rel, reason in (("lean-toolchain", "toolchain_pin_missing"),
                            ("lake-manifest.json", "mathlib_revision_missing"),
                            ("lakefile.toml", "version_mismatch"),
                            ("cli/rtllink/__init__.py", "version_mismatch")):
            with self.subTest(file=rel):
                path = self.root / rel
                original = path.read_bytes()
                path.unlink()
                with self.assertRaises(ConfigError) as caught:
                    self.generated()
                self.assertIn(reason, str(caught.exception))
                path.write_bytes(original)
                self.clear()

    def test_cli_json_and_exit_contract_are_kept(self):
        raw = (signoff_mod.canonical(self.report) + "\n").encode("utf-8")
        argv = ["signoff", str(self.design), "--from", "-", "--gate", "--json"]

        def run() -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with patch.object(sys, "stdin", io.TextIOWrapper(io.BytesIO(raw))), \
                 patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.main(argv)
            return code, out.getvalue(), err.getvalue()

        self.clear()
        code, out, err = run()
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        payload = json.loads(out)  # exactly one JSON object on stdout
        self.assertEqual(payload["kind"], "rtllink.signoff")
        self.assertIn("pins_sha256", payload["body"]["tools"])

        # An inconsistent version declaration is a config error: no JSON on
        # stdout, exit 2, not a FAIL manifest.
        path = self.root / "lakefile.toml"
        original = path.read_text(encoding="utf-8")
        path.write_text(original.replace(RTLLINK_VERSION, DRIFT_VERSION),
                        encoding="utf-8")
        self.clear()
        code, out, err = run()
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("version_mismatch", err)
        path.write_text(original, encoding="utf-8")
        self.clear()


BUNDLED_EXAMPLES = (
    "prim_arbiter_ppc", "prim_arbiter_wide", "prim_fifo_async",
    "prim_fifo_sync", "skid_buffer_x",
)


def example_report(cfg) -> dict:
    """A PASS report for one bundled example, built without running Lean."""
    contract = signoff_mod.load_contract(cfg)
    gates = signoff_mod.project_gates(cfg, contract)
    total = int(contract["acceptance"]["mutants"])
    names = sorted(p.name for p in cfg.mutants_dir.glob("*.lean"))
    detail = {
        "vacuity_status": "OK",
        "vacuity_ok": True,
        "mutants_killed": total,
        "mutants_total": total,
        "mutants_evaluated": total,
        "mutants_unknown": 0,
        "mutants": [{"file": name, "killed": True, "status": "fail"}
                    for name in names],
        "axioms": {
            "ok": True,
            "custom_axioms": [],
            "native_decide": False,
            "bv_decide": cfg.backend == "bv_decide",
            "bv_decide_allowed": cfg.backend == "bv_decide",
        },
    }
    skipped = {item["step"] for item in gates["skipped_steps"]}
    steps = [
        report_mod.StepResult("inventory", report_mod.PASS,
                              detail={"sha256": cfg.netlist_sha256, "cells": 1}),
        report_mod.StepResult("gen",
                              report_mod.SKIP if "gen" in skipped else report_mod.PASS,
                              detail={} if "gen" in skipped
                              else {"sha256": cfg.netlist_sha256}),
        report_mod.StepResult("crosscheck", report_mod.PASS,
                              detail={"pass": True, "checks": 100, "ran": True}),
        report_mod.StepResult("audit", report_mod.PASS, detail=detail),
        report_mod.StepResult("xcheck",
                              report_mod.PASS if "xcheck" in gates["required_steps"]
                              else report_mod.SKIP,
                              detail={"ran": True}
                              if "xcheck" in gates["required_steps"] else {}),
    ]
    return report_mod.build_report(cfg, steps)


class BundledExampleGateTests(unittest.TestCase):
    """issue #52: every bundled example is signoff-v1 gateable or declares why not.

    No Lean is executed: the audit result is a fixture.  This fixes the
    contract declarations and the gate policy, not the truth of a proof.
    """

    def setUp(self):
        # The real checkout is dirty while these files are edited; the tests
        # exercise the gate, not git.  Input hashing still uses real files.
        patcher = patch.object(
            signoff_mod, "_git_info",
            return_value={"version": RTLLINK_VERSION, "git_sha": "fixture",
                          "dirty": False})
        patcher.start()
        self.addCleanup(patcher.stop)

    def bundle(self, name: str):
        cfg = cli_mod._load(str(ROOT / "examples" / name / "design.toml"))
        contract = signoff_mod.load_contract(cfg)
        report = example_report(cfg)
        return cfg, contract, report, manifest_for(cfg, report)

    def test_all_five_examples_are_gate_pass(self):
        for name in BUNDLED_EXAMPLES:
            with self.subTest(example=name):
                cfg, contract, report, manifest = self.bundle(name)
                assessment = manifest["assessment"]
                self.assertEqual(assessment["result"], "PASS",
                                 assessment["reasons"])
                self.assertEqual(assessment["reasons"], [])
                self.assertEqual(signoff_mod.assessment_exit(assessment), 0)
                body = manifest["body"]
                gates = body["gates"]
                required = contract["signoff"]["required_independent_mutants"]
                self.assertEqual(gates["required_independent_mutants"], required)
                independent = sum(1 for entry in body["audit"]["mutants"]["entries"]
                                  if str(entry["file"]).startswith("indep_"))
                self.assertEqual(
                    independent, required,
                    f"{name}: contract declares {required} independent mutants "
                    f"but the example has {independent}")
                for proof in body["proofs"]["proved"]:
                    self.assertTrue(proof["frozen_match"], proof)

    def test_frozen_hashes_match_the_checkout(self):
        for name in BUNDLED_EXAMPLES:
            with self.subTest(example=name):
                cfg, contract, _, _ = self.bundle(name)
                for rel, expected in (contract.get("frozen_hashes") or {}).items():
                    path = cfg.root / rel
                    self.assertTrue(path.is_file(), f"{name}: missing {rel}")
                    self.assertEqual(signoff_mod.file_sha256(path), expected, rel)

    def test_declared_skip_must_match_the_report(self):
        _, _, _, manifest = self.bundle("skid_buffer_x")
        base = manifest["body"]
        self.assertIn("gen", [s["step"] for s in base["gates"]["skipped_steps"]])
        self.assertEqual(
            next(d for d in base["decisions"] if d["step"] == "gen")["status"],
            report_mod.SKIP)

        undeclared = copy.deepcopy(base)
        undeclared["gates"]["skipped_steps"] = []
        reasons = signoff_mod.evaluate_gate(undeclared)["reasons"]
        self.assertIn("undeclared_skip:gen", reasons)

        conflict = copy.deepcopy(base)
        conflict["gates"]["required_steps"].append("gen")
        reasons = signoff_mod.evaluate_gate(conflict)["reasons"]
        self.assertIn("skip_declaration_mismatch:gen", reasons)

        rewritten = copy.deepcopy(base)
        rewritten["gates"]["skipped_steps"][0]["status"] = report_mod.PASS
        reasons = signoff_mod.evaluate_gate(rewritten)["reasons"]
        self.assertIn("skip_declaration_mismatch:gen", reasons)

        not_skipped = copy.deepcopy(base)
        next(d for d in not_skipped["decisions"]
             if d["step"] == "gen")["status"] = report_mod.PASS
        reasons = signoff_mod.evaluate_gate(not_skipped)["reasons"]
        self.assertIn("skip_declaration_mismatch:gen", reasons)

    def test_independent_mutant_requirement_comes_from_the_contract(self):
        _, contract, _, manifest = self.bundle("prim_arbiter_wide")
        self.assertEqual(contract["acceptance"]["independent_mutants"], 2)
        self.assertEqual(manifest["body"]["gates"]["required_independent_mutants"], 2)

        # Two reviewer-authored mutants are on disk; asking for more fails.
        raised = copy.deepcopy(manifest["body"])
        raised["gates"]["required_independent_mutants"] = 3
        reasons = signoff_mod.evaluate_gate(raised)["reasons"]
        self.assertIn("mutants_independent_missing", reasons)

        _, _, _, sync = self.bundle("prim_fifo_sync")
        short = copy.deepcopy(sync["body"])
        self.assertEqual(short["gates"]["required_independent_mutants"], 2)
        short["audit"]["mutants"]["independent"] = 1
        reasons = signoff_mod.evaluate_gate(short)["reasons"]
        self.assertIn("mutants_independent_missing", reasons)

        invalid = copy.deepcopy(manifest["body"])
        invalid["gates"]["required_independent_mutants"] = -1
        reasons = signoff_mod.evaluate_gate(invalid)["reasons"]
        self.assertIn("config:required_independent_mutants_invalid", reasons)

    def test_wide_independent_mutants_are_declared_and_decided(self):
        # issue #70: the wide example no longer passes on 0 independent
        # authors.  The gate counts indep_*.lean; the files must exist and
        # carry concrete `decide` refutations (Lean itself is run by audit,
        # not by this fixture test).
        cfg, contract, _, _ = self.bundle("prim_arbiter_wide")
        on_disk = sorted(p.name for p in cfg.mutants_dir.glob("*.lean"))
        independent = sorted(n for n in on_disk if n.startswith("indep_"))
        self.assertEqual(len(independent),
                         contract["signoff"]["required_independent_mutants"])
        self.assertEqual(len(on_disk), contract["acceptance"]["mutants"])
        declared = {t["name"] for t in contract["acceptance"]["mutant_targets"]}
        self.assertEqual(declared, {p.stem for p in cfg.mutants_dir.glob("*.lean")})
        for name in independent:
            text = (cfg.mutants_dir / name).read_text(encoding="utf-8")
            self.assertIn("by\n  decide", text, f"{name}: no concrete decide refutation")
            self.assertIn("MUST FAIL", text)

    def test_undeclared_independent_requirement_defaults_to_one(self):
        # acceptance.independent_mutants is a Stage-4 design record (2 here);
        # it must never silently tighten a contract that predates the signoff
        # declaration.
        cfg = cli_mod._load(str(ROOT / "examples" / "prim_fifo_sync" / "design.toml"))
        contract = copy.deepcopy(signoff_mod.load_contract(cfg))
        self.assertEqual(contract["acceptance"]["independent_mutants"], 2)
        del contract["signoff"]["required_independent_mutants"]
        gates = signoff_mod.project_gates(cfg, contract)
        self.assertEqual(gates["required_independent_mutants"], 1)

        _, _, _, manifest = self.bundle("prim_fifo_sync")
        body = copy.deepcopy(manifest["body"])
        del body["gates"]["required_independent_mutants"]
        body["audit"]["mutants"]["independent"] = 1
        assessment = signoff_mod.evaluate_gate(body)
        self.assertNotIn("mutants_independent_missing", assessment["reasons"])

    def test_json_and_exit_contract_are_unchanged(self):
        cfg, _, report, _ = self.bundle("skid_buffer_x")
        raw = (signoff_mod.canonical(report) + "\n").encode("utf-8")
        args = SimpleNamespace(config=str(cfg.path), from_="-", gate=True,
                               json=True, lake_build_exit=None)
        with patch.object(sys, "stdin", io.TextIOWrapper(io.BytesIO(raw))), \
             patch.object(cli_mod, "_atomic_write"):
            out, err = io.StringIO(), io.StringIO()
            with patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.cmd_signoff(args)
        self.assertEqual(code, 0)
        self.assertEqual(err.getvalue(), "")
        payload = json.loads(out.getvalue())  # one JSON object, no extra stdout
        self.assertEqual(payload["kind"], "rtllink.signoff")
        self.assertEqual(payload["assessment"]["result"], "PASS")
        self.assertEqual(signoff_mod.assessment_exit(payload["assessment"]), 0)
        self.assertEqual(code, 0)


class TriageTests(unittest.TestCase):
    """issue #53: X/CDC triage evidence and automatic waiver expiry."""

    WITNESS = {
        "kind": "conservative stateful-X false positive",
        "select": "x", "branch_t": "one", "branch_f": "one",
        "mux_reg": "one", "xfree": True,
        "xstate": {"reg": "one", "underRst": False, "muxX": True},
        "detector": "top",
    }

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-triage-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_example_git_root(
            self.tmp, "skid_buffer_x", ("lean/RTLLink/XVal.lean",))
        self.example = self.root / "examples" / "skid_buffer_x"
        self.design = self.example / "design.toml"
        self.cfg = cli_mod._load(str(self.design))
        self.report = self.skid_report()
        self.cid = signoff_mod.counterexample_id(self.WITNESS)
        self.clear()
        self.unreviewed = manifest_for(self.cfg, self.report)
        self.assertEqual(self.unreviewed["assessment"]["result"], "UNRESOLVED")

    def skid_report(self) -> dict:
        report = example_report(self.cfg)
        for step in report["steps"]:
            if step["name"] == "xcheck":
                step["detail"]["counterexample"] = copy.deepcopy(self.WITNESS)
        return report

    def clear(self) -> None:
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def cone(self) -> str:
        return self.unreviewed["body"]["triage"]["evidence"]["cones"][self.cid]

    def entries(self, *, status: str = "accepted", sha: str | None = None,
                target: str = "cone") -> list[dict]:
        return [{
            "id": self.cid,
            "status": status,
            "reviewer": "reviewer@example.invalid",
            "rationale": "conservative X-select false positive over equal known branches",
            "sha256": sha or self.cone(),
            "target": target,
        }]

    def build(self, **kwargs) -> dict:
        self.clear()
        return manifest_for(self.cfg, self.report, triage=self.entries(**kwargs))

    def commit_all(self) -> None:
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "changed RTL")

    def write_manifest(self, manifest: dict) -> None:
        (self.example / "signoff.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")

    def write_fixture(self, manifest: dict) -> None:
        (self.example / "report.json").write_text(
            signoff_mod.canonical(self.report), encoding="utf-8")
        self.write_manifest(manifest)

    def verify(self) -> dict:
        self.clear()
        return signoff_mod.verify(self.example / "signoff.json")

    def forge_without_counterexamples(self, manifest: dict) -> dict:
        """PR #56 review: delete the witness from the body, then re-bind."""
        forged = copy.deepcopy(manifest)
        tri = forged["body"]["triage"]
        tri["counterexamples"] = []
        tri["entries"] = []
        tri["evidence"]["cones"] = {}
        tri["evidence"]["sha256"] = signoff_mod.canonical_hash({
            key: value for key, value in tri["evidence"].items()
            if key != "sha256"})
        tri["sha256"] = signoff_mod.canonical_hash({
            key: tri[key] for key in ("entries", "counterexamples", "evidence")})
        forged["digest"] = signoff_mod.canonical_hash(forged["body"])
        forged["assessment"] = signoff_mod.evaluate_gate(forged["body"])
        self.assertEqual(forged["assessment"]["result"], "PASS")
        return forged

    def test_forged_manifest_deleting_counterexample_is_rejected(self):
        """A manifest alone may not erase an unreviewed witness (PR #56)."""
        forged = self.forge_without_counterexamples(self.build())
        self.write_fixture(forged)  # report.json is untouched: witness remains
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:triage_counterexample_set_mismatch",
                      assessment["reasons"])

    def test_forged_stdin_manifest_deleting_counterexample_is_rejected(self):
        raw = (signoff_mod.canonical(self.report) + "\n").encode("utf-8")
        good = signoff_mod.build_manifest(
            self.cfg, self.report,
            report_sha256=signoff_mod.bytes_sha256(raw), report_path="<stdin>",
            report_source="stdin", report_inline=raw.decode("utf-8"),
            triage=self.entries())
        self.assertEqual(good["assessment"]["result"], "PASS")
        inline = good["body"]["report_ref"]["inline"]
        self.assertIn(self.WITNESS["kind"], inline)  # witness is bound inline
        forged = self.forge_without_counterexamples(good)
        self.write_fixture(forged)
        (self.example / "report.json").unlink()  # stdin needs no report file
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertIn("config:triage_counterexample_set_mismatch",
                      assessment["reasons"])

    def test_forged_manifest_changing_witness_is_rejected(self):
        forged = copy.deepcopy(self.build())
        cx = forged["body"]["triage"]["counterexamples"][0]
        cx["witness"]["select"] = "z"  # keep id, rewrite the witness
        tri = forged["body"]["triage"]
        tri["sha256"] = signoff_mod.canonical_hash({
            key: tri[key] for key in ("entries", "counterexamples", "evidence")})
        forged["digest"] = signoff_mod.canonical_hash(forged["body"])
        forged["assessment"] = signoff_mod.evaluate_gate(forged["body"])
        self.assertEqual(forged["assessment"]["result"], "PASS")
        self.write_fixture(forged)
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertIn(f"config:triage_counterexample_changed:{self.cid}",
                      assessment["reasons"])

    def test_detail_hash_binds_the_counterexample(self):
        step = {"name": "xcheck", "status": report_mod.PASS,
                "detail": {"counterexample": copy.deepcopy(self.WITNESS)}}
        changed = copy.deepcopy(step)
        changed["detail"]["counterexample"]["select"] = "z"
        self.assertNotEqual(signoff_mod.detail_hash(step),
                            signoff_mod.detail_hash(changed))
        inline = json.loads(signoff_mod.canonical_report(
            {"steps": [step], "schema_version": 2, "design": "d", "top": "t",
             "exit_code": 0, "summary": {}}))
        self.assertEqual(inline["steps"][0]["counterexample"], self.WITNESS)
        self.assertEqual(
            [cx["id"] for cx in signoff_mod.project_counterexamples(inline)],
            [self.cid])

    def test_unreviewed_counterexample_is_unresolved(self):
        assessment = self.unreviewed["assessment"]
        self.assertEqual(assessment["result"], "UNRESOLVED")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 3)
        self.assertIn(f"triage_unreviewed:{self.cid}", assessment["reasons"])
        triage = self.unreviewed["body"]["triage"]
        self.assertEqual(triage["entries"], [])
        self.assertEqual([cx["id"] for cx in triage["counterexamples"]], [self.cid])
        self.write_fixture(self.unreviewed)
        self.assertEqual(self.verify()["result"], "UNRESOLVED")

    def test_triage_record_is_additive_and_digest_bound(self):
        manifest = self.build()
        self.assertEqual(manifest["assessment"], {
            "policy": "signoff-v1", "result": "PASS", "reasons": []})
        self.assertEqual(signoff_mod.assessment_exit(manifest["assessment"]), 0)
        triage = manifest["body"]["triage"]
        self.assertEqual(triage["entries"][0]["status"], "accepted")
        self.assertEqual(triage["sha256"], signoff_mod.canonical_hash(
            {key: triage[key] for key in
             ("entries", "counterexamples", "evidence")}))
        self.assertNotEqual(manifest["digest"], self.unreviewed["digest"])
        self.assertEqual(manifest["digest"],
                         signoff_mod.canonical_hash(manifest["body"]))
        # #47 / #51 projections are unchanged by the additive field.
        for key in ("pin_sha256", "inputs"):
            self.assertEqual(manifest["body"]["pins"][key],
                             self.unreviewed["body"]["pins"][key])
        self.assertEqual(manifest["body"]["tools"]["pins_sha256"],
                         self.unreviewed["body"]["tools"]["pins_sha256"])
        self.assertEqual(manifest["body"]["audit"], self.unreviewed["body"]["audit"])
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_expired_waiver_after_rtl_rewrite_is_unresolved(self):
        manifest = self.build()
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        rtl = self.example / "rtl" / "skid_buffer.sv"
        with rtl.open("a", encoding="utf-8") as fh:
            fh.write("// issue #53: RTL rewrite\n")
        self.commit_all()  # committed: only the waiver, not #47, goes stale

        stale = self.build()
        reason = f"triage_stale:{self.cid}"
        self.assertIn(reason, stale["assessment"]["reasons"])
        self.assertEqual(stale["assessment"]["result"], "UNRESOLVED")
        self.assertEqual(signoff_mod.assessment_exit(stale["assessment"]), 3)
        self.assertNotEqual(stale["body"]["pins"]["inputs"]["sha256"],
                            manifest["body"]["pins"]["inputs"]["sha256"])
        self.assertEqual(stale["body"]["tools"]["pins_sha256"],
                         manifest["body"]["tools"]["pins_sha256"])
        self.assertEqual(stale["body"]["pins"]["pin_sha256"],
                         manifest["body"]["pins"]["pin_sha256"])
        self.write_fixture(stale)
        assessment = self.verify()
        self.assertEqual(assessment["result"], "UNRESOLVED")
        self.assertIn(reason, assessment["reasons"])
        self.assertFalse(any(r.startswith("config:") for r in assessment["reasons"]),
                         assessment["reasons"])

    def test_verify_after_rtl_rewrite_keeps_47_input_check(self):
        manifest = self.build()
        self.write_fixture(manifest)
        rtl = self.example / "rtl" / "skid_buffer.sv"
        with rtl.open("a", encoding="utf-8") as fh:
            fh.write("// issue #53: verify-side rewrite\n")
        self.commit_all()
        assessment = self.verify()
        self.assertIn(f"triage_stale:{self.cid}", assessment["reasons"])
        self.assertIn("config:input_hash_mismatch", assessment["reasons"])
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)

    def test_statuses_and_targets(self):
        real = self.build(status="real-defect")
        self.assertEqual(real["assessment"]["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(real["assessment"]), 1)
        self.assertIn(f"triage_real_defect:{self.cid}", real["assessment"]["reasons"])
        scoped = self.build(status="out-of-scope")
        self.assertEqual(scoped["assessment"]["result"], "PASS")
        pinned = self.build(target="netlist", sha=self.cfg.netlist_sha256)
        self.assertEqual(pinned["assessment"]["result"], "PASS")
        stale = self.build(target="netlist", sha="0" * 64)
        self.assertEqual(stale["assessment"]["result"], "UNRESOLVED")
        self.assertIn(f"triage_stale:{self.cid}", stale["assessment"]["reasons"])
        missing = self.build(target="examples/missing/rtl.sv")
        self.assertEqual(signoff_mod.assessment_exit(missing["assessment"]), 2)
        self.assertIn(f"config:triage_target_invalid:{self.cid}",
                      missing["assessment"]["reasons"])

    def test_invalid_triage_record_is_config_error(self):
        cases = [
            {"entries": [{"id": self.cid, "status": "nope", "reviewer": "r",
                          "rationale": "why", "sha256": "0" * 64}]},
            {"entries": self.entries() * 2},
            {"entries": [{**self.entries()[0], "reviewer": "  "}]},
            {"entries": [{**self.entries()[0], "sha256": "xyz"}]},
            {"schema_version": 2, "entries": []},
            {"kind": "wrong", "entries": []},
            {"entries": []},  # schema_version / kind are required by the docs
            {"schema_version": 1, "entries": []},
            {"entries": {}},
        ]
        for index, data in enumerate(cases):
            path = self.tmp / f"bad-{index}.json"
            path.write_text(json.dumps(data), encoding="utf-8")
            with self.subTest(case=index), self.assertRaises(ConfigError):
                signoff_mod.load_triage(path)
        with redirect_stderr(io.StringIO()):
            code = cli_mod.report_error(ConfigError("invalid triage: bad status"))
        self.assertEqual(code, 2)

    def test_tampered_triage_cannot_be_blessed_by_recomputing_digest(self):
        manifest = self.build()
        bad = copy.deepcopy(manifest)
        bad["body"]["triage"]["entries"][0]["sha256"] = "0" * 64
        tri = bad["body"]["triage"]
        tri["sha256"] = signoff_mod.canonical_hash(
            {key: tri[key] for key in ("entries", "counterexamples", "evidence")})
        bad["digest"] = signoff_mod.canonical_hash(bad["body"])
        bad["assessment"] = signoff_mod.evaluate_gate(bad["body"])
        self.assertEqual(bad["assessment"]["result"], "UNRESOLVED")
        self.write_fixture(bad)
        assessment = self.verify()
        self.assertEqual(assessment, bad["assessment"])
        self.assertEqual(signoff_mod.assessment_exit(assessment), 3)

        forged = copy.deepcopy(manifest)
        forged["body"]["triage"]["sha256"] = "0" * 64
        forged["digest"] = signoff_mod.canonical_hash(forged["body"])
        self.write_fixture(forged)
        self.assertIn("config:triage_sha256_mismatch", self.verify()["reasons"])

    def test_cli_json_and_exit_contract_with_triage(self):
        args = cli_mod.build_parser().parse_args(
            ["signoff", "design.toml", "--triage", "triage.json"])
        self.assertEqual(args.triage, "triage.json")
        self.assertIsNone(cli_mod.build_parser().parse_args(
            ["signoff", "design.toml"]).triage)

        path = self.tmp / "triage.json"
        path.write_text(json.dumps({
            "schema_version": 1, "kind": "rtllink.triage",
            "entries": self.entries()}), encoding="utf-8")
        raw = (signoff_mod.canonical(self.report) + "\n").encode("utf-8")

        def run(*extra: str) -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with patch.object(sys, "stdin", io.TextIOWrapper(io.BytesIO(raw))), \
                 patch.object(cli_mod, "_atomic_write"), \
                 patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.main(["signoff", str(self.design), "--from", "-",
                                     "--gate", "--json", *extra])
            return code, out.getvalue(), err.getvalue()

        self.clear()
        code, out, err = run("--triage", str(path))
        self.assertEqual(code, 0)
        self.assertEqual(err, "")
        payload = json.loads(out)  # one JSON object, no extra stdout
        self.assertEqual(payload["kind"], "rtllink.signoff")
        self.assertEqual(payload["assessment"]["result"], "PASS")
        self.assertEqual(len(payload["body"]["triage"]["entries"]), 1)

        self.clear()
        code, out, err = run()
        self.assertEqual((code, err), (3, ""))
        payload = json.loads(out)
        self.assertEqual(payload["assessment"]["result"], "UNRESOLVED")
        self.assertIn(f"triage_unreviewed:{self.cid}",
                      payload["assessment"]["reasons"])

        bad = self.tmp / "bad-cli.json"
        bad.write_text(json.dumps({"entries": [{"id": self.cid,
                                                "status": "nope"}]}),
                       encoding="utf-8")
        self.clear()
        code, out, err = run("--triage", str(bad))
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("invalid triage", err)


class ParamMatrixTests(unittest.TestCase):
    """issue #57: [matrix] sweep -> one manifest per config -> aggregate gate.

    No Lean / Yosys is executed: ``run_check`` is replaced with fixture reports
    keyed by the swept params.  Everything downstream (manifest projection,
    #47/#51/#53 pins, digest, aggregate verification) is the real code path.
    """

    MATRIX = '''
[matrix]
configs = [
  { id = "d2_w8", params = { Depth = 2, Width = 8 } },
  { id = "d4_w8", params = { Depth = 4, Width = 8 } },
]
'''

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-matrix-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_example_git_root(
            self.tmp, "prim_fifo_sync",
            ("lean/RTLLink/Spec/PrimFifoLink.lean",))
        self.example = self.root / "examples" / "prim_fifo_sync"
        self.design = self.example / "design.toml"
        self.design.write_text(
            self.design.read_text(encoding="utf-8") + self.MATRIX,
            encoding="utf-8")
        self.commit_all()
        self.out = self.root / "matrix-out"
        self.cfg = cli_mod._load(str(self.design))
        self.matrix = cli_mod.load_matrix(self.design)
        self.overrides: dict[tuple[int, int], dict] = {}
        self.check_count = 0
        # The temp checkout is committed, so real #47 dirty detection is clean;
        # pin files are copied from the repo.  Only git identity is a fixture.
        patcher = patch.object(
            signoff_mod, "_git_info",
            return_value={"version": RTLLINK_VERSION, "git_sha": "fixture",
                          "dirty": False})
        patcher.start()
        self.addCleanup(patcher.stop)
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def commit_all(self) -> None:
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "matrix fixture")

    def fake_check(self, cfg, args, *, write_report=True):
        self.check_count += 1
        key = (cfg.params["Depth"], cfg.params["Width"])
        return fixture_report(cfg, **self.overrides.get(key, {})), []

    def run_cli(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with patch.object(cli_mod, "run_check", side_effect=self.fake_check), \
             patch("sys.stdout", out), patch("sys.stderr", err):
            code = cli_mod.main(list(argv))
        return code, out.getvalue(), err.getvalue()

    def signoff(self, *extra: str):
        return self.run_cli("signoff-matrix", str(self.design),
                            "--out-dir", str(self.out), "--json", *extra)

    def manifest(self, cid: str) -> dict:
        return json.loads((self.out / cid / "signoff.json").read_text(
            encoding="utf-8"))

    def test_declaration_is_parsed_and_bound(self):
        self.assertEqual([entry.id for entry in self.matrix.configs],
                         ["d2_w8", "d4_w8"])
        self.assertEqual(self.matrix.configs[1].params["Depth"], 4)
        self.assertEqual(self.matrix.sha256,
                         signoff_mod.canonical_hash(self.matrix.projection()))
        derived = signoff_mod.matrix_config(self.cfg, self.matrix.configs[1])
        self.assertEqual(derived.params["Depth"], 4)
        self.assertEqual(derived.params["Width"], 8)
        self.assertEqual(self.cfg.params["Depth"], 2)  # base is not mutated

    def test_pass_plus_fail_is_aggregate_fail(self):
        self.overrides[(4, 8)] = {"killed": 4}
        code, out, err = self.signoff()
        self.assertEqual((code, err), (1, ""))
        payload = json.loads(out)  # exactly one JSON object on stdout
        self.assertEqual(payload["kind"], "rtllink.signoff-matrix")
        self.assertEqual(payload["assessment"]["policy"], "matrix-v1")
        self.assertEqual(payload["assessment"]["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(payload["assessment"]), 1)
        self.assertIn("config_failed:d4_w8", payload["assessment"]["reasons"])
        self.assertEqual(self.check_count, 2)
        self.assertEqual(payload["body"]["design"]["matrix_sha256"],
                         self.matrix.sha256)
        self.assertEqual(len(payload["body"]["configs"]), 2)

        passing = self.manifest("d2_w8")
        failing = self.manifest("d4_w8")
        self.assertEqual(passing["assessment"]["result"], "PASS")
        self.assertEqual(failing["assessment"]["result"], "FAIL")
        self.assertIn("mutants_survived", failing["assessment"]["reasons"])
        self.assertEqual(passing["body"]["design"]["configurations"][0]["params"]["Depth"], 2)
        self.assertEqual(failing["body"]["design"]["configurations"][0]["params"]["Depth"], 4)
        self.assertEqual(passing["assessment"]["policy"], "signoff-v1")
        # Every manifest still carries the #47 / #51 / #53 bindings.
        for manifest in (passing, failing):
            self.assertIn("inputs", manifest["body"]["pins"])
            self.assertTrue(manifest["body"]["pins"]["inputs"]["files"])
            self.assertIn("pins_sha256", manifest["body"]["tools"])
            self.assertIn("triage", manifest["body"])
            self.assertEqual(manifest["digest"],
                             signoff_mod.canonical_hash(manifest["body"]))
            self.assertEqual(manifest["body"]["report_ref"]["path"], "report.json")
            self.assertTrue((self.out / "report.json").exists() is False)
            cid = manifest["body"]["design"]["configurations"][0]["id"]
            self.assertTrue((self.out / cid / "report.json").is_file())

    def test_all_pass_is_aggregate_pass(self):
        code, out, err = self.signoff()
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)
        self.assertEqual(payload["assessment"], {
            "policy": "matrix-v1", "result": "PASS", "reasons": []})
        self.assertEqual(
            [entry["id"] for entry in payload["body"]["configs"]],
            ["d2_w8", "d4_w8"])
        code, out, err = self.run_cli("verify-matrix", str(self.design),
                                      "--out-dir", str(self.out), "--json")
        self.assertEqual((code, err), (0, ""))
        self.assertEqual(json.loads(out)["assessment"]["result"], "PASS")

    def test_unresolved_config_fails_the_matrix(self):
        self.overrides[(4, 8)] = {"audit_status": "TIMEOUT"}
        code, out, err = self.signoff()
        self.assertEqual(code, 1)
        self.assertEqual(self.manifest("d4_w8")["assessment"]["result"], "UNRESOLVED")
        self.assertIn("config_unresolved:d4_w8",
                      json.loads(out)["assessment"]["reasons"])

    def test_triage_record_is_bundled_into_each_manifest(self):
        cid = "cx-" + "a" * 16
        (self.example / "triage.json").write_text(json.dumps({
            "schema_version": 1,
            "kind": "rtllink.triage",
            "entries": [{"id": cid, "status": "accepted", "reviewer": "r@example.invalid",
                         "rationale": "reviewed", "sha256": self.cfg.netlist_sha256,
                         "target": "netlist"}],
        }), encoding="utf-8")
        text = self.design.read_text(encoding="utf-8").replace(
            '{ id = "d2_w8", params = { Depth = 2, Width = 8 } },',
            '{ id = "d2_w8", params = { Depth = 2, Width = 8 }, '
            'triage = "triage.json" },')
        self.design.write_text(text, encoding="utf-8")
        self.commit_all()
        code, out, err = self.signoff()
        self.assertEqual((code, err), (0, ""))
        first = self.manifest("d2_w8")["body"]["triage"]
        second = self.manifest("d4_w8")["body"]["triage"]
        self.assertEqual([e["id"] for e in first["entries"]], [cid])
        self.assertEqual(second["entries"], [])
        self.assertIn(f"triage_orphan:{cid}",
                      self.manifest("d2_w8")["assessment"]["reasons"])

    def test_aggregate_verification_detects_tampering(self):
        code, _, _ = self.signoff()
        self.assertEqual(code, 0)
        path = self.out / "d2_w8" / "signoff.json"
        document = json.loads(path.read_text(encoding="utf-8"))
        document["body"]["pins"]["netlist"]["sha256"] = "0" * 64
        path.write_text(json.dumps(document), encoding="utf-8")
        code, out, err = self.run_cli("verify-matrix", str(self.design),
                                      "--out-dir", str(self.out))
        self.assertEqual(code, 2)
        self.assertIn("config:matrix_assessment_mismatch:d2_w8", out)
        self.assertIn("config:", err)

        # A matrix document whose digest no longer matches its body is also
        # rejected, independently of the manifests.  The sibling manifest was
        # tampered above, so issue #89 requires the explicit re-sign flag to
        # regenerate it before this second tamper.
        code, _, _ = self.signoff("--allow-input-change")
        self.assertEqual(code, 0)
        matrix_path = self.out / "matrix.json"
        doc = json.loads(matrix_path.read_text(encoding="utf-8"))
        doc["digest"] = "0" * 64
        matrix_path.write_text(json.dumps(doc), encoding="utf-8")
        code, out, _ = self.run_cli("verify-matrix", str(self.design),
                                    "--out-dir", str(self.out))
        self.assertEqual(code, 2)
        self.assertIn("config:matrix_digest_mismatch", out)

    def test_invalid_declaration_is_config_error_without_json(self):
        text = self.design.read_text(encoding="utf-8").replace(
            '{ id = "d4_w8", params = { Depth = 4, Width = 8 } },',
            '{ id = "d2_w8", params = { Depth = 4, Width = 8 } },')
        self.design.write_text(text, encoding="utf-8")
        self.commit_all()
        with self.assertRaises(ConfigError) as caught:
            cli_mod.load_matrix(self.design)
        self.assertIn("duplicate id", str(caught.exception))
        code, out, err = self.signoff()
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("duplicate id", err)
        self.assertFalse((self.out / "matrix.json").exists())

    def forge_matrix(self, mutate) -> None:
        """Tamper matrix.json while keeping its digest/self-hash consistent."""
        path = self.out / "matrix.json"
        document = json.loads(path.read_text(encoding="utf-8"))
        mutate(document["body"]["configs"])
        body = document["body"]
        body["sha256"] = signoff_mod.canonical_hash(
            {key: value for key, value in body.items() if key != "sha256"})
        document["digest"] = signoff_mod.canonical_hash(body)
        path.write_text(json.dumps(document, indent=2), encoding="utf-8")

    def verify_matrix_json(self) -> tuple[int, dict]:
        code, out, _ = self.run_cli("verify-matrix", str(self.design),
                                    "--out-dir", str(self.out), "--json")
        return code, json.loads(out)

    def test_matrix_params_and_identity_are_rebound_to_declaration(self):
        code, _, _ = self.signoff()
        self.assertEqual(code, 0)

        # PR #60 P1: editing body.configs[].params and recomputing both hashes
        # must not revive a matrix whose manifests still describe the old sweep.
        self.forge_matrix(lambda configs: configs[0]["params"].update(Depth=8))
        code, payload = self.verify_matrix_json()
        self.assertEqual(code, 2)
        self.assertIn("config:matrix_config_params_mismatch:d2_w8",
                      payload["assessment"]["reasons"])

        code, _, _ = self.signoff()
        self.assertEqual(code, 0)
        self.forge_matrix(lambda configs: configs[0].update(
            manifest="d4_w8/signoff.json"))
        code, payload = self.verify_matrix_json()
        self.assertEqual(code, 2)
        self.assertIn("config:matrix_manifest_path_mismatch:d2_w8",
                      payload["assessment"]["reasons"])

        code, _, _ = self.signoff()
        self.assertEqual(code, 0)
        self.forge_matrix(lambda configs: configs[1].update(id="d2_w8"))
        code, payload = self.verify_matrix_json()
        self.assertEqual(code, 2)
        self.assertIn("config:matrix_duplicate_id:d2_w8",
                      payload["assessment"]["reasons"])

        code, _, _ = self.signoff()
        self.assertEqual(code, 0)
        path = self.out / "d2_w8" / "signoff.json"
        manifest = json.loads(path.read_text(encoding="utf-8"))
        manifest["body"]["design"]["configurations"][0]["id"] = "foreign"
        manifest["digest"] = signoff_mod.canonical_hash(manifest["body"])
        path.write_text(json.dumps(manifest), encoding="utf-8")
        self.forge_matrix(lambda configs: configs[0].update(digest=manifest["digest"]))
        code, payload = self.verify_matrix_json()
        self.assertEqual(code, 2)
        self.assertIn("config:matrix_config_id_mismatch:d2_w8",
                      payload["assessment"]["reasons"])

    def test_arbitrary_matrix_ids_are_accepted(self):
        """PR #60 re-review: labels need not look like _config_id(params)."""
        text = self.design.read_text(encoding="utf-8").replace(
            'id = "d2_w8"', 'id = "alpha"').replace(
            'id = "d4_w8"', 'id = "beta"')
        self.design.write_text(text, encoding="utf-8")
        self.commit_all()
        self.cfg = cli_mod._load(str(self.design))
        self.matrix = cli_mod.load_matrix(self.design)
        self.assertEqual([entry.id for entry in self.matrix.configs],
                         ["alpha", "beta"])

        code, out, err = self.signoff()
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)
        self.assertEqual([entry["id"] for entry in payload["body"]["configs"]],
                         ["alpha", "beta"])
        self.assertEqual(payload["assessment"]["result"], "PASS")
        for label, derived_id in (("alpha", "d2_w8"), ("beta", "d4_w8")):
            manifest = self.manifest(label)
            # The manifest keeps the params-derived configuration id; the
            # matrix label is an independent, arbitrary directory name.
            self.assertEqual(
                manifest["body"]["design"]["configurations"][0]["id"], derived_id)
        code, out, err = self.run_cli("verify-matrix", str(self.design),
                                      "--out-dir", str(self.out), "--json")
        self.assertEqual((code, err), (0, ""))
        self.assertEqual(json.loads(out)["assessment"]["result"], "PASS")

    def test_matrix_document_is_internally_consistent(self):
        """PR #60 P2: never patch only the aggregate assessment."""
        self.overrides[(4, 8)] = {"killed": 4}
        code, out, err = self.signoff()
        self.assertEqual((code, err), (1, ""))
        document = json.loads(out)
        path = self.out / "matrix.json"
        written = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual(document, written)
        body = written["body"]
        self.assertEqual(written["digest"], signoff_mod.canonical_hash(body))
        self.assertEqual(body["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in body.items() if key != "sha256"}))
        for item in body["configs"]:
            manifest = json.loads(
                (self.out / item["manifest"]).read_text(encoding="utf-8"))
            self.assertEqual(item["digest"], manifest["digest"])
            self.assertEqual(item["assessment"], manifest["assessment"])
            self.assertEqual(item["assessment"]["result"],
                             "FAIL" if item["id"] == "d4_w8" else "PASS")

    def test_human_mode_and_parser_contract(self):
        self.overrides[(4, 8)] = {"killed": 4}
        args = cli_mod.build_parser().parse_args(
            ["signoff-matrix", "design.toml", "--out-dir", "out"])
        self.assertEqual(args.command, "signoff-matrix")
        self.assertEqual(args.out_dir, "out")
        self.assertEqual(cli_mod.build_parser().parse_args(
            ["verify-matrix", "design.toml", "--out-dir", "out"]).command,
            "verify-matrix")
        out, err = io.StringIO(), io.StringIO()
        with patch.object(cli_mod, "run_check", side_effect=self.fake_check), \
             patch("sys.stdout", out), patch("sys.stderr", err):
            code = cli_mod.main(["signoff-matrix", str(self.design),
                                 "--out-dir", str(self.out)])
        self.assertEqual(code, 1)
        self.assertIn("signoff-matrix prim_fifo_sync: FAIL", out.getvalue())
        self.assertIn("config_failed:d4_w8", out.getvalue())
        self.assertEqual(err.getvalue(), "")


class SvaEvidenceTests(unittest.TestCase):
    """issue #59: hashed external SVA evidence and machine-readable non-goals.

    Fixtures only: no Lean, no SBY.  The evidence document stands in for an
    external tool's result; its bytes and referenced log are what the gate binds.
    """

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-sva-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_example_git_root(
            self.tmp, "prim_fifo_sync",
            ("lean/RTLLink/Spec/PrimFifoLink.lean",))
        self.example = self.root / "examples" / "prim_fifo_sync"
        self.design = self.example / "design.toml"
        self.contract_file = self.example / "contract.json"
        self.cfg = cli_mod._load(str(self.design))
        self.report = example_report(self.cfg)
        self.evidence_dir = self.example / "evidence" / "sva" / "sby_d2_w8"
        self.evidence_dir.mkdir(parents=True, exist_ok=True)
        self.evidence_json = self.evidence_dir / "sva.json"
        self.log = self.evidence_dir / "sby.log"
        self.log.write_text("[sby] engine=smtbmc\n[sby] DONE\n", encoding="utf-8")
        self.waiver_json = self.example / "evidence" / "sva" / "non-goal.json"
        self.clear()

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def commit_all(self):
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "sva evidence fixture")

    def set_required(self, flag=True):
        contract = json.loads(self.contract_file.read_text(encoding="utf-8"))
        contract["signoff"]["sva_evidence_required"] = flag
        self.contract_file.write_text(
            json.dumps(contract, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        self.commit_all()
        self.clear()

    def write_evidence(self, **overrides) -> Path:
        document = {
            "schema_version": 1,
            "kind": signoff_mod.SVA_EVIDENCE_KIND,
            "design": self.cfg.name,
            "top": self.cfg.top,
            "tool": "sby",
            "version": "1.1",
            "command": "sby -f prim_fifo_sync.sby",
            "result": "PASS",
            "generated_at": "2026-12-08T00:00:00Z",
            "log": "sby.log",
        }
        document.update(overrides)
        self.evidence_json.write_text(
            json.dumps(document, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        return self.evidence_json

    def write_waiver(self, **overrides) -> Path:
        document = {
            "schema_version": 1,
            "kind": signoff_mod.SVA_WAIVER_KIND,
            "status": "out-of-scope",
            "design": self.cfg.name,
            "top": self.cfg.top,
            "design_sha256": self.cfg.netlist_sha256,
            "reviewer": "reviewer@example.invalid",
            "reason": "Yosys 0.71 strips assertion macros; no SVA survives",
            "alternative": {
                "procedure": "run SBY on the same RTL/params and attach --sva-evidence",
                "evidence": "evidence/sva/sby_d2_w8/",
            },
        }
        document.update(overrides)
        self.waiver_json.write_text(
            json.dumps(document, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        return self.waiver_json

    def manifest(self, **kwargs) -> dict:
        self.clear()
        return manifest_for(self.cfg, self.report, **kwargs)

    def write_fixture(self, manifest: dict) -> None:
        (self.example / "report.json").write_text(
            signoff_mod.canonical(self.report), encoding="utf-8")
        (self.example / "signoff.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")

    def verify(self) -> dict:
        self.clear()
        return signoff_mod.verify(self.example / "signoff.json")

    def evidence_record(self, manifest: dict) -> dict:
        return manifest["body"]["coverage"]["sva"]["evidence"]

    def test_evidence_is_hash_bound_additive_and_deterministic(self):
        baseline = self.manifest()
        self.assertEqual(self.evidence_record(baseline)["status"], "MISSING")
        self.assertEqual(baseline["assessment"]["result"], "PASS")
        path = self.write_evidence(result="PASS")
        manifest = self.manifest(sva_evidence=str(path))
        self.assertEqual(manifest["assessment"], {
            "policy": "signoff-v1", "result": "PASS", "reasons": []})
        rec = self.evidence_record(manifest)
        self.assertEqual(rec["status"], "PASS")
        self.assertEqual(rec["result"], "PASS")
        self.assertEqual(rec["tool"], "sby")
        self.assertEqual(rec["generated_at"], "2026-12-08T00:00:00Z")
        self.assertEqual(rec["bundle"], {
            "path": "examples/prim_fifo_sync/evidence/sva/sby_d2_w8/sva.json",
            "sha256": signoff_mod.bytes_sha256(path.read_bytes())})
        self.assertEqual([item["role"] for item in rec["files"]], ["log"])
        self.assertEqual(rec["files"][0]["sha256"],
                         signoff_mod.bytes_sha256(self.log.read_bytes()))
        self.assertEqual(rec["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in rec.items() if key != "sha256"}))
        self.assertEqual(manifest["body"]["coverage"]["sva"]["status"],
                         "EXTERNAL_EVIDENCE")
        self.assertNotEqual(manifest["digest"], baseline["digest"])
        # The recorded time comes from the evidence file, not the manifest clock.
        changed_clock = copy.deepcopy(manifest)
        changed_clock["generated_at"] = "2001-01-01T00:00:00+00:00"
        self.assertEqual(changed_clock["digest"], manifest["digest"])
        # #47 / #51 / #53 projections and the gate verdict stay unchanged.
        for key in ("pin_sha256", "inputs"):
            self.assertEqual(manifest["body"]["pins"][key],
                             baseline["body"]["pins"][key])
        self.assertEqual(manifest["body"]["tools"]["pins_sha256"],
                         baseline["body"]["tools"]["pins_sha256"])
        self.assertEqual(manifest["body"]["triage"], baseline["body"]["triage"])
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_required_result_truth_table(self):
        self.set_required(True)
        for result, verdict, code, reason in (
                ("PASS", "PASS", 0, None),
                ("FAIL", "FAIL", 1, "sva_evidence_result_fail"),
                ("UNKNOWN", "UNRESOLVED", 3, "sva_evidence_unresolved"),
                ("TIMEOUT", "UNRESOLVED", 3, "sva_evidence_unresolved"),
                ("ERROR", "UNRESOLVED", 3, "sva_evidence_unresolved")):
            with self.subTest(result=result):
                path = self.write_evidence(result=result)
                manifest = self.manifest(sva_evidence=str(path))
                self.assertTrue(self.evidence_record(manifest)["required"])
                assessment = manifest["assessment"]
                self.assertEqual(assessment["result"], verdict)
                self.assertEqual(signoff_mod.assessment_exit(assessment), code)
                if reason:
                    self.assertIn(reason, assessment["reasons"])
                else:
                    self.assertEqual(assessment["reasons"], [])
                self.write_fixture(manifest)
                self.assertEqual(self.verify()["result"], verdict)

    def test_required_evidence_missing_fails(self):
        self.set_required(True)
        manifest = self.manifest()
        assessment = manifest["assessment"]
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 1)
        self.assertIn("sva_evidence_missing", assessment["reasons"])
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "FAIL")

    def test_modified_log_fails_verify(self):
        self.set_required(True)
        path = self.write_evidence(result="PASS")
        manifest = self.manifest(sva_evidence=str(path))
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        with self.log.open("a", encoding="utf-8") as fh:
            fh.write("[sby] tampered\n")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:sva_evidence_hash_mismatch", assessment["reasons"])

    def test_modified_evidence_document_fails_verify(self):
        path = self.write_evidence(result="PASS")
        manifest = self.manifest(sva_evidence=str(path))
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        document = json.loads(path.read_text(encoding="utf-8"))
        document["result"] = "PASS"
        document["tool"] = "forged-sby"
        path.write_text(json.dumps(document, indent=2) + "\n", encoding="utf-8")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:sva_evidence_hash_mismatch", assessment["reasons"])
        self.assertIn("config:sva_evidence_changed", assessment["reasons"])

    def test_forged_record_with_recomputed_digest_is_rejected(self):
        """A body alone cannot turn a FAIL result into PASS (issue #59)."""
        self.set_required(True)
        path = self.write_evidence(result="FAIL")
        manifest = self.manifest(sva_evidence=str(path))
        self.assertEqual(manifest["assessment"]["result"], "FAIL")
        forged = copy.deepcopy(manifest)
        record = self.evidence_record(forged)
        record["status"] = "PASS"
        record["result"] = "PASS"
        record["sha256"] = signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"})
        forged["digest"] = signoff_mod.canonical_hash(forged["body"])
        forged["assessment"] = signoff_mod.evaluate_gate(forged["body"])
        self.assertEqual(forged["assessment"]["result"], "PASS")
        self.write_fixture(forged)
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:sva_evidence_changed", assessment["reasons"])

    def test_waiver_records_reason_and_alternative(self):
        path = self.write_waiver()
        manifest = self.manifest(sva_waiver=str(path))
        sva = manifest["body"]["coverage"]["sva"]
        self.assertEqual(sva["status"], "OUT_OF_SCOPE")
        self.assertIn("assertion macros", sva["reason"])
        record = self.evidence_record(manifest)
        self.assertEqual(record["status"], "OUT_OF_SCOPE")
        self.assertIsNone(record["bundle"])
        waiver = record["waiver"]
        self.assertEqual(waiver["status"], "out-of-scope")
        self.assertEqual(waiver["reviewer"], "reviewer@example.invalid")
        self.assertIn("assertion macros", waiver["reason"])
        self.assertIn("--sva-evidence", waiver["alternative"]["procedure"])
        self.assertTrue(waiver["alternative"]["evidence"])
        self.assertEqual(waiver["design_sha256"], self.cfg.netlist_sha256)
        self.assertEqual(waiver["sha256"], signoff_mod.bytes_sha256(path.read_bytes()))
        self.assertEqual(manifest["assessment"]["result"], "PASS")
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_required_waiver_alone_is_not_a_pass(self):
        self.set_required(True)
        path = self.write_waiver()
        manifest = self.manifest(sva_waiver=str(path))
        assessment = manifest["assessment"]
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 1)
        self.assertIn("sva_evidence_waiver_not_accepted", assessment["reasons"])
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "FAIL")

    def test_invalid_evidence_and_waiver_documents_are_config_errors(self):
        for index, override in enumerate((
                {"result": "MAYBE"},
                {"generated_at": "not-a-date"},
                {"log": "../outside.log"},
                {"design": "another_design"},
                {"kind": "wrong"},
                {"schema_version": 2},
                {"tool": ""})):
            with self.subTest(case=index):
                path = self.write_evidence(**override)
                with self.assertRaises(ConfigError):
                    self.manifest(sva_evidence=str(path))
        for index, override in enumerate((
                {"status": "accepted"},
                {"reviewer": "  "},
                {"reason": ""},
                {"alternative": {"procedure": "x", "evidence": ""}},
                {"alternative": "run sby"},
                {"design": "another_design"},
                {"design_sha256": "0" * 64},
                {"kind": "wrong"},
                {"schema_version": 2})):
            with self.subTest(waiver=index):
                path = self.write_waiver(**override)
                with self.assertRaises(ConfigError):
                    self.manifest(sva_waiver=str(path))
        with redirect_stderr(io.StringIO()):
            self.assertEqual(cli_mod.report_error(
                ConfigError("invalid sva evidence: bad status")), 2)

    def test_stale_waiver_is_rejected_by_verify(self):
        path = self.write_waiver()
        manifest = self.manifest(sva_waiver=str(path))
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        with path.open("a", encoding="utf-8") as fh:
            fh.write("\n")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any(reason.startswith("config:sva_waiver")
                            for reason in assessment["reasons"]),
                        assessment["reasons"])

    def test_cli_json_and_exit_contract(self):
        parser = cli_mod.build_parser()
        args = parser.parse_args(["signoff", "design.toml",
                                  "--sva-evidence", "sva.json",
                                  "--sva-waiver", "waiver.json"])
        self.assertEqual((args.sva_evidence, args.sva_waiver),
                         ("sva.json", "waiver.json"))
        plain = parser.parse_args(["signoff", "design.toml"])
        self.assertIsNone(plain.sva_evidence)
        self.assertIsNone(plain.sva_waiver)
        raw = (signoff_mod.canonical(self.report) + "\n").encode("utf-8")

        def run(*extra: str) -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with patch.object(sys, "stdin", io.TextIOWrapper(io.BytesIO(raw))), \
                 patch.object(cli_mod, "_atomic_write"), \
                 patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.main(["signoff", str(self.design), "--from", "-",
                                     "--gate", "--json", *extra])
            return code, out.getvalue(), err.getvalue()

        path = self.write_evidence(result="PASS")
        self.clear()
        code, out, err = run("--sva-evidence", str(path))
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)  # exactly one JSON object on stdout
        self.assertEqual(payload["kind"], "rtllink.signoff")
        self.assertEqual(self.evidence_record(payload)["status"], "PASS")

        self.set_required(True)  # only a required declaration gates the result
        self.write_evidence(result="FAIL")
        self.clear()
        code, out, err = run("--sva-evidence", str(self.evidence_json))
        self.assertEqual((code, err), (1, ""))
        payload = json.loads(out)
        self.assertIn("sva_evidence_result_fail", payload["assessment"]["reasons"])

        self.set_required(True)
        self.clear()
        code, out, err = run()
        self.assertEqual((code, err), (1, ""))
        self.assertEqual(json.loads(out)["assessment"]["result"], "FAIL")

        bad = self.tmp / "bad-evidence.json"
        bad.write_text("{}", encoding="utf-8")
        self.clear()
        code, out, err = run("--sva-evidence", str(bad))
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("sva evidence", err)

        # verify-signoff recomputes from the checkout; one JSON, exit 0/2.
        self.write_evidence(result="PASS")
        good = self.manifest(sva_evidence=str(self.evidence_json))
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
        with self.log.open("a", encoding="utf-8") as fh:
            fh.write("cli tamper\n")
        self.commit_all()
        self.clear()
        code, out, err = verify_cli()
        self.assertEqual(code, 2)
        self.assertIn("config:sva_evidence_hash_mismatch",
                      json.loads(out)["assessment"]["reasons"])


if __name__ == "__main__":
    unittest.main()
