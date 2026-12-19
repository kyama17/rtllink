"""issue #187: TCB spec manifest, checker identity, and replay transcripts.

Unit tests are Lean-free: manifests use a fixture report and patched
``_lean_info`` / subprocess calls so they are deterministic with or without a
Lean installation.  The real proof replay runs in CI's ``lean-proof`` job.
"""
from __future__ import annotations

import copy
import hashlib
import io
import json
import re
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))
sys.path.insert(0, str(ROOT / "scripts"))

from rtllink import checker as checker_mod          # noqa: E402
from rtllink import cli as cli_mod                  # noqa: E402
from rtllink import report as report_mod            # noqa: E402
from rtllink import signoff as signoff_mod          # noqa: E402
from rtllink.config import ConfigError               # noqa: E402
import kernel_replay as replay_mod                   # noqa: E402

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
DESIGN = EXAMPLE / "design.toml"

EXPECTED_TCB_IDS = {
    "TCB-YOSYS-JSON",
    "TCB-PATCH-SHIM",
    "TCB-EMITTER-P1-P9",
    "TCB-KERNEL",
    "TCB-LEAN-EQUIV",
    "TCB-FRONTEND-EQUIV",
    "TCB-CLR-CONDITION",
    "TCB-SPEC-CONNECTION",
    "TCB-BV-DECIDE",
    "TCB-SVA-LEAN",
}

FIXED_LEAN = {
    "toolchain": "leanprover/lean4:v4.36.0",
    "version": "Lean (version 4.36.0, test, Release)",
    "lake": "Lake version 5.0.0-src+test (Lean version 4.36.0)",
    "binary_path": "/opt/lean/bin/lean",
    "binary_sha256": "a" * 64,
    "kernel_variant": "lean-standard",
    "identity_command": "lean --version",
    "replay": {
        "tool": "scripts/kernel_replay.py",
        "schema_version": 1,
        "kind": "rtllink.kernel-replay",
        "command": "python3 scripts/kernel_replay.py <proof-path> --output <transcript.json>",
        "scope": "recorded measurement; verify-signoff stage 2 does not re-execute or re-derive this field",
    },
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_cfg():
    return cli_mod._load(DESIGN)


def fixture_report(cfg) -> dict:
    detail = {
        "vacuity_status": "OK",
        "vacuity_ok": True,
        "mutants_killed": 5,
        "mutants_total": 5,
        "mutants_evaluated": 5,
        "mutants_unknown": 0,
        "mutants": [
            {"file": name, "killed": True, "status": "fail"}
            for name in ("mutant_0.lean", "mutant_1.lean", "mutant_2.lean",
                         "indep_count_mod_depth.lean", "indep_write_head.lean")
        ],
        "axioms": {
            "ok": True,
            "custom_axioms": [],
            "native_decide": False,
            "bv_decide": False,
            "bv_decide_allowed": False,
        },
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


def default_lean_equiv(cfg):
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


def fixture_dir(tmp: Path, manifest: dict, report: dict) -> Path:
    tmp.mkdir(parents=True, exist_ok=True)
    (tmp / "design.toml").write_text(
        DESIGN.read_text(encoding="utf-8"), encoding="utf-8")
    (tmp / "report.json").write_text(
        signoff_mod.canonical(report), encoding="utf-8")
    (tmp / "signoff.json").write_text(
        json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8")
    return tmp


class TcbSpecRegistryTests(unittest.TestCase):
    def test_all_expected_ids_are_registered_with_canonical_spec_hashes(self):
        registry = signoff_mod.TCB_SPEC_REGISTRY
        self.assertEqual(set(registry), EXPECTED_TCB_IDS)
        for identifier, entry in sorted(registry.items()):
            with self.subTest(identifier=identifier):
                self.assertEqual(entry["id"], identifier)
                self.assertEqual(entry["version"], "1")
                for key in ("guarantees", "non_guarantees", "assumptions"):
                    self.assertIsInstance(entry[key], list)
                    self.assertTrue(entry[key])
                    self.assertTrue(all(isinstance(item, str) and item
                                        for item in entry[key]))
                body = {key: value for key, value in entry.items()
                        if key != "spec_sha256"}
                self.assertEqual(entry["spec_sha256"],
                                 signoff_mod.canonical_hash(body))
                self.assertRegex(entry["spec_sha256"], r"^[0-9a-f]{64}$")
        self.assertEqual(
            signoff_mod.TCB_SPEC_REGISTRY_SHA256,
            signoff_mod.canonical_hash(registry))

    def test_kernel_spec_is_honest_about_consistency_and_verified_kernels(self):
        kernel = signoff_mod.TCB_SPEC_REGISTRY["TCB-KERNEL"]
        guarantees = " ".join(kernel["guarantees"])
        non = " ".join(kernel["non_guarantees"]).lower()
        assumptions = " ".join(kernel["assumptions"])
        self.assertIn("kernel", guarantees.lower())
        self.assertIn("type-check", guarantees.lower())
        self.assertIn("KERNEL_TYPECHECKED", guarantees)
        self.assertIn("consistency or soundness", non)
        self.assertIn("implementation bugs", non)
        self.assertIn("verified kernel", non)
        self.assertIn("no verified kernel is integrated", non)
        self.assertIn("trusted assumptions", assumptions)

    def test_projection_covers_every_registered_id_and_rejects_unknown(self):
        projected = signoff_mod.project_tcb_spec(
            [{"id": identifier} for identifier in sorted(EXPECTED_TCB_IDS)])
        self.assertEqual(projected["schema_version"], 1)
        self.assertEqual(projected["registry_sha256"],
                         signoff_mod.TCB_SPEC_REGISTRY_SHA256)
        self.assertEqual([entry["id"] for entry in projected["entries"]],
                         sorted(EXPECTED_TCB_IDS))
        self.assertEqual(projected["entries"][0],
                         signoff_mod.TCB_SPEC_REGISTRY[
                             sorted(EXPECTED_TCB_IDS)[0]])
        with self.assertRaises(ConfigError) as caught:
            signoff_mod.project_tcb_spec([{"id": "TCB-NOT-REGISTERED"}])
        self.assertIn("tcb_spec_unknown_id", str(caught.exception))

    def test_manifest_projects_tcb_spec_without_changing_existing_tcb(self):
        cfg = load_cfg()
        report = fixture_report(cfg)
        with patch.object(signoff_mod, "_lean_info",
                          return_value=copy.deepcopy(FIXED_LEAN)):
            manifest = manifest_for(cfg, report)
        body = manifest["body"]
        ids = [entry["id"] for entry in body["tcb"]]
        self.assertGreaterEqual(len(ids), 4)
        self.assertEqual(ids[:4], ["TCB-YOSYS-JSON", "TCB-PATCH-SHIM",
                                   "TCB-EMITTER-P1-P9", "TCB-KERNEL"])
        self.assertIn("TCB-LEAN-EQUIV", ids)
        spec = body["tcb_spec"]
        self.assertEqual(spec["schema_version"], 1)
        self.assertEqual(spec["registry_sha256"],
                         signoff_mod.TCB_SPEC_REGISTRY_SHA256)
        self.assertEqual([entry["id"] for entry in spec["entries"]],
                         sorted(set(ids)))
        for entry in spec["entries"]:
            self.assertEqual(entry, signoff_mod.TCB_SPEC_REGISTRY[entry["id"]])
        self.assertEqual(manifest["digest"],
                         signoff_mod.canonical_hash(body))
        # Removing tcb_spec changes the digest: it is inside the body.
        without = copy.deepcopy(manifest)
        del without["body"]["tcb_spec"]
        self.assertNotEqual(signoff_mod.canonical_hash(without["body"]),
                            manifest["digest"])
        self.assertEqual(
            signoff_mod.evaluate_gate(body),
            signoff_mod.evaluate_gate(without["body"]))


class TcbSpecVerifyTests(unittest.TestCase):
    def setUp(self):
        self.cfg = load_cfg()
        self.report = fixture_report(self.cfg)
        self.lean_patch = patch.object(
            signoff_mod, "_lean_info", return_value=copy.deepcopy(FIXED_LEAN))
        self.lean_patch.start()
        self.addCleanup(self.lean_patch.stop)
        self.manifest = manifest_for(self.cfg, self.report)
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue187-"))
        self.dir = fixture_dir(self.tmp, self.manifest, self.report)
        self.config_patch = patch.object(
            signoff_mod, "load_config", return_value=self.cfg)
        self.config_patch.start()
        self.addCleanup(self.config_patch.stop)

    def write_and_verify(self, manifest: dict) -> dict:
        (self.dir / "signoff.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        return signoff_mod.verify(self.dir / "signoff.json")

    def test_valid_manifest_verifies_with_tcb_spec(self):
        assessment = signoff_mod.verify(self.dir / "signoff.json")
        self.assertEqual(assessment, self.manifest["assessment"])
        self.assertEqual(assessment["result"], "PASS")

    def test_tcb_spec_schema_tampering_is_detected(self):
        cases = []
        bad = copy.deepcopy(self.manifest)
        bad["body"]["tcb_spec"]["entries"][0]["guarantees"][0] += " tamper"
        cases.append((bad, "config:tcb_spec_entry_mismatch:"))
        bad = copy.deepcopy(self.manifest)
        bad["body"]["tcb_spec"]["entries"][0]["spec_sha256"] = "0" * 64
        cases.append((bad, "config:tcb_spec_sha256_mismatch:"))
        bad = copy.deepcopy(self.manifest)
        bad["body"]["tcb_spec"]["registry_sha256"] = "0" * 64
        cases.append((bad, "config:tcb_spec_registry_mismatch"))
        bad = copy.deepcopy(self.manifest)
        del bad["body"]["tcb_spec"]["entries"][0]
        cases.append((bad, "config:tcb_spec_missing_entry:"))
        bad = copy.deepcopy(self.manifest)
        bad["body"]["tcb_spec"]["entries"].append(
            copy.deepcopy(signoff_mod.TCB_SPEC_REGISTRY["TCB-BV-DECIDE"]))
        cases.append((bad, "config:tcb_spec_unexpected_entry:TCB-BV-DECIDE"))
        bad = copy.deepcopy(self.manifest)
        bad["body"]["tcb_spec"]["entries"][0]["id"] = "TCB-UNKNOWN"
        cases.append((bad, "config:tcb_spec_unknown_id:TCB-UNKNOWN"))
        bad = copy.deepcopy(self.manifest)
        bad["body"]["tcb_spec"]["schema_version"] = 99
        cases.append((bad, "config:tcb_spec_invalid"))
        for tampered, reason in cases:
            with self.subTest(reason=reason):
                tampered["digest"] = signoff_mod.canonical_hash(tampered["body"])
                assessment = self.write_and_verify(tampered)
                self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
                self.assertTrue(any(item.startswith(reason)
                                    for item in assessment["reasons"]),
                                assessment["reasons"])

    def test_unknown_referenced_tcb_id_is_detected(self):
        tampered = copy.deepcopy(self.manifest)
        tampered["body"]["tcb"].append({"id": "TCB-UNKNOWN", "description": "x"})
        tampered["digest"] = signoff_mod.canonical_hash(tampered["body"])
        assessment = self.write_and_verify(tampered)
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:tcb_spec_unknown_id:TCB-UNKNOWN",
                      assessment["reasons"])

    def test_prefield_manifest_without_tcb_spec_is_backward_compatible(self):
        legacy = copy.deepcopy(self.manifest)
        del legacy["body"]["tcb_spec"]
        legacy["digest"] = signoff_mod.canonical_hash(legacy["body"])
        legacy["assessment"] = signoff_mod.evaluate_gate(legacy["body"])
        assessment = self.write_and_verify(legacy)
        self.assertEqual(assessment, legacy["assessment"])
        self.assertEqual(assessment["result"], "PASS")
        self.assertFalse(any("tcb_spec" in reason
                             for reason in assessment.get("reasons", [])))

    def test_tcb_spec_removal_without_recomputed_digest_is_detected(self):
        legacy = copy.deepcopy(self.manifest)
        del legacy["body"]["tcb_spec"]
        assessment = self.write_and_verify(legacy)
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:digest_mismatch", assessment["reasons"])


class CheckerIdentityTests(unittest.TestCase):
    def tearDown(self):
        signoff_mod._lean_info.cache_clear()

    def test_lean_info_keeps_existing_fields_and_adds_replay_identity(self):
        signoff_mod._lean_info.cache_clear()
        with tempfile.TemporaryDirectory(prefix="rtllink-lean-info-") as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text(
                "leanprover/lean4:v4.36.0\n", encoding="utf-8")
            identity = {
                "binary_path": "/opt/lean/bin/lean",
                "binary_sha256": "b" * 64,
                "resolution": "lean --print-prefix",
                "version": "Lean (version 4.36.0, test, Release)",
                "kernel_variant": "lean-standard",
                "identity_command": "lean --version",
            }
            with patch.object(signoff_mod, "_command_line",
                              side_effect=["Lean (version 4.36.0, test, Release)",
                                           "Lake version 5.0.0-test"]), \
                 patch.object(checker_mod, "lean_identity",
                              return_value=identity) as resolved:
                info = signoff_mod._lean_info(root)
            resolved.assert_called_once()
            self.assertEqual(info["toolchain"], "leanprover/lean4:v4.36.0")
            self.assertEqual(info["version"],
                             "Lean (version 4.36.0, test, Release)")
            self.assertEqual(info["lake"], "Lake version 5.0.0-test")
            self.assertEqual(info["binary_path"], "/opt/lean/bin/lean")
            self.assertEqual(info["binary_sha256"], "b" * 64)
            self.assertEqual(info["kernel_variant"], "lean-standard")
            self.assertEqual(info["identity_command"], "lean --version")
            self.assertEqual(info["replay"]["tool"], "scripts/kernel_replay.py")
            self.assertEqual(info["replay"]["kind"], "rtllink.kernel-replay")
            self.assertEqual(info["replay"]["schema_version"], 1)
            self.assertIn("stage 2", info["replay"]["scope"])

    def test_lean_absent_is_honest_and_deterministic(self):
        signoff_mod._lean_info.cache_clear()
        with tempfile.TemporaryDirectory(prefix="rtllink-lean-absent-") as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text(
                "leanprover/lean4:v4.36.0\n", encoding="utf-8")
            with patch.object(signoff_mod, "_command_line",
                              return_value="unknown"), \
                 patch.object(checker_mod.shutil, "which", return_value=None):
                first = signoff_mod._lean_info(root)
                second = signoff_mod._lean_info(root)
        self.assertEqual(first, second)
        self.assertEqual(first["toolchain"], "leanprover/lean4:v4.36.0")
        self.assertEqual(first["version"], "unknown")
        self.assertEqual(first["lake"], "unknown")
        self.assertIsNone(first["binary_path"])
        self.assertIsNone(first["binary_sha256"])
        self.assertEqual(first["kernel_variant"], "unknown")
        self.assertEqual(first["replay"]["kind"], "rtllink.kernel-replay")

    def test_identity_resolves_prefix_and_hashes_real_file(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-identity-") as tmp:
            root = Path(tmp) / "root"
            prefix = Path(tmp) / "toolchain"
            (prefix / "bin").mkdir(parents=True)
            real_bin = prefix / "bin" / "lean"
            real_bin.write_bytes(b"real-lean-binary")
            root.mkdir()
            proxy = root / "lean-proxy"
            proxy.write_bytes(b"proxy")

            def fake_run(command, cwd, capture_output, timeout):
                if command[1] == "--print-prefix":
                    return SimpleNamespace(
                        returncode=0, stdout=(str(prefix) + "\n").encode(),
                        stderr=b"")
                if command[1] == "--version":
                    return SimpleNamespace(
                        returncode=0,
                        stdout=b"Lean (version 4.36.0, test, Release)\n",
                        stderr=b"")
                raise AssertionError(command)

            with patch.object(checker_mod.subprocess, "run", side_effect=fake_run):
                identity = checker_mod.lean_identity(root,
                                                     lean_executable=str(proxy))
            self.assertEqual(identity["binary_path"], str(real_bin))
            self.assertEqual(identity["binary_sha256"],
                             hashlib.sha256(b"real-lean-binary").hexdigest())
            self.assertEqual(identity["kernel_variant"], "lean-standard")
            self.assertEqual(identity["resolution"], "lean --print-prefix")
            self.assertEqual(identity["version"],
                             "Lean (version 4.36.0, test, Release)")

    def test_identity_falls_back_and_handles_unreadable_binary(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-identity-fb-") as tmp:
            root = Path(tmp)
            binary = root / "lean"
            binary.write_bytes(b"fallback-binary")
            with patch.object(checker_mod.subprocess, "run",
                              side_effect=OSError("cannot run")):
                # Version is supplied so only --print-prefix is attempted and
                # fails; the fallback is the resolved path with a real hash.
                identity = checker_mod.lean_identity(
                    root, lean_executable=str(binary),
                    version="Lean (version 4.36.0, test, Release)")
            self.assertEqual(identity["binary_path"], str(binary))
            self.assertEqual(identity["binary_sha256"],
                             hashlib.sha256(b"fallback-binary").hexdigest())
            self.assertEqual(identity["kernel_variant"], "lean-standard")
            self.assertEqual(identity["resolution"], "which")
        with patch.object(checker_mod.shutil, "which", return_value=None):
            missing = checker_mod.lean_identity(Path("."), version="unknown")
        self.assertIsNone(missing["binary_path"])
        self.assertIsNone(missing["binary_sha256"])
        self.assertEqual(missing["kernel_variant"], "unknown")

    def test_manifest_records_identity_and_digest_detects_tamper(self):
        cfg = load_cfg()
        report = fixture_report(cfg)
        with patch.object(signoff_mod, "_lean_info",
                          return_value=copy.deepcopy(FIXED_LEAN)):
            manifest = manifest_for(cfg, report)
        lean = manifest["body"]["tools"]["lean"]
        for key in ("toolchain", "version", "lake", "binary_path",
                    "binary_sha256", "kernel_variant", "identity_command",
                    "replay"):
            self.assertIn(key, lean)
        self.assertEqual(lean["binary_sha256"], FIXED_LEAN["binary_sha256"])
        # Tampering a recorded measurement without fixing the digest fails.
        tampered = copy.deepcopy(manifest)
        tampered["body"]["tools"]["lean"]["binary_sha256"] = "c" * 64
        with tempfile.TemporaryDirectory(prefix="rtllink-id-tamper-") as tmp:
            directory = fixture_dir(Path(tmp), tampered, report)
            with patch.object(signoff_mod, "load_config", return_value=cfg):
                assessment = signoff_mod.verify(directory / "signoff.json")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:digest_mismatch", assessment["reasons"])
        # Recomputing the digest yields a PASS: stage 2 deliberately does not
        # re-derive environment-dependent checker identity measurements.
        tampered["digest"] = signoff_mod.canonical_hash(tampered["body"])
        tampered["assessment"] = signoff_mod.evaluate_gate(tampered["body"])
        with tempfile.TemporaryDirectory(prefix="rtllink-id-redigest-") as tmp:
            directory = fixture_dir(Path(tmp), tampered, report)
            with patch.object(signoff_mod, "load_config", return_value=cfg):
                assessment = signoff_mod.verify(directory / "signoff.json")
        self.assertEqual(assessment["result"], "PASS")


class KernelReplayTests(unittest.TestCase):
    def make_case(self, tmp: Path):
        root = tmp / "repo"
        (root / "examples" / "proof").mkdir(parents=True)
        (root / "lean-toolchain").write_text(
            "leanprover/lean4:v4.36.0\n", encoding="utf-8")
        proof = root / "examples" / "proof" / "Demo.lean"
        proof.write_text("theorem demo : True := trivial\n", encoding="utf-8")
        prefix = tmp / "toolchain"
        (prefix / "bin").mkdir(parents=True)
        real_bin = prefix / "bin" / "lean"
        real_bin.write_bytes(b"fake-toolchain-lean")
        proxy = tmp / "fake-lean"
        proxy.write_bytes(b"fake-proxy")
        return root, proof, prefix, real_bin, proxy

    def fake_subprocess(self, prefix, *, proof_returncode=0,
                        proof_stdout=b"ok  \r\n", proof_stderr=b""):
        calls = []

        def run(command, cwd, capture_output, timeout):
            calls.append(list(command))
            if command[1] == "--print-prefix":
                return SimpleNamespace(returncode=0,
                                       stdout=(str(prefix) + "\n").encode(),
                                       stderr=b"")
            if command[1] == "--version":
                return SimpleNamespace(
                    returncode=0,
                    stdout=b"Lean (version 4.36.0, test, Release)\n",
                    stderr=b"")
            if command[-1].endswith("Demo.lean"):
                return SimpleNamespace(returncode=proof_returncode,
                                       stdout=proof_stdout,
                                       stderr=proof_stderr)
            raise AssertionError(f"unexpected command: {command!r}")
        return calls, run

    def test_transcript_schema_identity_hashes_and_output_normalization(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-replay-") as tmp:
            tmp = Path(tmp)
            root, proof, prefix, real_bin, proxy = self.make_case(tmp)
            calls, fake = self.fake_subprocess(
                prefix, proof_stdout=b"line1  \r\nline2\t\r\n\r\n",
                proof_stderr=b"warn \r\n")
            with patch.object(checker_mod.subprocess, "run", side_effect=fake):
                transcript = replay_mod.build_transcript(
                    "examples/proof/Demo.lean", root=root,
                    lean_executable=str(proxy), timeout=30)
            self.assertEqual(calls[-1], [str(proxy), "examples/proof/Demo.lean"])
            self.assertEqual(transcript["schema_version"], 1)
            self.assertEqual(transcript["kind"], "rtllink.kernel-replay")
            self.assertEqual(transcript["toolchain"],
                             "leanprover/lean4:v4.36.0")
            self.assertEqual(transcript["lean_version"],
                             "Lean (version 4.36.0, test, Release)")
            self.assertEqual(transcript["binary_path"], str(real_bin))
            self.assertEqual(transcript["binary_sha256"],
                             sha256_file(real_bin))
            self.assertEqual(transcript["kernel_variant"], "lean-standard")
            self.assertEqual(transcript["proof"], {
                "path": "examples/proof/Demo.lean",
                "sha256": sha256_file(proof),
            })
            self.assertEqual(transcript["command"],
                             [str(proxy), "examples/proof/Demo.lean"])
            self.assertEqual(transcript["exit_code"], 0)
            self.assertEqual(transcript["stdout"]["normalized"], "line1\nline2")
            self.assertEqual(transcript["stdout"]["sha256"],
                             hashlib.sha256(b"line1\nline2").hexdigest())
            self.assertEqual(transcript["stdout"]["bytes"], len(b"line1\nline2"))
            self.assertEqual(transcript["stderr"]["normalized"], "warn")
            self.assertTrue(transcript["non_claims"])
            joined = " ".join(transcript["non_claims"])
            self.assertIn("not a proof of the Lean kernel", joined)
            self.assertIn("consistency", joined)
            self.assertIn("Rocq4All", joined)
            self.assertIn("no TCB reduction", joined)

    def test_output_file_json_and_exit_code_contract(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-replay-cli-") as tmp:
            tmp = Path(tmp)
            root, proof, prefix, real_bin, proxy = self.make_case(tmp)
            out = tmp / "out" / "transcript.json"
            calls, fake = self.fake_subprocess(prefix)
            with patch.object(checker_mod.subprocess, "run", side_effect=fake):
                captured = io.StringIO()
                with redirect_stdout(captured):
                    code = replay_mod.main([
                        "examples/proof/Demo.lean", "--root", str(root),
                        "--lean", str(proxy), "--output", str(out), "--json",
                    ])
            self.assertEqual(code, 0)
            self.assertTrue(out.is_file())
            written = json.loads(out.read_text(encoding="utf-8"))
            self.assertEqual(written, json.loads(captured.getvalue()))
            self.assertEqual(written["exit_code"], 0)

    def test_nonzero_proof_exit_is_recorded_and_propagated(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-replay-fail-") as tmp:
            tmp = Path(tmp)
            root, proof, prefix, real_bin, proxy = self.make_case(tmp)
            calls, fake = self.fake_subprocess(
                prefix, proof_returncode=1, proof_stdout=b"",
                proof_stderr=b"type mismatch\n")
            with patch.object(checker_mod.subprocess, "run", side_effect=fake):
                transcript = replay_mod.build_transcript(
                    "examples/proof/Demo.lean", root=root,
                    lean_executable=str(proxy))
                with redirect_stdout(io.StringIO()):
                    code = replay_mod.main([
                        "examples/proof/Demo.lean", "--root", str(root),
                        "--lean", str(proxy),
                    ])
            self.assertEqual(transcript["exit_code"], 1)
            self.assertEqual(transcript["stderr"]["normalized"],
                             "type mismatch")
            self.assertEqual(code, 1)

    def test_missing_lean_is_honest_and_returns_config_error(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-replay-missing-") as tmp:
            tmp = Path(tmp)
            root, proof, prefix, real_bin, proxy = self.make_case(tmp)
            with patch.object(checker_mod.shutil, "which", return_value=None), \
                 patch.object(checker_mod.subprocess, "run",
                              side_effect=OSError("lean not found")), \
                 redirect_stdout(io.StringIO()):
                transcript = replay_mod.build_transcript(
                    "examples/proof/Demo.lean", root=root)
                code = replay_mod.main([
                    "examples/proof/Demo.lean", "--root", str(root),
                ])
            self.assertIsNone(transcript["binary_path"])
            self.assertIsNone(transcript["binary_sha256"])
            self.assertEqual(transcript["kernel_variant"], "unknown")
            self.assertIsNone(transcript["exit_code"])
            self.assertIn("lean execution failed", transcript["error"])
            self.assertEqual(transcript["stdout"]["normalized"], "")
            self.assertEqual(code, 2)

    def test_proof_outside_root_or_missing_is_rejected(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-replay-bounds-") as tmp:
            tmp = Path(tmp)
            root, proof, prefix, real_bin, proxy = self.make_case(tmp)
            outside = tmp / "Outside.lean"
            outside.write_text("theorem x : True := trivial\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                replay_mod.build_transcript(str(outside), root=root,
                                            lean_executable=str(proxy))
            with self.assertRaises(ValueError):
                replay_mod.build_transcript("examples/proof/Missing.lean",
                                            root=root,
                                            lean_executable=str(proxy))
            captured_err = io.StringIO()
            from contextlib import redirect_stderr
            with redirect_stderr(captured_err):
                code = replay_mod.main([
                    "examples/proof/Missing.lean", "--root", str(root)])
            self.assertEqual(code, 2)
            self.assertIn("error:", captured_err.getvalue())

    def test_normalization_is_deterministic(self):
        first = checker_mod.output_record(b"a  \r\nb\t\r\n\r\n")
        second = checker_mod.output_record("a\nb")
        self.assertEqual(first, second)
        self.assertEqual(first["normalized"], "a\nb")


class CiAndDocsContractTests(unittest.TestCase):
    def test_ci_replays_standalone_proofs_and_uploads_artifact(self):
        text = (ROOT / ".github" / "workflows" / "ci.yml").read_text(
            encoding="utf-8")
        stage = text.split("- name: Replay standalone kernel proofs", 1)[1]
        stage = stage.split("signoff-verify:", 1)[0]
        for proof in (
                "examples/prim_arbiter_ppc/evidence/lean/PrimArbiterPpcEquiv.lean",
                "examples/prim_arbiter_wide/evidence/lean/PrimArbiterWideEquiv.lean",
                "examples/prim_fifo_sync/evidence/lean/PrimFifoSyncFull.lean",
                "examples/prim_fifo_sync/evidence/lean/PrimFifoSyncFrontendEquiv.lean",
                "examples/prim_fifo_sync/evidence/lean/PrimFifoSyncClr.lean",
                "examples/prim_fifo_sync/evidence/lean/PrimFifoSyncSpecLink.lean"):
            with self.subTest(proof=proof):
                self.assertIn(proof, stage)
        self.assertIn("scripts/kernel_replay.py", stage)
        self.assertIn("uses: actions/upload-artifact@v4", stage)
        self.assertIn("name: kernel-replay-transcripts", stage)
        self.assertIn("if-no-files-found: error", stage)
        # Existing signoff artifacts are unchanged in count and names.
        self.assertEqual(
            set(re.findall(r"name:\s*(signoff-artifacts[\w-]*)", text)),
            {"signoff-artifacts", "signoff-artifacts-issue101",
             "signoff-artifacts-prim-arbiter-ppc",
             "signoff-artifacts-prim-arbiter-wide"})

    def test_docs_document_trust_layers_and_stage2_scope(self):
        signoff_doc = (ROOT / "docs" / "SIGNOFF.md").read_text(encoding="utf-8")
        for token in (
                "TCB spec manifest", "TCB_SPEC_REGISTRY", "tcb_spec",
                "registry_sha256", "spec_sha256", "pre-#187",
                "binary_sha256", "kernel_variant", "lean-standard",
                "scripts/kernel_replay.py", "rtllink.kernel-replay",
                "kernel-replay-transcripts", "KERNEL_TYPECHECKED",
                "#print axioms", "consistency", "soundness",
                "Rocq4All", "TCB 縮小", "stage 2",
                "記録された測定値"):
            with self.subTest(token=token):
                self.assertIn(token, signoff_doc)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("tcb_spec", readme)
        self.assertIn("kernel_replay.py", readme)
        self.assertIn("Rocq4All", readme)
        design = (ROOT / "docs" / "DESIGN.md").read_text(encoding="utf-8")
        self.assertIn("tcb_spec", design)
        self.assertIn("Rocq4All", design)


if __name__ == "__main__":
    unittest.main()
