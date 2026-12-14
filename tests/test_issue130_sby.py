"""issue #130 step 2: real RTL assertions enter the gate as hash-bound SBY evidence.

Fixtures only: no SBY / Sci binary is executed and no checked-in example is
changed.  The small SBY config, SVA file, log, coverage summary and result JSON
under ``tests/fixtures/issue130_sby/`` are copied into a temporary committed
checkout; the tests read those bytes to check that the gate requires, accepts
and rejects-tampering external evidence.  The direct SVA -> Lean lowering stays
the #58 subset fixture and is never claimed to prove a real RTL assertion.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue130_sby -v
"""

from __future__ import annotations

import io
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod                    # noqa: E402
from rtllink import signoff as signoff_mod            # noqa: E402
from rtllink.config import ConfigError                # noqa: E402
from tests.test_signoff import (                      # noqa: E402
    example_report, git, make_example_git_root, manifest_for)

FIXTURE = ROOT / "tests" / "fixtures" / "issue130_sby"
FIXTURE_RESULT = FIXTURE / "sby_d2_w8" / "sva.json"
FIXTURE_LOG = FIXTURE / "sby_d2_w8" / "sby.log"
FIXTURE_COVERAGE = FIXTURE / "sby_d2_w8" / "coverage.dat"
EVIDENCE_REL = Path("evidence/sva/issue130")
RESULT_REL = "examples/prim_fifo_sync/evidence/sva/issue130/sby_d2_w8/sva.json"
RESULT_NAME = "sby_d2_w8/sva.json"
LOG_NAME = "sby_d2_w8/sby.log"


class Issue130ExternalEvidenceTests(unittest.TestCase):
    """#59 external evidence, applied to real RTL assertions (#130 step 2)."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue130-sby-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_example_git_root(
            self.tmp, "prim_fifo_sync",
            ("lean/RTLLink/Spec/PrimFifoLink.lean",))
        self.example = self.root / "examples" / "prim_fifo_sync"
        self.design = self.example / "design.toml"
        self.contract_file = self.example / "contract.json"
        self.cfg = cli_mod._load(str(self.design))
        self.report = example_report(self.cfg)
        # Use the checked-in fixture bytes verbatim, not generated evidence.
        self.evidence_dir = self.example / EVIDENCE_REL
        shutil.copytree(FIXTURE, self.evidence_dir)
        self.result = self.evidence_dir / RESULT_NAME
        self.log = self.evidence_dir / LOG_NAME
        self.coverage = self.evidence_dir / "sby_d2_w8" / "coverage.dat"
        document = json.loads(self.result.read_text(encoding="utf-8"))
        self.assertEqual(document["kind"], signoff_mod.SVA_EVIDENCE_KIND)
        self.assertEqual((document["log"], document["coverage"]),
                         ("sby.log", "coverage.dat"))
        self.clear()
        self.commit_all()

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def commit_all(self):
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "issue130 sby fixture")

    def set_required(self, flag=True):
        contract = json.loads(self.contract_file.read_text(encoding="utf-8"))
        contract["signoff"]["sva_evidence_required"] = flag
        self.contract_file.write_text(
            json.dumps(contract, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        self.commit_all()
        self.clear()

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

    def record(self, manifest: dict) -> dict:
        return manifest["body"]["coverage"]["sva"]["evidence"]

    def variant_result(self, name: str, **overrides) -> Path:
        document = json.loads(FIXTURE_RESULT.read_text(encoding="utf-8"))
        document.update(overrides)
        path = self.result.parent / name
        path.write_text(json.dumps(document, indent=2, ensure_ascii=False) + "\n",
                        encoding="utf-8")
        self.commit_all()
        return path

    def test_gate_requires_external_evidence_when_declared(self):
        self.set_required(True)
        manifest = self.manifest()
        assessment = manifest["assessment"]
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 1)
        self.assertIn("sva_evidence_missing", assessment["reasons"])
        self.assertEqual(self.record(manifest)["status"], "MISSING")
        self.assertIn("--sva-evidence",
                      "\n".join(signoff_mod.gate_hints(assessment["reasons"])))
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "FAIL")

    def test_fixture_evidence_is_accepted_and_hash_bound(self):
        self.set_required(True)
        manifest = self.manifest(sva_evidence=str(self.result))
        self.assertEqual(manifest["assessment"], {
            "policy": "signoff-v1", "result": "PASS", "reasons": []})
        rec = self.record(manifest)
        self.assertTrue(rec["required"])
        self.assertEqual(rec["status"], "PASS")
        self.assertEqual(rec["result"], "PASS")
        self.assertEqual(rec["tool"], "sby")
        self.assertEqual((rec["design"], rec["top"]),
                         ("prim_fifo_sync", "prim_fifo_sync"))
        self.assertEqual(rec["generated_at"], "2026-12-08T00:00:00Z")
        # The bundle and every referenced file hash the checked-in fixture bytes.
        self.assertEqual(rec["bundle"], {
            "path": RESULT_REL,
            "sha256": signoff_mod.bytes_sha256(FIXTURE_RESULT.read_bytes())})
        self.assertEqual([item["role"] for item in rec["files"]],
                         ["log", "coverage"])
        self.assertEqual(rec["files"][0]["sha256"],
                         signoff_mod.bytes_sha256(FIXTURE_LOG.read_bytes()))
        self.assertEqual(rec["files"][1]["sha256"],
                         signoff_mod.bytes_sha256(FIXTURE_COVERAGE.read_bytes()))
        self.assertEqual(rec["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in rec.items() if key != "sha256"}))
        self.assertEqual(manifest["body"]["coverage"]["sva"]["status"],
                         "EXTERNAL_EVIDENCE")
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_evidence_is_additive_when_not_required(self):
        manifest = self.manifest(sva_evidence=str(self.result))
        self.assertEqual(manifest["assessment"]["result"], "PASS")
        rec = self.record(manifest)
        self.assertFalse(rec["required"])
        self.assertEqual(rec["status"], "PASS")
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_result_truth_table(self):
        self.set_required(True)
        for result, verdict, code, reason in (
                ("PASS", "PASS", 0, None),
                ("FAIL", "FAIL", 1, "sva_evidence_result_fail"),
                ("UNKNOWN", "UNRESOLVED", 3, "sva_evidence_unresolved"),
                ("TIMEOUT", "UNRESOLVED", 3, "sva_evidence_unresolved"),
                ("ERROR", "UNRESOLVED", 3, "sva_evidence_unresolved")):
            with self.subTest(result=result):
                path = self.variant_result(f"sva_{result.lower()}.json",
                                           result=result)
                manifest = self.manifest(sva_evidence=str(path))
                assessment = manifest["assessment"]
                self.assertEqual(assessment["result"], verdict)
                self.assertEqual(signoff_mod.assessment_exit(assessment), code)
                if reason:
                    self.assertIn(reason, assessment["reasons"])
                else:
                    self.assertEqual(assessment["reasons"], [])

    def test_tampered_log_is_rejected_by_verify(self):
        self.set_required(True)
        manifest = self.manifest(sva_evidence=str(self.result))
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        with self.log.open("a", encoding="utf-8") as fh:
            fh.write("[sby] tampered\n")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:sva_evidence_hash_mismatch", assessment["reasons"])

    def test_tampered_result_document_is_rejected_by_verify(self):
        manifest = self.manifest(sva_evidence=str(self.result))
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        document = json.loads(self.result.read_text(encoding="utf-8"))
        document["tool"] = "forged-sby"
        self.result.write_text(
            json.dumps(document, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:sva_evidence_hash_mismatch", assessment["reasons"])
        self.assertIn("config:sva_evidence_changed", assessment["reasons"])

    def test_forged_record_with_recomputed_digest_is_rejected(self):
        """A recomputed digest cannot promote a FAIL fixture result to PASS."""
        self.set_required(True)
        path = self.variant_result("sva_fail.json", result="FAIL")
        manifest = self.manifest(sva_evidence=str(path))
        self.assertEqual(manifest["assessment"]["result"], "FAIL")
        forged = json.loads(json.dumps(manifest))
        rec = self.record(forged)
        rec["status"] = "PASS"
        rec["result"] = "PASS"
        rec["sha256"] = signoff_mod.canonical_hash(
            {key: value for key, value in rec.items() if key != "sha256"})
        forged["digest"] = signoff_mod.canonical_hash(forged["body"])
        forged["assessment"] = signoff_mod.evaluate_gate(forged["body"])
        self.assertEqual(forged["assessment"]["result"], "PASS")
        self.write_fixture(forged)
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:sva_evidence_changed", assessment["reasons"])

    def test_origin_mismatch_is_a_config_error(self):
        path = self.variant_result("sva_other.json", design="another_design")
        with self.assertRaises(ConfigError) as caught:
            self.manifest(sva_evidence=str(path))
        self.assertIn("sva_evidence_origin_mismatch", str(caught.exception))

    def test_cli_gate_and_verify_exit_contract(self):
        parser = cli_mod.build_parser()
        args = parser.parse_args(["signoff", "design.toml",
                                  "--sva-evidence", "sva.json"])
        self.assertEqual(args.sva_evidence, "sva.json")
        self.assertIsNone(parser.parse_args(["signoff", "design.toml"]).sva_evidence)
        raw = (signoff_mod.canonical(self.report) + "\n").encode("utf-8")

        def run(*extra: str) -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with patch.object(sys, "stdin", io.TextIOWrapper(io.BytesIO(raw))), \
                 patch.object(cli_mod, "_atomic_write"), \
                 patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.main(["signoff", str(self.design), "--from", "-",
                                     "--gate", "--json", *extra])
            return code, out.getvalue(), err.getvalue()

        self.set_required(True)
        code, out, err = run()
        self.assertEqual((code, err), (1, ""))
        payload = json.loads(out)  # exactly one JSON object
        self.assertEqual(payload["kind"], "rtllink.signoff")
        self.assertIn("sva_evidence_missing", payload["assessment"]["reasons"])
        self.assertIn("--sva-evidence", "\n".join(payload["hints"]))

        self.clear()
        code, out, err = run("--sva-evidence", str(self.result))
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)
        self.assertEqual(self.record(payload)["status"], "PASS")

        fail_path = self.variant_result("sva_fail.json", result="FAIL")
        self.clear()
        code, out, err = run("--sva-evidence", str(fail_path))
        self.assertEqual((code, err), (1, ""))
        self.assertIn("sva_evidence_result_fail",
                      json.loads(out)["assessment"]["reasons"])

        good = self.manifest(sva_evidence=str(self.result))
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

    def test_docs_describe_the_real_rtl_external_proof_path(self):
        guide = (ROOT / "docs" / "guides" / "sva-specifications.md").read_text(
            encoding="utf-8")
        for needle in ("Proving real RTL assertions", "--sva-evidence",
                       "sva_evidence_required", "verify-signoff",
                       "tests/fixtures/issue130_sby/"):
            self.assertIn(needle, guide)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("hash-bound external proof evidence", readme)
        signoff_doc = (ROOT / "docs" / "SIGNOFF.md").read_text(encoding="utf-8")
        self.assertIn("実 RTL assertion の外部証明経路", signoff_doc)
        self.assertIn("tests/fixtures/issue130_sby/", signoff_doc)


if __name__ == "__main__":
    unittest.main()
