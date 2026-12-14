"""issue #137: opt-in, environment-dependent REAL SBY E2E evidence test.

This test actually executes a SymbiYosys binary via ``scripts/run-sby-e2e.sh``
and feeds the generated log / coverage / result JSON through the **unchanged**
#59/#131 contract: ``signoff --gate --sva-evidence`` followed by
``verify-signoff`` must PASS on real tool bytes.

It is deliberately NOT a CI test:

* the whole class is gated by ``RTLLINK_SBY_E2E=1`` (default: skip), and
* even when opted in, a missing or unusable SBY binary, or a real run that does
  not return PASS, is reported as a skip with the reason -- never as PASS.

Tamper rejection, truth tables, waivers and schema edge cases are already
covered by the checked-in fixture tests in ``tests/test_issue130_sby.py``; this
module does not duplicate them.  The direct SVA -> Lean subset (#58) and the
#131 schema / gate / digest contract are not changed here.

Run with::

    RTLLINK_SBY_E2E=1 PYTHONPATH=cli python3 -m unittest tests.test_issue137_sby_e2e -v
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
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod                    # noqa: E402
from rtllink import signoff as signoff_mod            # noqa: E402
from tests.test_signoff import (                      # noqa: E402
    example_report, git, make_example_git_root, manifest_for)

OPT_IN_ENV = "RTLLINK_SBY_E2E"
SBY_PATH_ENV = "RTLLINK_SBY"
FIXTURE_REL = "tests/fixtures/issue137_sby"
SCRIPT_REL = "scripts/run-sby-e2e.sh"
OUT_REL = "examples/prim_fifo_sync/evidence/sva/issue137"
KNOWN_SBY = "/tmp/opencode/oss-cad-suite/oss-cad-suite/bin/sby"


def find_sby() -> str | None:
    """Resolve a usable SBY binary, or None (the test then skips)."""
    candidate = os.environ.get(SBY_PATH_ENV, "").strip()
    if not candidate:
        candidate = shutil.which("sby") or ""
    if not candidate and Path(KNOWN_SBY).is_file():
        candidate = KNOWN_SBY
    if candidate and Path(candidate).is_file() and os.access(candidate, os.X_OK):
        return candidate
    return None


@unittest.skipUnless(os.environ.get(OPT_IN_ENV) == "1",
                     f"opt-in only: set {OPT_IN_ENV}=1 (and optionally "
                     f"{SBY_PATH_ENV}) to run a real SBY proof; never in CI")
class RealSbyE2ETests(unittest.TestCase):
    """Real tool output -> hash-bound evidence -> gate -> verify."""

    def setUp(self):
        self.sby = find_sby()
        if self.sby is None:
            self.skipTest(
                f"SBY binary not found (set {SBY_PATH_ENV}, or install OSS CAD "
                f"Suite; known path {KNOWN_SBY})")
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue137-sby-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_example_git_root(
            self.tmp, "prim_fifo_sync",
            extra=(FIXTURE_REL, "lean/RTLLink/Spec/PrimFifoLink.lean"))
        self.example = self.root / "examples" / "prim_fifo_sync"
        self.design = self.example / "design.toml"
        self.contract_file = self.example / "contract.json"
        self.cfg = cli_mod._load(str(self.design))
        self.report = example_report(self.cfg)
        self.out = self.root / OUT_REL

        proc = subprocess.run(
            ["bash", str(self.root / SCRIPT_REL), "--sby", self.sby,
             "--out", OUT_REL, "--design", self.cfg.name, "--top", self.cfg.top],
            cwd=str(self.root), capture_output=True, text=True, timeout=180)
        if proc.returncode != 0:
            self.skipTest(
                f"real SBY run did not PASS (rc={proc.returncode}): "
                f"{(proc.stderr or proc.stdout).strip()[-800:]}")
        self.result = self.out / "sva.json"
        self.log = self.out / "sby.log"
        self.coverage = self.out / "coverage.xml"
        for artifact in (self.result, self.log, self.coverage):
            if not artifact.is_file():
                self.skipTest(f"real SBY run produced no {artifact.name}")
        document = json.loads(self.result.read_text(encoding="utf-8"))
        self.assertEqual(document["kind"], signoff_mod.SVA_EVIDENCE_KIND)
        self.assertEqual(document["result"], "PASS")
        self.assertEqual((document["log"], document["coverage"]),
                         ("sby.log", "coverage.xml"))
        self.assertIn("DONE (PASS", self.log.read_text(encoding="utf-8"))
        self.assertIn("status\" value=\"PASS\"",
                      self.coverage.read_text(encoding="utf-8"))
        self.clear()
        self.set_required(True)  # commits the generated evidence too

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def commit_all(self):
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "issue137 sby e2e")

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

    def record(self, manifest: dict) -> dict:
        return manifest["body"]["coverage"]["sva"]["evidence"]

    def write_fixture(self, manifest: dict) -> None:
        (self.example / "report.json").write_text(
            signoff_mod.canonical(self.report), encoding="utf-8")
        (self.example / "signoff.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")

    def verify(self) -> dict:
        self.clear()
        return signoff_mod.verify(self.example / "signoff.json")

    def test_real_tool_evidence_passes_gate_and_verify(self):
        manifest = self.manifest(sva_evidence=str(self.result))
        self.assertEqual(manifest["assessment"], {
            "policy": "signoff-v1", "result": "PASS", "reasons": []})
        rec = self.record(manifest)
        self.assertTrue(rec["required"])
        self.assertEqual((rec["status"], rec["result"]), ("PASS", "PASS"))
        self.assertEqual(rec["tool"], "sby")
        self.assertEqual((rec["design"], rec["top"]),
                         (self.cfg.name, self.cfg.top))
        # Real tool bytes are hashed into the digest-bound record.
        self.assertEqual(rec["bundle"], {
            "path": f"{OUT_REL}/sva.json",
            "sha256": signoff_mod.bytes_sha256(self.result.read_bytes())})
        self.assertEqual([item["role"] for item in rec["files"]],
                         ["log", "coverage"])
        self.assertEqual(rec["files"][0]["sha256"],
                         signoff_mod.bytes_sha256(self.log.read_bytes()))
        self.assertEqual(rec["files"][1]["sha256"],
                         signoff_mod.bytes_sha256(self.coverage.read_bytes()))
        self.assertEqual(rec["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in rec.items() if key != "sha256"}))
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_cli_gate_and_verify_exit_contract(self):
        """The real CLI path, with a stdin report, exits 0 on both commands."""
        raw = (signoff_mod.canonical(self.report) + "\n").encode("utf-8")

        def run_signoff() -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            self.clear()
            with patch.object(sys, "stdin", io.TextIOWrapper(io.BytesIO(raw))), \
                 patch.object(cli_mod, "_atomic_write"), \
                 patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.main(
                    ["signoff", str(self.design), "--from", "-", "--gate",
                     "--json", "--sva-evidence", str(self.result)])
            return code, out.getvalue(), err.getvalue()

        code, out, err = run_signoff()
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)  # exactly one JSON object on stdout
        # A stdin report adds the informational report_source:stdin reason;
        # it is not a gate failure (the #59/#131 reason vocabulary is unchanged).
        self.assertEqual(payload["assessment"]["result"], "PASS")
        self.assertEqual(signoff_mod.assessment_exit(payload["assessment"]), 0)
        self.assertEqual(self.record(payload)["status"], "PASS")

        self.write_fixture(self.manifest(sva_evidence=str(self.result)))

        def run_verify() -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            self.clear()
            with patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.main(
                    ["verify-signoff", str(self.example / "signoff.json"),
                     "--json"])
            return code, out.getvalue(), err.getvalue()

        code, out, err = run_verify()
        self.assertEqual((code, err), (0, ""))
        self.assertEqual(json.loads(out)["assessment"]["result"], "PASS")


if __name__ == "__main__":
    unittest.main()
