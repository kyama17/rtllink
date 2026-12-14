"""issue #136: opt-in timing breakdown for the 21-bit bv_decide strategy.

No Lean process is started in this module: the real N=8..128 measurements are
recorded in ``docs/benchmark_scale.md``.  Here the script's dry-run path, the
profiler/differential parsers and the #134 hash/tamper/verify contract are
exercised with a mocked Lean transcript and a committed mini-checkout.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue136 -v
"""

from __future__ import annotations

import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))
sys.path.insert(0, str(ROOT / "scripts"))

import bvdecide_large as bl          # noqa: E402
from rtllink import cli as cli_mod   # noqa: E402
from rtllink import report as report_mod  # noqa: E402
from rtllink import signoff as signoff_mod  # noqa: E402

from tests.test_issue130_bvbench import (  # noqa: E402
    canonical, example_report, git, make_root,
)

SCRIPT_REL = "scripts/bvdecide_large.py"
AXIOM = "bvdecide_prefix_o_0__control_copy0._native.bv_decide.ax_1_5"
PROFILE = """\
cumulative profiling times:
\telaboration 1.5s
\tparsing 100ms
\ttactic execution 1.8e+00s
\ttype checking 9.9e+02s
"""


def fake_lean(lean_path: Path, timeout_s: float) -> tuple[int, float, str]:
    """Deterministic stand-in for ``lake env lean`` (never touches a solver)."""
    text = lean_path.read_text(encoding="utf-8")
    if "skipKernelTC" in text:
        return 0, 1.5, "# no-kernel-tc diagnostic\n" + PROFILE
    if "rw [BitVec.and_comm]" in text:
        return 0, 1.0, "# no-sat diagnostic\n" + PROFILE
    return 0, 2.0, (f"'RTLLink.Spec.Gen.BvDecideScale.bvdecide_prefix_o_0__control_copy0' "
                    f"depends on axioms: [propext, Classical.choice, Quot.sound, "
                    f"{AXIOM}]\n" + PROFILE)


class ParserTests(unittest.TestCase):
    def test_parse_profile_handles_ms_s_and_scientific_notation(self):
        parsed = bl.parse_profile(PROFILE)
        self.assertEqual(parsed, {
            "elaboration": 1.5, "parsing": 0.1,
            "tactic execution": 1.8, "type checking": 990.0,
        })
        self.assertEqual(bl.parse_profile("no profiler here"), {})

    def test_control_variants_keep_obligations_and_only_change_proofs(self):
        text = bl.render_lean("Demo", {
            "obligations": [{"name": "bvdecide_c_control_copy0", "cone": "c",
                             "role": "control", "copy": 0, "atom_width": 4}]},
            design="d", top="t", source="s")
        variants = bl.control_variants(text)
        self.assertIn("  bv_decide", text)
        self.assertNotIn("debug.skipKernelTC", text)
        self.assertIn("rw [BitVec.and_comm]", variants["no_sat"])
        self.assertNotIn("  bv_decide", variants["no_sat"])
        self.assertIn("set_option debug.skipKernelTC true", variants["no_kernel_tc"])
        self.assertIn("  bv_decide", variants["no_kernel_tc"])
        for variant in variants.values():
            self.assertIn("theorem bvdecide_c_control_copy0", variant)

    def test_timing_breakdown_labels_estimates_and_rejects_noise(self):
        breakdown = bl.timing_breakdown(
            10.0, {"elaboration": 2.0},
            {"no_sat_wall_s": 4.0, "no_kernel_tc_wall_s": 9.0})
        self.assertEqual(breakdown["estimated_sat_tactic_s"], 6.0)
        self.assertIsNone(breakdown["estimated_lrat_kernel_s"])  # below 10% noise
        self.assertEqual(breakdown["bottleneck"], "estimated_sat_tactic_s")
        self.assertIn("cumulative", breakdown["note"])
        plain = bl.timing_breakdown(3.0, {"elaboration": 2.0}, {})
        self.assertEqual(plain["bottleneck"], "elaboration_s")
        self.assertNotIn("estimated_sat_tactic_s", plain)


class ScriptTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue136-"))
        self.addCleanup(lambda: __import__("shutil").rmtree(
            self.tmp, ignore_errors=True))
        self.root = make_root(self.tmp)

    def evidence(self, out: str) -> dict:
        return json.loads((self.root / out / "bvdecide_large.json").read_text())

    def run_script(self, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(self.root / SCRIPT_REL), *args],
            cwd=str(self.root), capture_output=True, text=True, timeout=120)

    def test_dry_run_keeps_no_timing_and_no_lean(self):
        proc = self.run_script("--n", "8", "--out", "evidence/bvdecide/scale")
        self.assertEqual(proc.returncode, 0, proc.stderr[-500:])
        doc = self.evidence("evidence/bvdecide/scale")
        self.assertNotIn("timing", doc)
        self.assertIs(doc["kernel_checked"], False)
        self.assertIs(doc["scale"]["lean_executed"], False)
        self.assertNotIn("  bv_decide",
                         (self.root / doc["path"]).read_text()[:200])

    def test_timing_flags_require_execute_and_not_fixture(self):
        for args in (("--n", "8", "--profile"),
                     ("--n", "8", "--timing-control"),
                     ("--fixture", "--execute", "--profile"),
                     ("--fixture", "--execute", "--timing-control")):
            with self.subTest(args=args):
                proc = self.run_script(*args, "--out", "evidence/bvdecide/bad")
                self.assertEqual(proc.returncode, 2)
                self.assertIn("bvdecide_large:", proc.stderr)
                self.assertEqual(proc.stdout, "")

    def test_mocked_execute_records_real_shape_timing_and_diagnostics(self):
        out = "evidence/bvdecide/scale"
        with patch.object(bl, "ROOT", self.root), \
                patch.object(bl, "run_lean", side_effect=fake_lean):
            code = bl.main(["--n", "8", "--execute", "--profile",
                            "--timing-control", "--out", str(self.root / out)])
        self.assertEqual(code, 0)
        doc = self.evidence(out)
        self.assertIs(doc["kernel_checked"], True)
        self.assertIs(doc["scale"]["lean_executed"], True)
        self.assertEqual(doc["scale"]["lean_exit"], 0)
        self.assertIn(AXIOM, doc["axioms"])
        timing = doc["timing"]
        self.assertEqual(timing["wall_s"], 2.0)
        self.assertEqual(timing["profile_s"], {
            "elaboration_s": 1.5, "parsing_s": 0.1,
            "tactic_execution_s": 1.8, "type_checking_s": 990.0})
        self.assertEqual(timing["diagnostics_s"], {
            "no_sat_wall_s": 1.0, "no_kernel_tc_wall_s": 1.5})
        self.assertEqual(timing["estimated_sat_tactic_s"], 1.0)
        self.assertEqual(timing["estimated_lrat_kernel_s"], 0.5)
        self.assertIn(timing["bottleneck"],
                      ("estimated_sat_tactic_s", "import_elaboration_baseline_s"))
        self.assertEqual(timing["diagnostics_exit"],
                         {"no_sat": 0, "no_kernel_tc": 0})
        for name in ("no_sat", "no_kernel_tc"):
            self.assertTrue((self.root / out / "timing" / f"{name}.lean").is_file())
            self.assertTrue((self.root / out / "timing" / f"{name}.txt").is_file())
        self.assertIn("not a netlist step equivalence", " ".join(doc["non_claims"]))


class SignoffTests(unittest.TestCase):
    """The #134 mechanism still binds, rejects tampering and verifies."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue136-verify-"))
        self.addCleanup(lambda: __import__("shutil").rmtree(
            self.tmp, ignore_errors=True))
        self.root = make_root(self.tmp)
        self.example = self.root / "examples" / "prim_fifo_sync"
        self.cfg = cli_mod._load(str(self.example / "design.toml"))
        self.report = example_report(self.cfg)
        proc = subprocess.run(
            [sys.executable, str(self.root / SCRIPT_REL), "--fixture",
             "--design", self.cfg.name, "--top", self.cfg.top,
             "--out", "evidence/bvdecide/fixture"],
            cwd=str(self.root), capture_output=True, text=True, timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stderr[-500:])
        self.evidence = self.root / "evidence/bvdecide/fixture/bvdecide_large.json"
        self.commit()

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def commit(self):
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "issue136 evidence")

    def manifest(self) -> dict:
        self.clear()
        raw = canonical(self.report).encode("utf-8")
        return signoff_mod.build_manifest(
            self.cfg, self.report,
            report_sha256=signoff_mod.bytes_sha256(raw),
            bv_decide_proof=signoff_mod.load_bv_decide_proof(
                self.evidence, self.cfg, self.root))

    def verify(self) -> dict:
        self.clear()
        return signoff_mod.verify(self.example / "signoff.json")

    def write(self, manifest: dict):
        (self.example / "report.json").write_text(
            canonical(self.report), encoding="utf-8")
        (self.example / "signoff.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")

    def test_bundle_is_hash_bound_and_tamper_is_rejected(self):
        manifest = self.manifest()
        record = manifest["body"]["evidence"]["bv_decide"]
        self.assertEqual(manifest["assessment"]["result"], "PASS")
        self.assertIn("bv_decide_fixture", manifest["assessment"]["reasons"])
        self.assertEqual(record["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"}))
        self.assertEqual(record["bundle"]["sha256"],
                         signoff_mod.bytes_sha256(self.evidence.read_bytes()))
        self.write(manifest)
        self.commit()
        self.assertEqual(self.verify()["result"], "PASS")

        with self.evidence.open("a", encoding="utf-8") as handle:
            handle.write("\n")
        self.commit()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any("bv_decide" in reason for reason
                            in assessment["reasons"]), assessment["reasons"])

    def test_cli_verify_signoff_round_trip(self):
        manifest = self.manifest()
        self.write(manifest)
        self.commit()
        out, err = io.StringIO(), io.StringIO()
        with patch("sys.stdout", out), patch("sys.stderr", err):
            code = cli_mod.main(["verify-signoff",
                                 str(self.example / "signoff.json"), "--json"])
        self.assertEqual((code, err.getvalue()), (0, ""))
        self.assertEqual(json.loads(out.getvalue())["assessment"]["result"], "PASS")

        lean = self.root / "evidence/bvdecide/fixture/BvDecideScale.lean"
        with lean.open("a", encoding="utf-8") as handle:
            handle.write("\n-- issue136 tamper\n")
        self.commit()
        self.clear()
        out, err = io.StringIO(), io.StringIO()
        with patch("sys.stdout", out), patch("sys.stderr", err):
            code = cli_mod.main(["verify-signoff",
                                 str(self.example / "signoff.json"), "--json"])
        self.assertEqual(code, 2)
        self.assertIn("config:bv_decide_sha256_mismatch",
                      json.loads(out.getvalue())["assessment"]["reasons"])


if __name__ == "__main__":
    unittest.main()
