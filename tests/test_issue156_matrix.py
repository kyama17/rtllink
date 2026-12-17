"""issue #156 Task 3: real prim_fifo_sync parameter-sweep signoff-matrix workflow.

Covers the additive per-config ``model`` / ``gen_out`` matrix overrides, the
honest declared-skipped-audit gate, and an end-to-end real-RTL matrix fixture
under ``tests/fixtures/prim_fifo_sync_matrix``.  No Yosys is required here:
the three images are committed and pinned, ``gen --check`` runs without Lean,
and only the independent generic crosscheck uses ``lake env lean`` (skipped
when the toolchain is unavailable).

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue156_matrix -v
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod  # noqa: E402
from rtllink import config as config_mod  # noqa: E402
from rtllink import report as report_mod  # noqa: E402
from rtllink import signoff as signoff_mod  # noqa: E402
from rtllink.config import ConfigError  # noqa: E402

FIX = ROOT / "tests" / "fixtures" / "prim_fifo_sync_matrix"
DESIGN = FIX / "design.toml"
IMAGES = {
    "d2_p0": ("data/prim_fifo_sync_d2_p0.json",
              "067fda4821d70fd3ae848e57efdc1b3735ca0e4ccd04e3119579b8b131bb926b"),
    "d4_p0": ("data/prim_fifo_sync_d4_p0.json",
              "c3ca18794627d27adaff1d6c5d0cdf06da19076dde2f10c958cd7a7d0c1c38be"),
    "d2_p1": ("data/prim_fifo_sync_d2_p1.json",
              "8d24d1763dfeeabf02169eacd646d7fd4df86de015214cf94034cf13db20f9f0"),
}
MODELS = {
    "models/PrimFifoSyncD2.lean":
        "921a5453abaf9c312bfcb2bc9a7f9206f3188658fd4dddfcd8b57fcd1691b7ba",
    "models/PrimFifoSyncD4.lean":
        "967b0caf250a4cfd78b144417a77108725c17f747a810c95a37567c9ea46cc54",
    "models/PrimFifoSyncP1.lean":
        "c801466018718be2a014421243738304f82cde3b2b53178d79e332b160eb170e",
}
RTL_SYNC = "2655befe56a70ee672c2f1259a82ef2beb2adf429ed0405bcf26bea7c4de3630"
RTL_CNT = "be647efa36aa4228db8a9151ac07c83a95cdd9aef71a4488fa619a876d809fbc"
RTL_UTIL = "6c351089d10f1188c33fe1c8019b81f2159111c09ad8ac356c576045f5f719d1"
YOSYS_BIN = "7c3e3396b38c129dd7485be5a0a0f0da8e495a94c8fd486059e3bea043a588d6"
SLANG_SO = "1275fccfaa4a27552ff847bbbbd55a41fd8a07c7e0481ea6604411ac688dd1de"


def sha256(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _lake_ready() -> bool:
    if shutil.which("lake") is None:
        return False
    env = dict(os.environ)
    elan = str(Path.home() / ".elan" / "bin")
    if elan not in env.get("PATH", ""):
        env["PATH"] = f"{elan}:{env.get('PATH', '')}"
    try:
        proc = subprocess.run(["lean", "--version"], cwd=ROOT, env=env,
                              capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.SubprocessError):
        return False
    return proc.returncode == 0


def _cli(*args: object, timeout: int = 900) -> subprocess.CompletedProcess:
    env = dict(os.environ, PYTHONPATH=str(ROOT / "cli"), LAKE_JOBS="1")
    elan = str(Path.home() / ".elan" / "bin")
    if elan not in env.get("PATH", ""):
        env["PATH"] = f"{elan}:{env.get('PATH', '')}"
    return subprocess.run(
        [sys.executable, str(ROOT / "rtllink"), *map(str, args)],
        cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout)


class MatrixOverrideSchemaTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-156-matrix-schema-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)

    def write(self, body: str) -> Path:
        path = self.tmp / "design.toml"
        path.write_text(body, encoding="utf-8")
        return path

    def test_new_overrides_are_parsed_and_projected(self):
        matrix = config_mod.load_matrix(DESIGN)
        self.assertEqual([c.id for c in matrix.configs],
                         ["d2_p0", "d4_p0", "d2_p1"])
        self.assertEqual([c.gen_out for c in matrix.configs],
                         ["models/PrimFifoSyncD2.lean",
                          "models/PrimFifoSyncD4.lean",
                          "models/PrimFifoSyncP1.lean"])
        self.assertEqual([c.model for c in matrix.configs],
                         ["models/PrimFifoSyncD2.lean",
                          "models/PrimFifoSyncD4.lean",
                          "models/PrimFifoSyncP1.lean"])
        projection = matrix.configs[0].projection()
        self.assertEqual(projection["model"], "models/PrimFifoSyncD2.lean")
        self.assertEqual(projection["gen_out"], "models/PrimFifoSyncD2.lean")
        cfg = config_mod.load_config(DESIGN)
        # Pin the RTL top consistently with rtl/ prim_fifo_sync.sv,
        # scripts/build-images.sh and contract.json (PR #164 review).
        self.assertEqual(cfg.top, "prim_fifo_sync")
        self.assertIn("hierarchy -check -top prim_fifo_sync", cfg.pipeline)
        contract = json.loads((FIX / "contract.json").read_text(encoding="utf-8"))
        self.assertIn("-top prim_fifo_sync", contract["yosys_pin"]["pipeline"])
        script = (FIX / "scripts" / "build-images.sh").read_text(encoding="utf-8")
        self.assertIn("-top prim_fifo_sync", script)
        derived = signoff_mod.matrix_config(cfg, matrix.configs[1])
        self.assertEqual(derived.params["Depth"], 4)
        self.assertEqual(derived.model, (FIX / "models/PrimFifoSyncD4.lean").resolve())
        self.assertEqual(derived.gen_out, (FIX / "models/PrimFifoSyncD4.lean").resolve())
        self.assertEqual(derived.gen_out_raw, "models/PrimFifoSyncD4.lean")
        self.assertNotEqual(derived.model, cfg.model)  # base untouched
        self.assertEqual(cfg.params["Depth"], 2)

    def test_old_declaration_projection_and_digest_are_unchanged(self):
        path = self.write('''[matrix]
configs = [{ id = "d2_w8", params = { Depth = 2, Width = 8 } }]
''')
        matrix = config_mod.load_matrix(path)
        projection = matrix.configs[0].projection()
        self.assertNotIn("model", projection)
        self.assertNotIn("gen_out", projection)
        legacy = {"configs": [{
            "id": "d2_w8", "params": {"Depth": 2, "Width": 8},
            "image": None, "sha256": None, "module": None,
            "report": None, "triage": None}]}
        self.assertEqual(matrix.sha256,
                         signoff_mod.canonical_hash(legacy))

    def test_invalid_override_paths_and_keys_fail_closed(self):
        bad_cases = [
            ('model = "../outside.lean"', "must name a file inside"),
            ('gen_out = "/abs/out.lean"', "must be relative"),
            ('unknown = "x"', "unknown key"),
        ]
        for extra, message in bad_cases:
            with self.subTest(extra=extra):
                path = self.write(f'''[matrix]
configs = [{{ id = "a", params = {{ Depth = 2 }}, {extra} }}]
''')
                with self.assertRaises(ConfigError) as caught:
                    config_mod.load_matrix(path)
                self.assertIn(message, str(caught.exception))

    def test_gen_check_uses_per_config_model_without_writing(self):
        cfg = config_mod.load_config(DESIGN)
        matrix = config_mod.load_matrix(DESIGN)
        for entry in matrix.configs:
            with self.subTest(config=entry.id):
                derived = signoff_mod.matrix_config(cfg, entry)
                result = cli_mod._run_gen(derived, check=True)
                self.assertTrue(result["ok"])
                self.assertTrue(result["check"])
                self.assertEqual(result["module"], entry.module)


class FixturePinTests(unittest.TestCase):
    def test_images_models_and_rtl_are_pinned(self):
        for cid, (rel, expected) in IMAGES.items():
            with self.subTest(image=cid):
                self.assertEqual(sha256(FIX / rel), expected)
        for rel, expected in MODELS.items():
            with self.subTest(model=rel):
                self.assertEqual(sha256(FIX / rel), expected)
        self.assertEqual(sha256(FIX / "rtl/prim_fifo_sync.sv"), RTL_SYNC)
        self.assertEqual(sha256(FIX / "rtl/prim_fifo_sync_cnt.sv"), RTL_CNT)
        self.assertEqual(sha256(FIX / "rtl/prim_util_pkg.sv"), RTL_UTIL)
        script = (FIX / "scripts" / "build-images.sh").read_text(encoding="utf-8")
        self.assertIn(YOSYS_BIN, script)
        self.assertIn(SLANG_SO, script)
        self.assertIn(RTL_SYNC, script)
        self.assertIn("read_slang", script)

    def test_contract_non_claims_and_gate_are_honest(self):
        contract = json.loads((FIX / "contract.json").read_text(encoding="utf-8"))
        gates = contract["signoff"]
        self.assertEqual(gates["required_steps"],
                         ["inventory", "gen", "crosscheck"])
        self.assertEqual([s["step"] for s in gates["skipped_steps"]],
                         ["audit", "xcheck"])
        self.assertEqual(gates["required_independent_mutants"], 0)
        self.assertTrue(any("does not claim a Lean two-image equivalence" in c
                            for c in contract["non_claims"]))
        self.assertTrue(any("Yosys 0.71" in c for c in contract["non_claims"]))
        # The existing bundled #145 gate is not weakened.
        bundled = json.loads(
            (ROOT / "examples/prim_fifo_sync/contract.json").read_text(
                encoding="utf-8"))
        self.assertIn("audit", bundled["signoff"]["required_steps"])
        self.assertIs(bundled["signoff"]["lean_equivalence_required"], True)
        self.assertIs(
            bundled["signoff"]["lean_equivalence_independent_image_required"], True)
        self.assertRegex((ROOT / "pyproject.toml").read_text(encoding="utf-8"),
                         r'(?m)^version = "0\.5\.10"$')

    def test_skipped_audit_gate_is_explicit_and_unweakened_when_required(self):
        cfg = config_mod.load_config(DESIGN)
        # Build a synthetic report for the base fixture config, then evaluate
        # the gate body with and without the explicit audit skip declaration.
        steps = [
            report_mod.StepResult("inventory", report_mod.PASS,
                                  detail={"sha256": cfg.netlist_sha256}),
            report_mod.StepResult("gen", report_mod.PASS,
                                  detail={"sha256": cfg.netlist_sha256}),
            report_mod.StepResult("crosscheck", report_mod.PASS,
                                  detail={"pass": True, "ran": True, "checks": 2}),
            report_mod.StepResult("audit", report_mod.SKIP, detail={}),
            report_mod.StepResult("xcheck", report_mod.SKIP, detail={}),
        ]
        report = report_mod.build_report(cfg, steps)
        body = signoff_mod.build_manifest(
            cfg, report, report_sha256="0" * 64)["body"]
        self.assertEqual(signoff_mod.evaluate_gate(body)["result"], "PASS")
        # Removing the machine-readable audit skip must fail closed.
        undeclared = json.loads(json.dumps(body))
        undeclared["gates"]["skipped_steps"] = [
            s for s in undeclared["gates"]["skipped_steps"]
            if s["step"] != "audit"]
        self.assertIn("undeclared_skip:audit",
                      signoff_mod.evaluate_gate(undeclared)["reasons"])
        # Making audit required while it is still skipped is a mismatch.
        required = json.loads(json.dumps(body))
        required["gates"]["required_steps"].append("audit")
        self.assertIn("skip_declaration_mismatch:audit",
                      signoff_mod.evaluate_gate(required)["reasons"])
        # A required-audit report with a failed audit still fails as before.
        failed_body = json.loads(json.dumps(body))
        failed_body["gates"]["skipped_steps"] = [
            s for s in failed_body["gates"]["skipped_steps"]
            if s["step"] != "audit"]
        failed_body["gates"]["required_steps"].append("audit")
        failed_body["decisions"] = [
            {**d, "status": "FAIL"} if d["step"] == "audit" else d
            for d in failed_body["decisions"]]
        reasons = signoff_mod.evaluate_gate(failed_body)["reasons"]
        self.assertTrue(any("required_step_failed:audit" in r or
                            "skip_declaration_mismatch:audit" in r
                            for r in reasons), reasons)


class MatrixWorkflowTests(unittest.TestCase):
    """Runs the real signoff-matrix once on the committed real-RTL fixture."""

    @classmethod
    def setUpClass(cls):
        if not _lake_ready():
            raise unittest.SkipTest("lean/lake unavailable for generic crosscheck")
        cls.tmp = Path(tempfile.mkdtemp(prefix="rtllink-156-matrix-out-"))
        cls.out = cls.tmp / "out"
        cls.proc = _cli("signoff-matrix", DESIGN, "--out-dir", cls.out, "--json")
        cls.payload = None
        if cls.proc.returncode == 0 and cls.proc.stdout.strip():
            try:
                cls.payload = json.loads(cls.proc.stdout)
            except json.JSONDecodeError:
                cls.payload = None

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def test_signoff_matrix_passes_without_polluting_fixture(self):
        self.assertEqual(self.proc.returncode, 0,
                         self.proc.stdout[-2000:] + self.proc.stderr[-2000:])
        self.assertIsNotNone(self.payload)
        self.assertEqual(self.payload["kind"], "rtllink.signoff-matrix")
        self.assertEqual(self.payload["assessment"], {
            "policy": "matrix-v1", "result": "PASS", "reasons": []})
        self.assertEqual([c["id"] for c in self.payload["body"]["configs"]],
                         ["d2_p0", "d4_p0", "d2_p1"])
        for entry in self.payload["body"]["configs"]:
            self.assertEqual(entry["assessment"]["result"], "PASS")
            self.assertEqual(entry["assessment"]["reasons"], [])
        for cid in ("d2_p0", "d4_p0", "d2_p1"):
            manifest = json.loads(
                (self.out / cid / "signoff.json").read_text(encoding="utf-8"))
            body = manifest["body"]
            self.assertEqual(body["gates"]["required_steps"],
                             ["inventory", "gen", "crosscheck"])
            self.assertEqual([s["step"] for s in body["gates"]["skipped_steps"]],
                             ["audit", "xcheck"])
            decisions = {d["step"]: d for d in body["decisions"]}
            self.assertEqual(decisions["audit"]["status"], "SKIP")
            self.assertFalse(decisions["inventory"]["ran"] is False)
            self.assertFalse((FIX / "report.json").exists())
            self.assertFalse((FIX / "signoff.json").exists())

    def test_verify_matrix_passes_and_is_single_json(self):
        self.assertEqual(self.proc.returncode, 0,
                         self.proc.stderr[-1000:])
        proc = _cli("verify-matrix", DESIGN, "--out-dir", self.out, "--json")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["assessment"]["result"], "PASS")

    def test_verify_matrix_detects_manifest_tamper(self):
        tampered = self.tmp / "tampered"
        shutil.copytree(self.out, tampered)
        path = tampered / "d4_p0" / "signoff.json"
        doc = json.loads(path.read_text(encoding="utf-8"))
        doc["body"]["pins"]["netlist"]["sha256"] = "0" * 64
        path.write_text(json.dumps(doc), encoding="utf-8")
        proc = _cli("verify-matrix", DESIGN, "--out-dir", tampered, "--json")
        self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
        self.assertIn("matrix_assessment_mismatch:d4_p0", proc.stdout)

    def test_verify_matrix_detects_matrix_declaration_tamper(self):
        text = DESIGN.read_text(encoding="utf-8").replace(
            'model = "models/PrimFifoSyncD4.lean"',
            'model = "models/PrimFifoSyncD2.lean"', 1)
        altered = self.tmp / "altered.toml"
        # Keep the fixture directory context for relative paths by reading the
        # declaration directly; verify_matrix only needs the parsed matrix.
        altered.write_text(text, encoding="utf-8")
        cfg = config_mod.load_config(DESIGN)
        altered_matrix = config_mod.load_matrix(altered)
        self.assertNotEqual(altered_matrix.sha256,
                            config_mod.load_matrix(DESIGN).sha256)
        assessment = signoff_mod.verify_matrix(altered_matrix, self.out, cfg)
        self.assertEqual(assessment["result"], "FAIL")
        self.assertIn("config:matrix_declaration_mismatch",
                      assessment["reasons"])


if __name__ == "__main__":
    unittest.main()
