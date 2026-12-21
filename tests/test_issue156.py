"""issue #156 Task 1: independent second frontend image (sv2v + read_verilog).

This test pins the sv2v v0.0.13 + Yosys 0.71 ``read_verilog`` flow, the
tool/input SHA-256 pins and the byte-unmodified OpenTitan RTL inputs, checks
that the generated 49-cell ``prim_fifo_sync_sv2v`` image/model/config pass
``gen --check`` and ``check --no-write --no-report`` (independent Python +
Lean ``#eval`` probe crosscheck) and direct ``crosscheck --json``, and verifies
that the existing frozen image, two slang images, contract frozen hashes and
version declarations stay unchanged (additive only).

No second frontend run is required by default: the heavy reproduction script
is opt-in via ``RTLLINK_REPRO_SV2V=1``.  The checked-in image, model, config
and evidence are validated directly.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue156 -v
"""

from __future__ import annotations

import collections
import hashlib
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

EX = ROOT / "examples" / "prim_fifo_sync"
UP = ROOT / "external" / "opentitan" / "upstream" / "hw" / "ip" / "prim" / "rtl"
IMAGE_C = EX / "data" / "prim_fifo_sync_sv2v_unmodified.json"
GEN_C = EX / "gen" / "PrimFifoSyncSv2v.lean"
CFG_C = EX / "design.sv2v.toml"
SCRIPT = ROOT / "scripts" / "build-prim-fifo-sync-sv2v-image.sh"
EVIDENCE = EX / "evidence" / "sv2v"
CROSSCHECK_JSON = EVIDENCE / "crosscheck.json"

IMAGE_B = EX / "data" / "prim_fifo_sync_slang_unmodified.json"
IMAGE_A = EX / "data" / "prim_fifo_sync_indep_unmodified.json"
IMAGE_FROZEN = EX / "data" / "prim_fifo_d2_w8.json"

SHA_C = "ba518a83a4f702f3b04da8ad329418b1597086362ff489497b2f2826aadb4497"
SHA_MODEL_C = "26f80266707869c695b2b9610b04e8d0171e1fe91e3ee1edbd3d680db6ff712d"
SHA_B = "3329472a20db4574a1b48e34fe8484b8b73d9ad4aab973fb97f09936a7ec9cea"
SHA_A = "041a735ca1551d79e250701a7f369ff8f809b863b39e7660b3f9013b28b26968"
SHA_FROZEN = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"

SV2V_ZIP_SHA = "552799a1d76cd177b9b4cc63a3e77823a3d2a6eb4ec006569288abeff28e1ff8"
SV2V_BIN_SHA = "b80a8ac6212aa72a196d9d6129cda35f16dbfa799ec61848c46321f845b6b635"
YOSYS_BIN_SHA = "7c3e3396b38c129dd7485be5a0a0f0da8e495a94c8fd486059e3bea043a588d6"
COUNT_PKG_SHA = "8e465ed25b7d59f29faf0f315243a774cf0e50d178ec2068d8c71983cb2f18df"

RTL_SHA = {
    "prim_fifo_sync.sv": "2655befe56a70ee672c2f1259a82ef2beb2adf429ed0405bcf26bea7c4de3630",
    "prim_fifo_sync_cnt.sv": "be647efa36aa4228db8a9151ac07c83a95cdd9aef71a4488fa619a876d809fbc",
    "prim_util_pkg.sv": "6c351089d10f1188c33fe1c8019b81f2159111c09ad8ac356c576045f5f719d1",
}
CENSUS_C = {
    "$add": 5, "$adff": 3, "$and": 7, "$dff": 1, "$eq": 3, "$mul": 2,
    "$mux": 11, "$neg": 2, "$not": 9, "$or": 1, "$shift": 2,
    "$shiftx": 1, "$sub": 2,
}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def cli(*args: object, timeout: int = 600) -> subprocess.CompletedProcess:
    env = dict(os.environ, PYTHONPATH=str(ROOT / "cli"))
    elan = str(Path.home() / ".elan" / "bin")
    if elan not in env.get("PATH", ""):
        env["PATH"] = f"{elan}:{env.get('PATH', '')}"
    env["LAKE_JOBS"] = "1"
    return subprocess.run(
        [sys.executable, str(ROOT / "rtllink"), *map(str, args)],
        cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout,
    )


class ToolAndInputPinTests(unittest.TestCase):
    def test_reproducer_script_pins_tools_and_flow_without_patch_or_shim(self):
        self.assertTrue(SCRIPT.is_file())
        self.assertTrue(os.access(SCRIPT, os.X_OK))
        text = SCRIPT.read_text(encoding="utf-8")
        for token in (
                "sv2v v0.0.13", SV2V_ZIP_SHA, SV2V_BIN_SHA, YOSYS_BIN_SHA,
                "Yosys 0.71+164", COUNT_PKG_SHA,
                "d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e",
                SHA_C, "read_verilog", "chparam", "Secure 0",
                r"delete t:\$scopeinfo",
                "rename prim_fifo_sync prim_fifo_sync_sv2v",
                "setundef -zero"):
            self.assertIn(token, text)
        for name, pin in RTL_SHA.items():
            self.assertIn(pin, text, name)
        # No patch / vbits shim / repository RTL rewrite: the only extra
        # upstream file is the unmodified prim_count_pkg.sv fetched into the
        # gitignored build directory with its own SHA pin.
        self.assertNotIn("patch -p1", text)
        self.assertNotIn("external/opentitan/shim", text)
        self.assertNotIn("shims/prim_util_pkg.sv", text)

    def test_evidence_logs_commands_versions_and_rtl_sha(self):
        for name in ("sv2v.log", "sv2v_yosys.log", "rtl_unmodified.sha256",
                     "tool_binaries.sha256", "tools_and_inputs.txt",
                     "crosscheck.json"):
            self.assertTrue((EVIDENCE / name).is_file(), name)
        sv2v_log = (EVIDENCE / "sv2v.log").read_text(encoding="utf-8")
        self.assertIn("sv2v -I external/opentitan/upstream/hw/ip/prim/rtl",
                      sv2v_log)
        self.assertIn("-D SYNTHESIS --top=prim_fifo_sync", sv2v_log)
        self.assertIn("examples/prim_fifo_sync/build/sv2v/prim_count_pkg.sv",
                      sv2v_log)
        self.assertIn("external/opentitan/upstream/hw/ip/prim/rtl/prim_util_pkg.sv",
                      sv2v_log)
        yosys_log = (EVIDENCE / "sv2v_yosys.log").read_text(encoding="utf-8")
        self.assertIn("Yosys 0.71+164", yosys_log)
        self.assertIn("Executing Verilog-2005 frontend: "
                      "examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v",
                      yosys_log)
        self.assertIn("read_verilog -sv "
                      "examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v",
                      yosys_log)
        self.assertIn("rename prim_fifo_sync prim_fifo_sync_sv2v", yosys_log)
        self.assertNotIn("ERROR", yosys_log)
        inputs = (EVIDENCE / "tools_and_inputs.txt").read_text(encoding="utf-8")
        for token in (SV2V_ZIP_SHA, SV2V_BIN_SHA, YOSYS_BIN_SHA,
                      COUNT_PKG_SHA, SHA_C):
            self.assertIn(token, inputs)
        tool_lines = (EVIDENCE / "tool_binaries.sha256").read_text(
            encoding="utf-8").splitlines()
        self.assertIn(f"{SV2V_BIN_SHA}  sv2v", tool_lines)
        self.assertIn(f"{YOSYS_BIN_SHA}  yosys", tool_lines)
        rtl_lines = (EVIDENCE / "rtl_unmodified.sha256").read_text(
            encoding="utf-8").splitlines()
        for name, pin in RTL_SHA.items():
            self.assertIn(
                f"{pin}  external/opentitan/upstream/hw/ip/prim/rtl/{name}",
                rtl_lines)

    def test_rtl_bytes_are_unmodified_upstream(self):
        for name, pin in RTL_SHA.items():
            self.assertEqual(sha256(UP / name), pin, name)
        for name in ("prim_fifo_sync.sv", "prim_fifo_sync_cnt.sv"):
            self.assertEqual((EX / "rtl" / name).read_bytes(),
                             (UP / name).read_bytes(), name)
        # The upstream function-return syntax that defeated direct
        # read_verilog -sv is what sv2v converts rather than us patching.
        self.assertIn("return result;", (UP / "prim_util_pkg.sv").read_text())
        self.assertIn("logic [Depth-1:0][Width-1:0] storage;",
                      (UP / "prim_fifo_sync.sv").read_text())


class ImageAndConfigTests(unittest.TestCase):
    def test_new_image_sha_module_census_and_distinctness(self):
        self.assertEqual(sha256(IMAGE_C), SHA_C)
        for other, pin in ((IMAGE_FROZEN, SHA_FROZEN), (IMAGE_B, SHA_B),
                           (IMAGE_A, SHA_A)):
            self.assertEqual(sha256(other), pin)
            self.assertNotEqual(sha256(other), SHA_C)
        text = IMAGE_C.read_text(encoding="utf-8")
        blob = json.loads(text)
        self.assertEqual(list(blob["modules"]), ["prim_fifo_sync_sv2v"])
        mod = blob["modules"]["prim_fifo_sync_sv2v"]
        cells = mod["cells"]
        self.assertEqual(len(cells), 49)
        census = collections.Counter(cell["type"] for cell in cells.values())
        self.assertEqual(dict(census), CENSUS_C)
        # Secure=1 stubs and metadata cells must not leak into the netlist.
        self.assertNotIn("prim_count", text)
        self.assertNotIn("prim_flop", text)
        self.assertNotIn("$scopeinfo", census)

    def test_config_and_generated_model_are_pinned(self):
        self.assertEqual(sha256(GEN_C), SHA_MODEL_C)
        model = GEN_C.read_text(encoding="utf-8")
        self.assertIn("Generated by cli/rtllink/emit_generic.py", model)
        self.assertIn("namespace RTLLink.Spec.Gen.PrimFifoSyncSv2v", model)
        self.assertIn(f"-- image sha256: {SHA_C}", model)
        self.assertIn("module: prim_fifo_sync_sv2v", model)
        self.assertIn("-- cells: 49 ", model)
        self.assertIn("def probe ", model)
        self.assertIn("def probeInit ", model)

        text = CFG_C.read_text(encoding="utf-8")
        for token in (
                'emitter = "generic"',
                'top = "prim_fifo_sync_sv2v"',
                'frontend = "yosys"',
                "shims = []",
                "blackbox = []",
                SHA_C,
                IMAGE_C.name,
                "prim_fifo_sync_sv2v",
                "sv2v", "sv2v v0.0.13", "read_verilog -sv",
                SV2V_BIN_SHA, "Yosys 0.71+164",
                "delete t:$scopeinfo",
                "rename prim_fifo_sync prim_fifo_sync_sv2v"):
            self.assertIn(token, text)
        # Sources are the byte-unmodified RTL pair, and no shim is declared.
        self.assertIn(
            'sources = ["rtl/prim_fifo_sync.sv", "rtl/prim_fifo_sync_cnt.sv"]',
            text)
        self.assertNotIn("shims/prim_util_pkg.sv", text)
        self.assertNotIn("external/opentitan/shim", text)

    def test_existing_frozen_inputs_evidence_and_version_unchanged(self):
        contract = json.loads((EX / "contract.json").read_text(encoding="utf-8"))
        for rel, expected in (contract.get("frozen_hashes") or {}).items():
            self.assertEqual(sha256(ROOT / rel), expected, rel)
        evidence = json.loads(
            (EX / "evidence" / "lean" / "independent.json").read_text(
                encoding="utf-8"))
        self.assertEqual([item["sha256"] for item in evidence["images"]],
                         [SHA_B, SHA_A])
        self.assertEqual(sha256(IMAGE_B), SHA_B)
        self.assertEqual(sha256(IMAGE_A), SHA_A)
        # Version declarations stay v0.5.15 (additive Task 1 only).
        pyproject = (ROOT / "pyproject.toml").read_text(encoding="utf-8")
        self.assertRegex(pyproject, r'(?m)^version = "0\.5\.15"$')
        lakefile = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
        self.assertIn('version = "0.5.15"', lakefile)
        init = (ROOT / "cli" / "rtllink" / "__init__.py").read_text(
            encoding="utf-8")
        self.assertRegex(init, r'__version__\s*=\s*["\']0\.5\.15["\']')

    def test_docs_record_measured_frontend_path_and_non_claim(self):
        docs = "\n".join(
            (ROOT / rel).read_text(encoding="utf-8")
            for rel in ("docs/cell_coverage.md", "docs/SIGNOFF.md", "README.md"))
        self.assertIn(IMAGE_C.name, docs)
        self.assertIn(SHA_C, docs)
        self.assertIn("sv2v v0.0.13", docs)
        self.assertIn("Task 2", docs)
        # The frontend-independence *proof* is explicitly still not achieved.
        self.assertTrue(
            "frontend 独立性の**証明**は\n未達" in docs
            or "frontend-independent **proof** is not achieved" in docs
            or "frontend-independent proof" in docs,
            "docs must state that Task 2 frontend-equivalence proof is not yet done")


class IntegrationTests(unittest.TestCase):
    def test_gen_check_and_check_no_write_with_crosscheck(self):
        gen = cli("gen", CFG_C, "--check")
        self.assertEqual(gen.returncode, 0, gen.stdout + gen.stderr)
        self.assertIn("check ok", gen.stdout)
        self.assertIn("cells=49", gen.stdout)
        self.assertEqual(sha256(GEN_C), SHA_MODEL_C)

        # --no-report keeps the example's checked-in doc-number baseline
        # intact (these configs pin the new image, not the frozen 49-cell
        # design.toml report input).
        check = cli("check", CFG_C, "--no-write", "--no-report")
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        self.assertIn("crosscheck   PASS", check.stdout)
        self.assertIn("inventory    PASS", check.stdout)
        self.assertIn("gen          PASS", check.stdout)
        self.assertIn("audit        SKIP", check.stdout)

    def test_crosscheck_cli_passes_with_independent_python_and_lean_probe(self):
        proc = cli("crosscheck", CFG_C, "--json")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        result = json.loads(proc.stdout)
        self.assertIs(result["pass"], True)
        self.assertEqual(result["status"], "PASS")
        self.assertEqual(result["script"], "crosscheck/generic")
        self.assertEqual(result["module"], "prim_fifo_sync_sv2v")
        self.assertEqual(result["vectors"], 2)
        self.assertEqual(result["checks"], 2)
        self.assertEqual(result["failures"], [])
        self.assertGreaterEqual(result["probe_runs"], 1)
        self.assertEqual(sha256(IMAGE_C), SHA_C)
        saved = json.loads(CROSSCHECK_JSON.read_text(encoding="utf-8"))
        self.assertIs(saved["pass"], True)
        self.assertEqual(saved["status"], "PASS")
        self.assertEqual(saved["script"], "crosscheck/generic")
        self.assertGreaterEqual(saved["probe_runs"], 1)

    @unittest.skipUnless(os.environ.get("RTLLINK_REPRO_SV2V") == "1",
                         "set RTLLINK_REPRO_SV2V=1 to re-run sv2v + Yosys")
    def test_reproducer_script_rebuilds_the_pinned_image(self):
        proc = subprocess.run([str(SCRIPT)], cwd=ROOT, capture_output=True,
                              text=True, timeout=300)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(sha256(IMAGE_C), SHA_C)


if __name__ == "__main__":
    unittest.main()
