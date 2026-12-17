"""issue #156 Task 4: prim_arbiter_wide graduated to two unmodified images.

This test pins the byte-unmodified OpenTitan RTL inputs (commit
d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e), the two pinned Yosys-slang
images for N=4, EnDataPort=1, DW=8, both additive generic-emitter configs /
models, the full-state / all-input Lean kernel equivalence proof and its
independent-image evidence, the contract required gate/first-image pin,
tamper rejection in signoff/verify, and that the legacy adapted-netlist
design/model/Spec/frozen hashes are unchanged.

No Yosys binary is needed.  Lean is run only by the opt-in-friendly typecheck
test when the pinned toolchain is available.
"""

from __future__ import annotations

import collections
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
from rtllink import report as report_mod  # noqa: E402
from rtllink import signoff as signoff_mod  # noqa: E402

EX = ROOT / "examples" / "prim_arbiter_wide"
UP = ROOT / "external" / "opentitan" / "upstream" / "hw" / "ip" / "prim" / "rtl"
UNMOD = EX / "rtl_unmodified"
SCRIPT = ROOT / "scripts" / "build-prim-arbiter-wide-two-images.sh"
BUILDER = ROOT / "scripts" / "build-prim-arbiter-wide-equiv-proof.py"
IMAGE_B = EX / "data" / "prim_arbiter_wide_slang_unmodified.json"
IMAGE_A = EX / "data" / "prim_arbiter_wide_indep_unmodified.json"
GEN_B = EX / "gen" / "PrimArbiterWideSlang.lean"
GEN_A = EX / "gen" / "PrimArbiterWideIndep.lean"
CFG_B = EX / "design.slang.toml"
CFG_A = EX / "design.independent.toml"
PROOF = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimArbiterWideEquiv.lean"
PROOF_COPY = EX / "evidence" / "lean" / "PrimArbiterWideEquiv.lean"
EVIDENCE_REL = "examples/prim_arbiter_wide/evidence/lean/independent.json"
EVIDENCE = ROOT / EVIDENCE_REL

SHA_B = "497726d018a655ec8adaf1b8e8364dd8a159418571a1161e1529a4b79a94b7ec"
SHA_A = "7e21df6fe1ffc8c8133351888eae5ec473c725f5148f51655762444c8869b12c"
SHA_GEN_B = "6b4e242191404d271d936a911dbda22a7c7316e840527659d3eae068a5feb308"
SHA_GEN_A = "76cfe88fbc352ea6c42fb5c1110ed42216976b17a8f7929249d107ef70c36db6"
SHA_PROOF = "8a9983e536ac2450cf4197d1ff9d66d240c8d217ee773bde8272774baf745ddd"
THEOREM = "primarbiterwide_step_eq"
MODULE = "RTLLink.Spec.Gen.PrimArbiterWideEquiv"

RTL_SHA = {
    "prim_arbiter_ppc.sv": "19ab16fc0bad6b1963360ac4b42c72f9eb9c030761c1cf652f622efd8d29f802",
    "prim_leading_one_ppc.sv": "5fd9c8bc227da9d599e6f7cdf7acf75214c7e0e776e0e30892be6fc9d71106c9",
    "prim_util_pkg.sv": "6c351089d10f1188c33fe1c8019b81f2159111c09ad8ac356c576045f5f719d1",
}
CENSUS = {
    "$aldff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
    "$mux": 12, "$or": 3, "$reduce_or": 2, "$xor": 1,
}
LEGACY_SHA = {
    "examples/prim_arbiter_wide/design.toml":
        "233ed0f2689a464ed90567cd97886a7a81265a7fc4f85294e5bdf15b36920093",
    "examples/prim_arbiter_wide/Spec.lean":
        "ed96945988ba6e2e907be84f9ab108e1518e820c3722aa36c3d8fe868df4e355",
    "examples/prim_arbiter_wide/gen/PrimArbiterPpcN4Edp1Dw8.lean":
        "1a37eedf0ba70968ef3a74cc423fbde2291b8fd21ab8607b564ebd2c3c8e867f",
    "lean/RTLLink/Spec/Gen/PrimArbiterPpcN4Edp1Dw8.lean":
        "1a37eedf0ba70968ef3a74cc423fbde2291b8fd21ab8607b564ebd2c3c8e867f",
    "examples/prim_arbiter_wide/data/prim_arbiter_ppc_n4_edp1_dw8.json":
        "8326c31769f6980f6667a74acd0c55c53dde44dc0c1342d9e04856b3d1d654f7",
    "examples/prim_arbiter_wide/data/prim_arbiter_ppc_n8_edp0_dw32.json":
        "5e2e8d482a1858b9c65e0e1ad8bbd9b79bdfd7e7a42df7ce2c434970c349fafa",
    "examples/prim_arbiter_wide/rtl/prim_arbiter_ppc.sv":
        "f3fb3fb0c9ce1c0288bdd6f3f53b8635e6a414ec68a948f8572faf6fc331a39a",
    "examples/prim_arbiter_wide/rtl/prim_leading_one_ppc.sv":
        "5fd9c8bc227da9d599e6f7cdf7acf75214c7e0e776e0e30892be6fc9d71106c9",
    "examples/prim_arbiter_wide/rtl/prim_util_pkg.sv":
        "588a39359363b4fd635518e0d889e37417a28d242bf6b8753bb64075e1d69e56",
}


def sha256(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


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
                "d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e",
                "Yosys 0.48", "Yosys 0.71", "read_slang", "slang.so",
                "rename prim_arbiter_ppc prim_arbiter_wide_slang",
                "rename prim_arbiter_ppc prim_arbiter_wide_indep",
                "setundef -zero", "EnDataPort=1", "DW=8", "N=4",
                SHA_B, SHA_A):
            self.assertIn(token, text)
        for name in ("prim_arbiter_ppc.sv", "prim_leading_one_ppc.sv",
                     "prim_util_pkg.sv"):
            self.assertIn(RTL_SHA[name], text, name)
        self.assertNotIn("patch -p1", text)
        self.assertNotIn("external/opentitan/shim", text)
        self.assertNotIn("shims/prim_util_pkg.sv", text)

    def test_rtl_bytes_are_unmodified_upstream_and_pinned(self):
        for name, pin in RTL_SHA.items():
            self.assertEqual(sha256(UP / name), pin, name)
            self.assertEqual((UNMOD / name).read_bytes(),
                             (UP / name).read_bytes(), name)
        upstream_arb = (UP / "prim_arbiter_ppc.sv").read_text(encoding="utf-8")
        self.assertIn("input        [DW-1:0]    data_i [N],", upstream_arb)
        self.assertIn("logic [DW-1:0] unused_data [N];", upstream_arb)
        self.assertIn("return result;", (UP / "prim_util_pkg.sv").read_text())
        for name in ("prim_assert.sv", "prim_flop_macros.sv",
                     "prim_assert_dummy_macros.svh",
                     "prim_assert_sec_cm.svh",
                     "prim_assert_standard_macros.svh",
                     "prim_assert_yosys_macros.svh"):
            self.assertEqual((UNMOD / name).read_bytes(),
                             (UP / name).read_bytes(), name)

    def test_evidence_logs_and_inputs_pins(self):
        out = EX / "evidence" / "independent"
        for name in ("rtl_unmodified.sha256", "tools_and_inputs.txt",
                     "read_slang.log", "read_slang_yosys071.log"):
            self.assertTrue((out / name).is_file(), name)
        rtl = (out / "rtl_unmodified.sha256").read_text(encoding="utf-8")
        for name in ("prim_arbiter_ppc.sv", "prim_leading_one_ppc.sv",
                     "prim_util_pkg.sv"):
            line = (f"{RTL_SHA[name]}  external/opentitan/upstream/"
                    f"hw/ip/prim/rtl/{name}")
            self.assertIn(line, rtl)
        tools = (out / "tools_and_inputs.txt").read_text(encoding="utf-8")
        for token in (
                "Yosys 0.48+80", "Yosys 0.71+164",
                "yosys_048_slang_sha256="
                "f3fcb2245f1b38eee77027937a6ac71aa115f0b1e6e4ea01251587595e1fce1a",
                "yosys_071_slang_sha256="
                "1275fccfaa4a27552ff847bbbbd55a41fd8a07c7e0481ea6604411ac688dd1de",
                "opentitan_commit=d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e",
                "params=N=4,EnDataPort=1,DW=8"):
            self.assertIn(token, tools)
        log_b = (out / "read_slang.log").read_text(encoding="utf-8")
        log_a = (out / "read_slang_yosys071.log").read_text(encoding="utf-8")
        self.assertIn("Yosys 0.48+80", log_b)
        self.assertIn("read_slang", log_b)
        self.assertIn("rename prim_arbiter_ppc prim_arbiter_wide_slang", log_b)
        self.assertNotIn("ERROR", log_b)
        self.assertIn("Yosys 0.71+164", log_a)
        self.assertIn("rename prim_arbiter_ppc prim_arbiter_wide_indep", log_a)
        self.assertNotIn("ERROR", log_a)

    def test_legacy_adapted_files_and_frozen_hashes_unchanged(self):
        for rel, pin in LEGACY_SHA.items():
            self.assertEqual(sha256(ROOT / rel), pin, rel)
        contract = json.loads((EX / "contract.json").read_text(encoding="utf-8"))
        for rel, expected in (contract.get("frozen_hashes") or {}).items():
            self.assertEqual(sha256(ROOT / rel), expected, rel)
        legacy = (EX / "design.toml").read_text(encoding="utf-8")
        self.assertIn('emitter = "arbiter_wide"', legacy)
        self.assertIn("data/prim_arbiter_ppc_n4_edp1_dw8.json", legacy)
        self.assertIn(LEGACY_SHA[
            "examples/prim_arbiter_wide/data/prim_arbiter_ppc_n4_edp1_dw8.json"],
            legacy)


class ImageAndConfigTests(unittest.TestCase):
    def test_two_images_are_distinct_and_pinned(self):
        self.assertEqual(sha256(IMAGE_B), SHA_B)
        self.assertEqual(sha256(IMAGE_A), SHA_A)
        self.assertNotEqual(SHA_B, SHA_A)
        for path, module in ((IMAGE_B, "prim_arbiter_wide_slang"),
                             (IMAGE_A, "prim_arbiter_wide_indep")):
            blob = json.loads(path.read_text(encoding="utf-8"))
            self.assertEqual(list(blob["modules"]), [module])
            cells = blob["modules"][module]["cells"]
            self.assertEqual(len(cells), 23)
            census = collections.Counter(c["type"] for c in cells.values())
            self.assertEqual(dict(census), CENSUS)
            self.assertIn("$aldff", census)

    def test_configs_and_generated_models_are_pinned(self):
        self.assertEqual(sha256(GEN_B), SHA_GEN_B)
        self.assertEqual(sha256(GEN_A), SHA_GEN_A)
        for cfg, image, gen, module, namespace, image_sha, gen_sha in (
                (CFG_B, IMAGE_B, GEN_B, "prim_arbiter_wide_slang",
                 "PrimArbiterWideSlang", SHA_B, SHA_GEN_B),
                (CFG_A, IMAGE_A, GEN_A, "prim_arbiter_wide_indep",
                 "PrimArbiterWideIndep", SHA_A, SHA_GEN_A)):
            text = cfg.read_text(encoding="utf-8")
            for token in ('emitter = "generic"', 'frontend = "slang"',
                          "shims = []", "blackbox = []", image.name,
                          image_sha, module, "rtl_unmodified/prim_arbiter_ppc.sv",
                          "EnDataPort = 1", "DW = 8"):
                self.assertIn(token, text)
            model = gen.read_text(encoding="utf-8")
            self.assertIn("Generated by cli/rtllink/emit_generic.py", model)
            self.assertIn(f"-- image sha256: {image_sha}", model)
            self.assertIn(f"namespace RTLLink.Spec.Gen.{namespace}", model)
            self.assertIn("def probe ", model)
            self.assertIn("def probeInit ", model)
            self.assertEqual(sha256(gen), gen_sha)
            self.assertIn("-- cells: 23 ", model)

    def test_existing_contract_and_version_still_v058(self):
        pyproject = (ROOT / "pyproject.toml").read_text(encoding="utf-8")
        self.assertRegex(pyproject, r'(?m)^version = "0\.5\.12"$')
        lakefile = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
        self.assertIn('version = "0.5.12"', lakefile)
        init = (ROOT / "cli" / "rtllink" / "__init__.py").read_text(
            encoding="utf-8")
        self.assertRegex(init, r'__version__\s*=\s*["\']0\.5\.12["\']')

    def test_contract_required_flags_and_first_image_pin(self):
        contract = json.loads((EX / "contract.json").read_text(encoding="utf-8"))
        gates = contract["signoff"]
        self.assertIs(gates["lean_equivalence_required"], True)
        self.assertIs(gates["lean_equivalence_independent_image_required"], True)
        self.assertEqual(gates["lean_equivalence_theorem"], THEOREM)
        self.assertEqual(gates["lean_equivalence_module"], MODULE)
        first = gates["lean_equivalence_first_image"]
        self.assertEqual(first["path"],
                         "examples/prim_arbiter_wide/data/"
                         "prim_arbiter_wide_slang_unmodified.json")
        self.assertEqual(first["sha256"], SHA_B)
        self.assertEqual(first["module"], "prim_arbiter_wide_slang")


class ProofAndEvidenceTests(unittest.TestCase):
    def test_evidence_pins_two_images_proof_and_axioms(self):
        doc = json.loads(EVIDENCE.read_text(encoding="utf-8"))
        self.assertEqual(doc["proof_kind"], "independent-image")
        self.assertEqual(doc["design"], "prim_arbiter_wide")
        self.assertEqual(doc["top"], "prim_arbiter_ppc")
        self.assertEqual(doc["module"], MODULE)
        self.assertEqual(doc["theorem"], THEOREM)
        self.assertTrue(doc["kernel_checked"])
        self.assertIs(doc["no_new_axiom"], True)
        self.assertIs(doc["native_decide"], False)
        self.assertIs(doc["bv_decide"], False)
        self.assertEqual([i["sha256"] for i in doc["images"]], [SHA_B, SHA_A])
        self.assertEqual(doc["lean_sha256"], SHA_PROOF)
        self.assertEqual(doc["axiom_whitelist"],
                         ["propext", "Classical.choice", "Quot.sound"])
        self.assertEqual(set(doc["axioms_observed"]), {
            "primarbiterwide_init_eq", "primarbiterwide_step_eq",
            "primarbiterwide_out_eq"})
        non_claims = " ".join(doc["non_claims"])
        self.assertIn("flow-level", non_claims)
        self.assertIn("trusted base", non_claims)
        self.assertIn("N=4", non_claims)

    def test_proof_module_matches_copy_and_has_no_forbidden_constructs(self):
        import re
        self.assertEqual(sha256(PROOF), SHA_PROOF)
        self.assertEqual(PROOF.read_bytes(), PROOF_COPY.read_bytes())
        check = subprocess.run(
            [sys.executable, str(BUILDER), "--check"],
            cwd=ROOT, capture_output=True, text=True, timeout=60)
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        text = PROOF.read_text(encoding="utf-8")
        code = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code = "\n".join(line for line in code.splitlines()
                         if not line.lstrip().startswith("--"))
        for token in ("sorry", "native_decide", "bv_decide", "axiom "):
            self.assertNotIn(token, code)
        for name in ("primarbiterwide_init_eq", "primarbiterwide_step_eq",
                     "primarbiterwide_out_eq"):
            self.assertIn(f"theorem {name}", text)
            self.assertIn(f"#print axioms {name}", text)

    def test_proof_typechecks_when_lean_is_available(self):
        elan = str(Path.home() / ".elan" / "bin")
        env = dict(os.environ, LAKE_JOBS="1",
                   PATH=f"{elan}:{os.environ.get('PATH', '')}")
        try:
            proc = subprocess.run(
                ["lake", "env", "lean", str(PROOF_COPY)], cwd=ROOT, env=env,
                capture_output=True, text=True, timeout=120)
        except (OSError, subprocess.SubprocessError):
            self.skipTest("lake env lean unavailable")
        if proc.returncode != 0 and "unknown module prefix" in (proc.stderr or ""):
            self.skipTest("Lean build cache unavailable")
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        flat = " ".join(proc.stdout.split())
        self.assertIn(
            f"'{MODULE}.primarbiterwide_init_eq' depends on axioms: [propext]",
            flat)
        self.assertIn(
            f"'{MODULE}.primarbiterwide_step_eq' depends on axioms: "
            "[propext, Classical.choice, Quot.sound]", flat)
        self.assertIn(
            f"'{MODULE}.primarbiterwide_out_eq' depends on axioms: "
            "[propext, Classical.choice, Quot.sound]", flat)
        self.assertNotIn("sorryAx", flat)
        self.assertNotIn("_native.bv_decide", flat)


class IntegrationTests(unittest.TestCase):
    def test_gen_check_and_check_no_write_with_crosscheck(self):
        for cfg, gen, gen_sha, module in (
                (CFG_B, GEN_B, SHA_GEN_B, "prim_arbiter_wide_slang"),
                (CFG_A, GEN_A, SHA_GEN_A, "prim_arbiter_wide_indep")):
            with self.subTest(cfg=cfg.name):
                made = cli("gen", cfg, "--check")
                self.assertEqual(made.returncode, 0,
                                 made.stdout + made.stderr)
                self.assertIn("check ok", made.stdout)
                self.assertIn("cells=23", made.stdout)
                self.assertEqual(sha256(gen), gen_sha)
                checked = cli("check", cfg, "--no-write", "--no-report")
                self.assertEqual(checked.returncode, 0,
                                 checked.stdout + checked.stderr)
                self.assertIn("crosscheck   PASS", checked.stdout)
                self.assertIn("inventory    PASS", checked.stdout)
                self.assertIn("gen          PASS", checked.stdout)
                self.assertIn("audit        SKIP", checked.stdout)
                cross = cli("crosscheck", cfg, "--json")
                self.assertEqual(cross.returncode, 0,
                                 cross.stdout + cross.stderr)
                result = json.loads(cross.stdout)
                self.assertIs(result["pass"], True)
                self.assertEqual(result["status"], "PASS")
                self.assertEqual(result["script"], "crosscheck/generic")
                self.assertEqual(result["module"], module)
                self.assertEqual(result["vectors"], 2)
                self.assertEqual(result["checks"], 2)
                self.assertEqual(result["failures"], [])
                self.assertGreaterEqual(result["probe_runs"], 1)


def make_root(tmp: Path) -> Path:
    root = tmp / "root"
    root.mkdir(parents=True)
    for name in ("lean-toolchain", "pyproject.toml", "lake-manifest.json",
                 "lakefile.toml"):
        shutil.copy2(ROOT / name, root / name)
    for rel in ("cli/rtllink", "examples/prim_arbiter_wide", "external",
                "scripts",
                "lean/RTLLink/Protocol/RoundRobinArbiter.lean",
                "lean/RTLLink/Spec/Gen/PrimArbiterPpcN4Edp1Dw8.lean",
                "lean/RTLLink/Spec/PrimArbiterPpcEdp1Link.lean",
                "lean/RTLLink/Spec/Gen/PrimArbiterWideEquiv.lean"):
        source, target = ROOT / rel, root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if source.is_dir():
            shutil.copytree(source, target)
        else:
            shutil.copy2(source, target)
    for stale in ("report.json", "signoff.json"):
        path = root / "examples" / "prim_arbiter_wide" / stale
        if path.exists():
            path.unlink()
    git(root, "init", "-q")
    git(root, "add", "-A")
    git(root, "-c", "user.email=test@example.invalid", "-c", "user.name=test",
        "commit", "-qm", "issue156 wide arbiter fixture")
    return root


def git(root: Path, *args: str) -> str:
    proc = subprocess.run(["git", *args], cwd=str(root), capture_output=True,
                          text=True)
    if proc.returncode != 0:
        raise AssertionError(f"git {args} failed: {proc.stderr or proc.stdout}")
    return proc.stdout.strip()


def example_report(cfg) -> dict:
    contract = signoff_mod.load_contract(cfg)
    total = int(contract["acceptance"]["mutants"])
    names = sorted(p.name for p in cfg.mutants_dir.glob("*.lean"))
    detail = {
        "vacuity_status": "OK", "vacuity_ok": True,
        "mutants_killed": total, "mutants_total": total,
        "mutants_evaluated": total, "mutants_unknown": 0,
        "mutants": [{"file": name, "killed": True, "status": "fail"}
                    for name in names],
        "axioms": {"ok": True, "custom_axioms": [], "native_decide": False,
                   "bv_decide": False, "bv_decide_allowed": False},
    }
    steps = [
        report_mod.StepResult("inventory", report_mod.PASS,
                              detail={"sha256": cfg.netlist_sha256,
                                      "cells": 22}),
        report_mod.StepResult("gen", report_mod.PASS,
                              detail={"sha256": cfg.netlist_sha256,
                                      "checks": 190464}),
        report_mod.StepResult("crosscheck", report_mod.PASS,
                              detail={"pass": True, "checks": 62744,
                                      "ran": True}),
        report_mod.StepResult("audit", report_mod.PASS, detail=detail),
        report_mod.StepResult("xcheck", report_mod.SKIP, detail={}),
    ]
    return report_mod.build_report(cfg, steps)


class ArbiterSignoffGateTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue156-wide-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_root(self.tmp)
        self.example = self.root / "examples" / "prim_arbiter_wide"
        self.cfg = cli_mod._load(str(self.example / "design.toml"))
        self.report = example_report(self.cfg)
        self.clear()

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def commit_all(self):
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "issue156 wide update")

    def attachment(self):
        return signoff_mod.load_lean_equivalence(
            self.root / EVIDENCE_REL, self.cfg, self.root)

    def manifest(self, **kwargs):
        self.clear()
        raw = signoff_mod.canonical(self.report).encode("utf-8")
        return signoff_mod.build_manifest(
            self.cfg, self.report, report_sha256=signoff_mod.bytes_sha256(raw),
            **kwargs)

    def write_manifest(self, manifest):
        (self.example / "report.json").write_text(
            signoff_mod.canonical(self.report), encoding="utf-8")
        (self.example / "signoff.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")

    def verify(self):
        self.clear()
        return signoff_mod.verify(self.example / "signoff.json")

    def test_full_independent_image_evidence_passes_required_gate(self):
        attachment = self.attachment()
        self.assertEqual(attachment["proof_kind"], "independent-image")
        self.assertEqual(attachment["theorem"], THEOREM)
        self.assertEqual([i["sha256"] for i in attachment["images"]],
                         [SHA_B, SHA_A])
        manifest = self.manifest(lean_equiv=attachment)
        self.assertEqual(manifest["assessment"]["result"], "PASS",
                         manifest["assessment"]["reasons"])
        self.assertNotIn("lean_equivalence_fixture",
                         manifest["assessment"]["reasons"])
        record = manifest["body"]["evidence"]["lean_equivalence"]
        self.assertEqual(record["status"], "KERNEL_TYPECHECKED")
        self.assertEqual(record["proof_kind"], "independent-image")
        self.assertEqual(record["module"], MODULE)
        self.write_manifest(manifest)
        verified = self.verify()
        self.assertEqual(verified["result"], "PASS", verified["reasons"])

    def test_missing_evidence_fails_required_gate(self):
        manifest = self.manifest()
        self.assertEqual(manifest["assessment"]["result"], "FAIL")
        self.assertIn("lean_equivalence_missing",
                      manifest["assessment"]["reasons"])

    def test_verify_rejects_tampered_proof_and_image(self):
        manifest = self.manifest(lean_equiv=self.attachment())
        self.write_manifest(manifest)
        self.assertEqual(self.verify()["result"], "PASS")

        proof = self.root / "lean" / "RTLLink" / "Spec" / "Gen" / \
            "PrimArbiterWideEquiv.lean"
        original = proof.read_text(encoding="utf-8")
        proof.write_text(original + "\n-- tamper\n", encoding="utf-8")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:lean_equivalence_sha256_mismatch",
                      assessment["reasons"])
        proof.write_text(original, encoding="utf-8")

        image_b = self.root / "examples" / "prim_arbiter_wide" / "data" / \
            "prim_arbiter_wide_slang_unmodified.json"
        image_b.write_bytes(image_b.read_bytes() + b"\n")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertTrue(any("lean_equivalence" in reason
                            for reason in assessment["reasons"]),
                        assessment["reasons"])


if __name__ == "__main__":
    unittest.main()
