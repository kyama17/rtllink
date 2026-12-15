"""issue #63: large-block bv_decide proof strategy as hash-bound signoff evidence.

Fixtures only: no Lean is executed and no checked-in example is modified.  The
fixture theorem in ``tests/fixtures/bvdecide/ScaleProofFixture.lean`` is a small
self-contained demonstration of control/data split + copy split + per-cone
``bv_decide``; it is not an N=128 large-block proof.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_bv_decide -v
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
from rtllink import cones as cones_mod          # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from rtllink.config import ConfigError          # noqa: E402

FIXTURE_REL = "tests/fixtures/bvdecide/ScaleProofFixture.lean"
ATTEST_REL = "tests/fixtures/bvdecide/axioms.txt"
MODULE = "RTLLink.Spec.Gen.BvDecideScaleFixture"
THEOREM = "bvdecide_mask_next_control_copy0"
GENERATED_AXIOMS = [
    "bvdecide_mask_next_control_copy0._native.bv_decide.ax_1_6",
    "bvdecide_mask_next_control_copy1._native.bv_decide.ax_1_6",
    "bvdecide_data_o_data_copy1._native.bv_decide.ax_1_6",
]
ADVISORY = "advisory / 補助証拠 (Python sampling; not exhaustiveness)"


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
    """A committed mini-checkout with one example and the small proof fixture."""
    root = tmp / "root"
    root.mkdir(parents=True)
    for name in ("lean-toolchain", "pyproject.toml", "lake-manifest.json",
                 "lakefile.toml"):
        shutil.copy2(ROOT / name, root / name)
    init = root / "cli" / "rtllink" / "__init__.py"
    init.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(ROOT / "cli" / "rtllink" / "__init__.py", init)
    for rel in ("examples/prim_fifo_sync", "external", "scripts",
                "lean/RTLLink/Spec/PrimFifoLink.lean", "tests/fixtures/bvdecide"):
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


def fixture_cones():
    return [
        cones_mod.Cone(name="mask_next", kind="reg", roots=(),
                       atoms=tuple(("req", i) for i in range(4)), cells=frozenset(),
                       width=4),
        cones_mod.Cone(name="data_o", kind="output", roots=(),
                       atoms=(("data", 0), ("data", 1)), cells=frozenset(),
                       width=2),
    ]


class BvDecideEvidenceTests(unittest.TestCase):
    """#63: proof-present PASS, tamper FAIL, advisory label, required gating."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-bv-decide-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = make_root(self.tmp)
        self.example = self.root / "examples" / "prim_fifo_sync"
        self.design = self.example / "design.toml"
        self.contract_file = self.example / "contract.json"
        self.cfg = cli_mod._load(str(self.design))
        self.report = example_report(self.cfg)
        self.evidence = self.example / "evidence" / "bvdecide" / "fixture.json"
        self.evidence.parent.mkdir(parents=True, exist_ok=True)
        self.clear()

    def clear(self):
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def commit_all(self):
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.email=test@example.invalid",
            "-c", "user.name=test", "commit", "-qm", "bv-decide fixture")

    def set_contract(self, **changes):
        contract = json.loads(self.contract_file.read_text(encoding="utf-8"))
        contract["signoff"].update(changes)
        self.contract_file.write_text(
            json.dumps(contract, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        self.commit_all()
        self.clear()

    def plan(self) -> dict:
        return cones_mod.bv_decide_plan(fixture_cones(), copies=2)

    def write_evidence(self, **overrides) -> Path:
        theorems = [{key: value for key, value in item.items() if key != "atoms"}
                    for item in self.plan()["obligations"]]
        document = {
            "schema_version": 1,
            "kind": signoff_mod.BV_DECIDE_KIND,
            "design": self.cfg.name,
            "top": self.cfg.top,
            "theorem": THEOREM,
            "theorems": theorems,
            "module": MODULE,
            "path": FIXTURE_REL,
            "lean_sha256": signoff_mod.bytes_sha256(
                (self.root / FIXTURE_REL).read_bytes()),
            "axioms": GENERATED_AXIOMS,
            "axiom_attestation": {
                "path": ATTEST_REL,
                "sha256": signoff_mod.bytes_sha256(
                    (self.root / ATTEST_REL).read_bytes()),
            },
            "strategy": {key: value for key, value in self.plan().items()
                         if key in ("backend", "certificate", "control_data_split",
                                    "copy_split", "cone_bv_decide")},
            "scale": {"n": 4, "dw": 2, "cones": 2, "copies": 2},
            "crosscheck": {"kind": "python-sampling", "role": "advisory",
                           "label": ADVISORY, "vectors": 32},
            "proof_kind": "fixture",
            "kernel_checked": True,
            "non_claims": [
                "fixture: N=4/DW=2 fixed-width cone obligations, not an "
                "N=128 large-block proof",
                "Python sampling is advisory / 補助証拠, never exhaustiveness",
            ],
        }
        document.update(overrides)
        self.evidence.write_text(
            json.dumps(document, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8")
        return self.evidence

    def attachment(self) -> dict:
        return signoff_mod.load_bv_decide_proof(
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
        return manifest["body"]["evidence"]["bv_decide"]

    def test_cone_plan_splits_control_data_and_copies(self):
        plan = self.plan()
        self.assertEqual(plan["backend"], "bv_decide")
        self.assertEqual(plan["certificate"], "SAT+LRAT")
        self.assertTrue(plan["control_data_split"])
        self.assertTrue(plan["copy_split"])
        self.assertTrue(plan["cone_bv_decide"])
        by_name = {item["name"]: item for item in plan["obligations"]}
        self.assertEqual(sorted(by_name), [
            "bvdecide_data_o_data_copy0", "bvdecide_data_o_data_copy1",
            "bvdecide_mask_next_control_copy0",
            "bvdecide_mask_next_control_copy1"])
        for name, item in by_name.items():
            self.assertEqual(item["atom_width"], len(item["atoms"]))
            self.assertIn(name, item["name"])
        self.assertEqual({item["role"] for item in by_name.values()},
                         {"control", "data"})
        self.assertEqual(by_name["bvdecide_mask_next_control_copy0"]["atoms"],
                         [["req", 0], ["req", 2]])
        self.assertEqual(by_name["bvdecide_mask_next_control_copy1"]["atoms"],
                         [["req", 1], ["req", 3]])
        self.assertEqual(by_name["bvdecide_data_o_data_copy0"]["atoms"],
                         [["data", 0]])
        self.assertEqual(by_name["bvdecide_data_o_data_copy1"]["atoms"],
                         [["data", 1]])
        with self.assertRaises(ValueError):
            cones_mod.bv_decide_plan(fixture_cones(), copies=0)

    def test_fixture_evidence_is_bound_additive_and_advisory(self):
        baseline = self.manifest()
        self.assertEqual(baseline["assessment"]["result"], "PASS")
        self.assertNotIn("evidence", baseline["body"])
        self.assertEqual(len(baseline["body"]["tcb"]), 4)
        self.assertNotIn("bv_decide_required", baseline["body"]["gates"])
        path = self.write_evidence()
        manifest = self.manifest(bv_decide_proof=self.attachment())
        record = self.record(manifest)
        self.assertEqual(manifest["assessment"]["result"], "PASS")
        for note in ("bv_decide_fixture", "bv_decide_crosscheck_advisory"):
            self.assertIn(note, manifest["assessment"]["reasons"])
        self.assertEqual(record["theorem"], THEOREM)
        self.assertEqual(sorted(entry["name"] for entry in record["theorems"]),
                         sorted(item["name"] for item in self.plan()["obligations"]))
        self.assertEqual(record["module"], MODULE)
        self.assertEqual(record["path"], FIXTURE_REL)
        self.assertEqual(record["status"], "KERNEL_TYPECHECKED")
        self.assertEqual(record["proof_kind"], "fixture")
        self.assertEqual(record["required"], False)
        self.assertEqual(record["axioms"], sorted(GENERATED_AXIOMS))
        self.assertEqual(record["crosscheck"]["role"], "advisory")
        self.assertIn("advisory", record["crosscheck"]["label"])
        self.assertEqual(record["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"}))
        self.assertEqual(record["bundle"], {
            "path": "examples/prim_fifo_sync/evidence/bvdecide/fixture.json",
            "sha256": signoff_mod.bytes_sha256(path.read_bytes())})
        tcb = manifest["body"]["tcb"]
        self.assertEqual(len(tcb), 5)
        self.assertEqual(tcb[-1]["id"], signoff_mod.BV_DECIDE_TCB_ID)
        for token in ("bv_decide", "SAT + LRAT", "advisory"):
            self.assertIn(token, tcb[-1]["description"] + tcb[-1]["why_trusted"])
        self.assertEqual(tcb[-1]["registered"],
                         [entry["id"] for entry in baseline["body"]["tcb"]])
        self.assertNotEqual(manifest["digest"], baseline["digest"])
        for key in ("pin_sha256", "inputs"):
            self.assertEqual(manifest["body"]["pins"][key],
                             baseline["body"]["pins"][key])
        self.assertEqual(manifest["body"]["tools"]["pins_sha256"],
                         baseline["body"]["tools"]["pins_sha256"])
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_required_pass_and_missing_fail(self):
        self.set_contract(bv_decide_required=True)
        missing = self.manifest()
        self.assertEqual(missing["assessment"]["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(missing["assessment"]), 1)
        self.assertIn("bv_decide_missing", missing["assessment"]["reasons"])
        self.write_fixture(missing)
        self.assertEqual(self.verify()["result"], "FAIL")
        self.write_evidence()
        good = self.manifest(bv_decide_proof=self.attachment())
        self.assertEqual(good["assessment"]["result"], "PASS")
        self.assertEqual(self.record(good)["required"], True)
        self.write_fixture(good)
        self.assertEqual(self.verify()["result"], "PASS")

    def test_modified_proof_fails_verify(self):
        self.set_contract(bv_decide_required=True)
        self.write_evidence()
        manifest = self.manifest(bv_decide_proof=self.attachment())
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "PASS")
        path = self.root / FIXTURE_REL
        with path.open("a", encoding="utf-8") as handle:
            handle.write("\n-- tampered after the proof was signed\n")
        self.commit_all()
        assessment = self.verify()
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:bv_decide_sha256_mismatch",
                      assessment["reasons"])

    def test_missing_theorem_and_unattested_axiom_are_rejected(self):
        self.write_evidence(theorem="no_such_theorem")
        with self.assertRaises(ConfigError):
            self.attachment()
        self.write_evidence(axioms=["made_up._native.bv_decide.ax_9_9"])
        with self.assertRaises(ConfigError):
            self.attachment()
        # A forged body with a recomputed digest cannot bless a theorem that is
        # no longer declared in the fixture Lean file.
        self.write_evidence()
        manifest = self.manifest(bv_decide_proof=self.attachment())
        lean_path = self.root / FIXTURE_REL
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
        self.assertTrue(any("bv_decide" in reason
                            for reason in assessment["reasons"]),
                        assessment["reasons"])

    def test_unverified_proof_is_unresolved(self):
        self.set_contract(bv_decide_required=True)
        self.write_evidence(kernel_checked=False)
        manifest = self.manifest(bv_decide_proof=self.attachment())
        assessment = manifest["assessment"]
        self.assertEqual(assessment["result"], "UNRESOLVED")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 3)
        self.assertIn("bv_decide_unverified", assessment["reasons"])
        self.write_fixture(manifest)
        self.assertEqual(self.verify()["result"], "UNRESOLVED")

    def test_contract_binding_of_theorems_and_axioms(self):
        names = [item["name"] for item in self.plan()["obligations"]]
        self.set_contract(bv_decide_required=True, bv_decide_theorem=THEOREM,
                          bv_decide_theorems=names, bv_decide_module=MODULE,
                          bv_decide_axioms=sorted(GENERATED_AXIOMS))
        self.write_evidence()
        manifest = self.manifest(bv_decide_proof=self.attachment())
        self.assertEqual(manifest["assessment"]["result"], "PASS")
        self.set_contract(bv_decide_required=True,
                          bv_decide_theorem="another_theorem")
        with self.assertRaises(ConfigError):
            self.manifest(bv_decide_proof=self.attachment())
        self.set_contract(bv_decide_required=True,
                          bv_decide_axioms=["expected._native.bv_decide.ax_1_5"])
        with self.assertRaises(ConfigError):
            self.manifest(bv_decide_proof=self.attachment())

    def test_missing_theorem_name_is_a_clean_config_error(self):
        # A forged manifest that drops theorems[].name must not crash the gate
        # with TypeError; it is a clean config error (exit 2).
        names = [item["name"] for item in self.plan()["obligations"]]
        self.set_contract(bv_decide_required=True, bv_decide_theorems=names)
        self.write_evidence()
        manifest = self.manifest(bv_decide_proof=self.attachment())
        self.assertEqual(manifest["assessment"]["result"], "PASS")
        forged = copy.deepcopy(manifest)
        record = self.record(forged)
        del record["theorems"][0]["name"]
        record["sha256"] = signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"})
        forged["digest"] = signoff_mod.canonical_hash(forged["body"])
        assessment = signoff_mod.evaluate_gate(forged["body"])
        self.assertEqual(assessment["result"], "FAIL")
        self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
        self.assertIn("config:bv_decide_theorems_mismatch",
                      assessment["reasons"])
        forged["assessment"] = assessment
        self.write_fixture(forged)
        verdict = self.verify()
        self.assertEqual(signoff_mod.assessment_exit(verdict), 2)
        self.assertTrue(any(reason.startswith("config:")
                            for reason in verdict["reasons"]), verdict["reasons"])
        out, err = io.StringIO(), io.StringIO()
        with patch("sys.stdout", out), patch("sys.stderr", err):
            code = cli_mod.main(["verify-signoff",
                                 str(self.example / "signoff.json"), "--json"])
        self.assertEqual((code, err.getvalue()), (2, ""))
        payload = json.loads(out.getvalue())  # one JSON object, no traceback
        self.assertEqual(payload["assessment"]["result"], "FAIL")

    def test_cli_json_and_exit_contract(self):
        parser = cli_mod.build_parser()
        args = parser.parse_args(["signoff", "design.toml",
                                  "--bv-decide-proof", "fixture.json"])
        self.assertEqual(args.bv_decide_proof, "fixture.json")
        self.assertIsNone(parser.parse_args(["signoff", "design.toml"]).bv_decide_proof)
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
        code, out, err = run("--bv-decide-proof", str(self.evidence))
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)  # exactly one JSON object
        self.assertEqual(payload["kind"], "rtllink.signoff")
        self.assertEqual(self.record(payload)["status"], "KERNEL_TYPECHECKED")
        self.assertIn("bv_decide_crosscheck_advisory",
                      payload["assessment"]["reasons"])

        self.set_contract(bv_decide_required=True)
        self.clear()
        code, out, err = run()
        self.assertEqual((code, err), (1, ""))
        self.assertEqual(json.loads(out)["assessment"]["result"], "FAIL")

        self.write_evidence(kernel_checked=False)
        self.clear()
        code, out, err = run("--bv-decide-proof", str(self.evidence))
        self.assertEqual((code, err), (3, ""))
        self.assertEqual(json.loads(out)["assessment"]["result"], "UNRESOLVED")

        bad = self.tmp / "bad.json"
        bad.write_text("{}", encoding="utf-8")
        self.clear()
        code, out, err = run("--bv-decide-proof", str(bad))
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("bv_decide proof", err)

        self.write_evidence(kernel_checked=True)
        self.clear()
        good = self.manifest(bv_decide_proof=self.attachment())
        self.write_fixture(good)

        def human() -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with patch.object(cli_mod, "_atomic_write"), \
                 patch("sys.stdout", out), patch("sys.stderr", err):
                code = cli_mod.main(["signoff", str(self.design),
                                     "--bv-decide-proof", str(self.evidence)])
            return code, out.getvalue(), err.getvalue()

        self.clear()
        code, out, err = human()
        self.assertEqual((code, err), (0, ""))
        self.assertIn("crosscheck=advisory", out)
        self.assertIn("補助証拠", out)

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
        path = self.root / FIXTURE_REL
        with path.open("a", encoding="utf-8") as handle:
            handle.write("\n-- cli tamper\n")
        self.commit_all()
        self.clear()
        code, out, err = verify_cli()
        self.assertEqual(code, 2)
        self.assertIn("config:bv_decide_sha256_mismatch",
                      json.loads(out)["assessment"]["reasons"])


if __name__ == "__main__":
    unittest.main()
