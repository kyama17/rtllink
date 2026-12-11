"""issue #72: SVA-first spec input + automatic netlist mutants.

A single ``.sva`` file is lowered into a Lean/bv_decide spec, a vacuity
witness and mutants; the pinned netlist is mutated with mux/compare/mask/reset
injections.  The audit evaluates both sets with the ordinary 0/1/2/3 contract.

Fast tests mock the Lean subprocess.  The generated files are tiny and a
separate test typechecks them with the real ``lean`` binary (no mathlib).

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue72 -v
"""

from __future__ import annotations

import io
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import audit as audit_mod          # noqa: E402
from rtllink import cli as cli_mod              # noqa: E402
from rtllink import mutants as mutants_mod      # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from rtllink import sva as sva_mod              # noqa: E402

SVA = """// one SVA file -> spec + vacuity + mutants (issue #72)
module demo;
  cover property (req_i);
  assert property (req_i |-> ready_i);
  assert property (req_i |-> ##1 ready_i);
  assume property (!req_i || ready_i);
endmodule
"""
BAD_SVA = "module bad; assert property ($past(req_i, 3) |-> ready_i); endmodule\n"


def make_design(tmp: Path) -> Path:
    """A self-contained design dir with a pinned image and a small contract."""
    design = tmp / "design"
    design.mkdir()
    (design / "data").mkdir()
    shutil.copy2(EXAMPLE / "data" / "prim_fifo_d2_w8.json",
                 design / "data" / "prim_fifo_d2_w8.json")
    contract = {
        "task_id": "issue72_fixture", "title": "SVA-first fixture",
        "nl_spec": "A fixture with a pinned Yosys image, one SVA file and "
                   "automatically generated mux/compare/mask/reset mutants.",
        "formal": {"statement": "theorem fixture : 1 = 1", "theorem": "fixture"},
        "acceptance": {"build": True}, "budget": {"max_rounds": 1},
    }
    (design / "contract.json").write_text(
        json.dumps(contract, indent=2) + "\n", encoding="utf-8")
    # Keep the two reviewer-authored mutants: auto generation must never touch
    # them or dilute the signoff independent-author requirement (#70).
    mutants_dir = design / "audit" / "mutants"
    mutants_dir.mkdir(parents=True)
    for path in (EXAMPLE / "audit" / "mutants").glob("indep_*.lean"):
        shutil.copy2(path, mutants_dir / path.name)
    shutil.copy2(EXAMPLE / "audit" / "vacuity.lean",
                 design / "audit" / "vacuity.lean")
    text = (EXAMPLE / "design.toml").read_text(encoding="utf-8")
    text = text.replace('backend = "decide"', 'backend = "bv_decide"')
    text = text.replace("model = \"../../lean/RTLLink/Spec/Gen/PrimFifoD2.lean\"",
                        'model = "Spec.lean"')
    text = text.replace('[crosscheck]\nsimulator = "python"',
                        '[crosscheck]\ntarget = "none"\nsimulator = "python"')
    (design / "design.toml").write_text(text, encoding="utf-8")
    for name in ("lean-toolchain", "pyproject.toml", "lakefile.toml"):
        shutil.copy2(ROOT / name, tmp / name)
    return design


def run_cli(*argv: str) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with mock.patch("sys.stdout", out), mock.patch("sys.stderr", err):
        code = cli_mod.main(list(argv))
    return code, out.getvalue(), err.getvalue()


def fake_lean(path: Path, ctx, timeout_s, repo_root):
    """Vacuity passes; every mutant fails (the audit kills it)."""
    rc = 0 if path.name == "vacuity.lean" else 1
    return rc, 0.01, "" if rc == 0 else "error: unsolved goals"


class Issue72Tests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue72-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.design = make_design(self.tmp)
        self.sva = self.design / "spec.sva"
        self.sva.write_text(SVA, encoding="utf-8")
        self.cfg_path = self.design / "design.toml"

    def spec(self, *, source: Path | None = None) -> dict:
        code, out, err = run_cli("spec", "--sva", str(source or self.sva),
                                 "--config", str(self.cfg_path), "--json")
        self.assertEqual((code, err), (0, ""), err)
        return json.loads(out)

    # -- SVA entry ---------------------------------------------------------

    def test_spec_generates_spec_vacuity_mutants_and_manifest(self):
        manifest = self.spec()
        self.assertEqual(manifest["kind"], "rtllink.sva-spec")
        self.assertEqual(manifest["signal_map"],
                         {"req_i": "req", "ready_i": "ready"})
        self.assertTrue(manifest["subset"]["single_clock"])
        # Issue #100: bounded $past is now part of the spec --sva subset.
        self.assertTrue(manifest["subset"]["past_operator"])
        self.assertEqual(manifest["subset"]["past_max_cycles"], 2)
        directives = [p["directive"] for p in manifest["properties"]]
        self.assertEqual(directives, ["cover", "assert", "assert", "assume"])
        # cover property (req_i) is a vacuity/reach witness, never a mutant.
        # spec + vacuity + 3 mutants; the manifest is written alongside them.
        self.assertEqual(len(manifest["generated"]), 5)
        names = [item["path"] for item in manifest["generated"]]
        self.assertIn("Spec.lean", names)
        self.assertIn("audit/vacuity.lean", names)
        sva_mutants = [n for n in names if "/mutants/sva_" in n]
        self.assertEqual(len(sva_mutants), 3)
        for item in manifest["generated"]:
            raw = (self.design / item["path"]).read_bytes()
            self.assertEqual(signoff_mod.bytes_sha256(raw), item["sha256"])
        record = json.loads((self.design / "audit" / "sva.json").read_text())
        self.assertEqual(record["sha256"], signoff_mod.canonical_hash(
            {k: v for k, v in record.items() if k != "sha256"}))

    def test_generated_lean_typechecks_and_mutants_are_killed(self):
        self.spec()
        lean = shutil.which("lean")
        if lean is None:
            lean = str(Path.home() / ".elan" / "bin" / "lean")
        if not Path(lean).is_file():
            self.skipTest("lean binary is unavailable")
        spec = self.design / "Spec.lean"
        vacuity = self.design / "audit" / "vacuity.lean"
        ok = subprocess.run([lean, str(spec)], capture_output=True, text=True)
        self.assertEqual(ok.returncode, 0, ok.stderr)
        ok = subprocess.run([lean, str(vacuity)], capture_output=True, text=True)
        self.assertEqual(ok.returncode, 0, ok.stderr)
        for mutant in sorted((self.design / "audit" / "mutants").glob("sva_*.lean")):
            bad = subprocess.run([lean, str(mutant)], capture_output=True, text=True)
            self.assertNotEqual(bad.returncode, 0, mutant.name)

    def test_out_of_subset_sva_is_exit_2(self):
        bad = self.design / "bad.sva"
        bad.write_text(BAD_SVA, encoding="utf-8")
        code, out, err = run_cli("spec", "--sva", str(bad),
                                 "--config", str(self.cfg_path), "--json")
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("outside the subset", err)
        with self.assertRaises(Exception):
            sva_mod.parse(bad)

    # -- Auto mutants ------------------------------------------------------

    def test_auto_mutants_record_every_operator_and_are_killed(self):
        cfg = cli_mod._load(str(self.cfg_path))
        manifest = mutants_mod.generate(cfg)
        self.assertEqual(manifest["kind"], "rtllink.auto-mutants")
        self.assertEqual(manifest["sha256"], signoff_mod.canonical_hash(
            {k: v for k, v in manifest.items() if k != "sha256"}))
        emitted = [e for e in manifest["entries"] if e.get("expect_kill")]
        self.assertEqual({e["operator"] for e in emitted},
                         set(mutants_mod.OPERATORS))
        self.assertTrue(all(not e["file"].startswith("indep_") for e in emitted))
        self.assertEqual(manifest["image_sha256"], cfg.netlist_sha256)
        path = self.design / "audit" / "auto_mutants.json"
        self.assertEqual(json.loads(path.read_text())["sha256"], manifest["sha256"])
        lean = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
        if Path(lean).is_file():
            for entry in emitted:
                bad = subprocess.run([lean, str(self.design / "audit" / "mutants"
                                                / entry["file"])],
                                     capture_output=True, text=True, timeout=120)
                self.assertNotEqual(bad.returncode, 0, entry["file"])

    # -- End-to-end audit --------------------------------------------------

    def test_one_sva_file_then_audit_runs_and_auto_mutants_are_killed(self):
        self.spec()
        with mock.patch.object(audit_mod, "resolve_lean_env",
                               return_value=audit_mod.LeanContext("lean", {}, 0.0)), \
             mock.patch.object(audit_mod, "run_lean_direct", side_effect=fake_lean):
            code, out, err = run_cli("audit", str(self.cfg_path),
                                     "--auto-mutants", "--json")
        self.assertEqual((code, err), (0, ""), err)
        result = json.loads(out)  # exactly one JSON object
        self.assertEqual(result["status"], report_mod.PASS)
        self.assertEqual(result["vacuity_status"], "OK")
        self.assertEqual(result["mutants_killed"], result["mutants_evaluated"])
        self.assertEqual(result["auto_mutants"]["emitted"], result["auto_mutants"]["expected_kills"])
        emitted_names = [e["file"] for e in result["auto_mutants"]["entries"]
                         if e.get("expect_kill")]
        self.assertTrue({n for n in emitted_names}.issubset(
            {m["file"] for m in result["mutants"]}))
        self.assertTrue(all(m["author"] == "implementer" for m in result["mutants"]
                            if m["file"].startswith("auto_")))

        # signoff still sees the reviewer-authored mutants from the design and
        # the auto mutants are implementer-authored (#70 is untouched).
        cfg = cli_mod._load(str(self.cfg_path))
        detail = dict(result)
        detail.setdefault("axioms", {"ok": True, "custom_axioms": [],
                                     "native_decide": False, "bv_decide": True,
                                     "bv_decide_allowed": True})
        projected = signoff_mod.project_audit(
            {"steps": [{"name": "audit", "detail": detail}]}, cfg)
        self.assertEqual(projected["mutants"]["independent"], 2)
        self.assertTrue(all(m["killed"] for m in projected["mutants"]["entries"]))

    def test_audit_exit_codes_and_argument_contract(self):
        parser = cli_mod.build_parser()
        args = parser.parse_args(["audit", "design.toml", "--auto-mutants", "--json"])
        self.assertTrue(args.auto_mutants)
        self.assertTrue(args.json)
        self.assertFalse(parser.parse_args(["audit", "design.toml"]).auto_mutants)

        self.spec()
        # A surviving mutant is a genuine FAIL (exit 1), not an UNKNOWN.
        with mock.patch.object(audit_mod, "resolve_lean_env",
                               return_value=audit_mod.LeanContext("lean", {}, 0.0)), \
             mock.patch.object(audit_mod, "run_lean_direct",
                               side_effect=lambda *a: (0, 0.01, "")):
            code, out, _ = run_cli("audit", str(self.cfg_path), "--json")
        self.assertEqual(code, 1)
        self.assertEqual(json.loads(out)["status"], report_mod.FAIL)


if __name__ == "__main__":
    unittest.main()
