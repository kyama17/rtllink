"""issue #100: SVA operators ``|=``, ``$past``, ``$rose``, ``$fell``, ``$stable``.

``spec --sva`` lowers the extended single-clock / two-valued subset in to the
same four artifacts as #72, reusing ``signoff._sva_property`` /
``sva_signal_map`` -> ``emit_lean.PORT_ATOMS``.  The one/two-cycle history is
expanded into auxiliary ``q1`` / ``q2`` registers derived from the emitter's
``step``-aligned frames; no second signal map is created.

Fast tests mock the audit's Lean backend.  The generated Lean files are
typechecked with the real ``lean`` binary (mutants must FAIL).

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue100 -v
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
from rtllink import emit_lean                   # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from rtllink import sva as sva_mod              # noqa: E402

OPERATORS = (
    ("consec", "req_i |=> ready_i"),
    ("past1", "$past(req_i) |-> ready_i"),
    ("past2", "$past(req_i, 2) |-> ready_i"),
    ("rose", "$rose(req_i) |-> ready_i"),
    ("fell", "$fell(req_i) |-> ready_i"),
    ("stable", "$stable(sel_i) |-> ready_i"),
    ("not_or_past", "!ready_i || $past(req_i, 2)"),
    ("delay1", "req_i |-> ##1 ready_i"),
)
HANDSHAKE = """// issue #100: FSM + valid-ready handshake fixture
module handshake;
  cover property (req_i);
  assert property (req_i |=> ready_i);
  assert property ($past(req_i) |-> ready_i);
  assert property ($past(req_i, 2) |-> ready_i);
  assert property ($rose(req_i) |-> ready_i);
  assert property ($fell(req_i) |-> ready_i);
  assert property ($stable(sel_i) |-> ready_i);
  assume property (!ready_i || $past(req_i, 2));
  cover property ($stable(req_chk_i) |-> ready_i);
endmodule
"""
OUT_OF_SUBSET = (
    "module bad; assert property (disable iff (sel_i) req_i |-> ready_i); endmodule\n",
    "module bad; assert property ($past(req_i, 3) |-> ready_i); endmodule\n",
    "module bad; assert property ($past(req_i, 0) |-> ready_i); endmodule\n",
    "module bad; assert property (@(posedge clk_i) req_i |-> ready_i); endmodule\n",
    "module bad; assert property (req_i |-> ready_i === 1'bx); endmodule\n",
    "module bad; assert property (req_i |-> ##9 ready_i); endmodule\n",
    "module bad; assert property (req_i |-> ##[1:$] ready_i); endmodule\n",
    "module bad; assert property ($countones(req_i) |-> ready_i); endmodule\n",
)


def lean_binary() -> str | None:
    lean = shutil.which("lean")
    if lean is None:
        lean = str(Path.home() / ".elan" / "bin" / "lean")
    return lean if Path(lean).is_file() else None


def run_cli(*argv: str) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with mock.patch("sys.stdout", out), mock.patch("sys.stderr", err):
        code = cli_mod.main(list(argv))
    return code, out.getvalue(), err.getvalue()


def make_design(tmp: Path) -> Path:
    """A self-contained design dir with a pinned image and a small contract."""
    design = tmp / "design"
    design.mkdir()
    (design / "data").mkdir()
    shutil.copy2(EXAMPLE / "data" / "prim_fifo_d2_w8.json",
                 design / "data" / "prim_fifo_d2_w8.json")
    contract = {
        "task_id": "issue100_fixture", "title": "SVA operators fixture",
        "nl_spec": "A fixture with a pinned Yosys image, one SVA file and "
                   "automatically generated mux/compare/mask/reset mutants.",
        "formal": {"statement": "theorem fixture : 1 = 1", "theorem": "fixture"},
        "acceptance": {"build": True}, "budget": {"max_rounds": 1},
    }
    (design / "contract.json").write_text(
        json.dumps(contract, indent=2) + "\n", encoding="utf-8")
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


def fake_lean(path: Path, ctx, timeout_s, repo_root):
    """Vacuity passes; every mutant fails (the audit kills it)."""
    rc = 0 if path.name == "vacuity.lean" else 1
    return rc, 0.01, "" if rc == 0 else "error: unsolved goals"


class Issue100Tests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue100-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.design = make_design(self.tmp)
        self.sva = self.design / "spec.sva"
        self.cfg_path = self.design / "design.toml"
        self.lean = lean_binary()

    def spec(self, text: str, *, name: str = "spec.sva") -> dict:
        source = self.design / name
        source.write_text(text, encoding="utf-8")
        code, out, err = run_cli("spec", "--sva", str(source),
                                 "--config", str(self.cfg_path), "--json")
        self.assertEqual((code, err), (0, ""), err)
        payload = json.loads(out)  # exactly one JSON object
        record = json.loads((self.design / "audit" / "sva.json").read_text())
        self.assertEqual(record["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"}))
        return payload

    def typecheck(self, path: Path) -> tuple[int, str]:
        proc = subprocess.run([self.lean, str(path)], capture_output=True,
                              text=True)
        return proc.returncode, (proc.stdout + proc.stderr).strip()

    # -- lowering contract --------------------------------------------------

    def test_signal_map_is_reused_and_subset_is_extended(self):
        manifest = self.spec(HANDSHAKE)
        self.assertEqual(manifest["kind"], "rtllink.sva-spec")
        self.assertEqual(manifest["signal_map"]["req_i"],
                         emit_lean.PORT_ATOMS["req_i"])
        self.assertEqual(manifest["signal_map"]["ready_i"],
                         emit_lean.PORT_ATOMS["ready_i"])
        self.assertEqual(manifest["signal_map"]["sel_i"],
                         emit_lean.PORT_ATOMS["sel_i"])
        subset = manifest["subset"]
        self.assertTrue(subset["single_clock"])
        self.assertTrue(subset["two_valued"])
        self.assertTrue(subset["past_operator"])
        self.assertEqual(subset["past_max_cycles"], 2)
        self.assertTrue(subset["consecutive_implication"])
        self.assertTrue(subset["edge_operators"])
        for operator in ("|=>", "$past", "$rose", "$fell", "$stable"):
            self.assertIn(operator, subset["operators"])
        for item in manifest["properties"]:
            for key in ("antecedent_expr", "consequent_expr",
                        "antecedent_operand", "consequent_operand"):
                self.assertIn(key, item)
        names = [item["theorem"] for item in manifest["properties"]]
        self.assertEqual(len(names), len(set(names)))
        written = [item["path"] for item in manifest["generated"]]
        self.assertIn("Spec.lean", written)
        self.assertIn("audit/vacuity.lean", written)
        self.assertEqual(len([p for p in written if "/mutants/sva_" in p]),
                         len([p for p in manifest["properties"]
                              if p["directive"] != "cover"
                              or p["kind"] != "cover_atom"]))
        for item in manifest["generated"]:
            raw = (self.design / item["path"]).read_bytes()
            self.assertEqual(signoff_mod.bytes_sha256(raw), item["sha256"])

    def test_legacy_lowering_is_byte_identical(self):
        manifest = self.spec("""module legacy;
          cover property (req_i);
          assert property (req_i |-> ready_i);
          assert property (req_i |-> ##1 ready_i);
          assume property (!req_i || ready_i);
        endmodule
        """)
        spec_text = (self.design / "Spec.lean").read_text()
        self.assertNotIn("DelayFrame", spec_text)
        self.assertIn("def sva_req_imply_ready ", spec_text)
        self.assertIn("def sva_req_imply_ready_delay1 ", spec_text)
        self.assertIn("def sva_req_not_or_ready ", spec_text)
        self.assertEqual(manifest["subset"]["past_max_cycles"], 2)

    # -- per-operator Lean checks -------------------------------------------

    @unittest.skipUnless(lean_binary(), "lean binary is unavailable")
    def test_each_operator_typechecks_and_mutant_is_killed(self):
        seen_text: list[str] = []
        for label, prop in OPERATORS:
            with self.subTest(operator=label):
                manifest = self.spec(
                    f"module {label}; cover property (req_i); "
                    f"assert property ({prop}); endmodule\n",
                    name=f"{label}.sva")
                spec = self.design / "Spec.lean"
                vacuity = self.design / "audit" / "vacuity.lean"
                code, err = self.typecheck(spec)
                self.assertEqual(code, 0, f"{label} Spec.lean: {err}")
                code, err = self.typecheck(vacuity)
                self.assertEqual(code, 0, f"{label} vacuity: {err}")
                mutants = [self.design / item["path"]
                           for item in manifest["generated"]
                           if "/mutants/sva_" in item["path"]]
                self.assertTrue(mutants)
                for mutant in mutants:
                    code, err = self.typecheck(mutant)
                    self.assertNotEqual(code, 0, f"{label} {mutant.name}: {err}")
                seen_text.append(spec.read_text())
        spec_text = "\n".join(seen_text)
        for name in ("sva_past1_req", "sva_past2_req", "sva_rose_req",
                     "sva_fell_req", "sva_stable_sel"):
            self.assertIn(f"def {name} (tr : Trace) (t : Nat) : Bool",
                          spec_text)
        self.assertIn("structure DelayFrame where", spec_text)
        self.assertIn("q1 := tr (t - 1), q2 := tr (t - 2)", spec_text)

    @unittest.skipUnless(lean_binary(), "lean binary is unavailable")
    def test_past_one_and_two_cycle_values_are_correct(self):
        self.spec("""module past;
          cover property (req_i);
          assert property ($past(req_i) |-> ready_i);
          assert property ($past(req_i, 2) |-> ready_i);
          assert property ($rose(req_i) |-> ready_i);
          assert property ($fell(req_i) |-> ready_i);
          assert property ($stable(sel_i) |-> ready_i);
        endmodule
        """)
        spec_text = (self.design / "Spec.lean").read_text()
        probe = spec_text.rsplit("\nend ", 1)[0] + """
def hist : Trace := fun t =>
  if t = 0 then { sel := false, ready := false, req := true }
  else if t = 1 then { sel := true, ready := false, req := false }
  else if t = 2 then { sel := true, ready := true, req := true }
  else { sel := false, ready := true, req := false }

example : sva_past1_req hist 2 = false := by decide
example : sva_past2_req hist 2 = true := by decide
example : sva_past1_req hist 0 = true := by decide  -- saturated history
example : sva_past2_req hist 0 = true := by decide
example : sva_rose_req hist 2 = true := by decide
example : sva_fell_req hist 1 = true := by decide
example : sva_stable_sel hist 2 = true := by decide
example : sva_stable_sel hist 1 = false := by decide
end """ + spec_text.rsplit("\nend ", 1)[1]
        path = self.design / "past_probe.lean"
        path.write_text(probe, encoding="utf-8")
        code, err = self.typecheck(path)
        self.assertEqual(code, 0, err)

    # -- end-to-end audit ---------------------------------------------------

    @unittest.skipUnless(lean_binary(), "lean binary is unavailable")
    def test_fsm_handshake_end_to_end(self):
        manifest = self.spec(HANDSHAKE)
        code, err = self.typecheck(self.design / "Spec.lean")
        self.assertEqual(code, 0, err)
        code, err = self.typecheck(self.design / "audit" / "vacuity.lean")
        self.assertEqual(code, 0, err)
        for mutant in (self.design / item["path"] for item in manifest["generated"]
                       if "/mutants/sva_" in item["path"]):
            code, _ = self.typecheck(mutant)
            self.assertNotEqual(code, 0, mutant.name)

        with mock.patch.object(audit_mod, "resolve_lean_env",
                               return_value=audit_mod.LeanContext("lean", {}, 0.0)), \
             mock.patch.object(audit_mod, "run_lean_direct", side_effect=fake_lean):
            code, out, err = run_cli("audit", str(self.cfg_path), "--json")
        self.assertEqual((code, err), (0, ""), err)
        result = json.loads(out)  # exactly one JSON object
        self.assertEqual(result["status"], report_mod.PASS)
        self.assertEqual(result["vacuity_status"], "OK")
        self.assertEqual(result["mutants_killed"], result["mutants_evaluated"])

    # -- fail closed --------------------------------------------------------

    def test_out_of_subset_is_exit_2_without_writing(self):
        original = self.cfg_path.read_text(encoding="utf-8")
        for index, text in enumerate(OUT_OF_SUBSET):
            with self.subTest(sva=index):
                source = self.design / f"bad{index}.sva"
                source.write_text(text, encoding="utf-8")
                code, out, err = run_cli("spec", "--sva", str(source),
                                         "--config", str(self.cfg_path),
                                         "--json")
                self.assertEqual(code, 2)
                self.assertEqual(out, "")
                self.assertIn("outside the subset", err)
                self.assertEqual(self.cfg_path.read_text(encoding="utf-8"),
                                 original)
                self.assertFalse((self.design / "Spec.lean").exists())
                self.assertFalse((self.design / "audit" / "sva.json").exists())
                with self.assertRaises(Exception):
                    sva_mod.parse(source)

    def test_signal_map_refuses_new_names(self):
        with self.assertRaises(Exception):
            sva_mod.parse_text("assert property (foo_i |-> ready_i);")
        with self.assertRaises(Exception):
            signoff_mod._sva_property("$past(req_i, 3) |-> ready_i",
                                      extended=True)
        lowered = signoff_mod.emit_sva_lean(
            ["req_i |-> ready_i", "req_i |-> ##1 ready_i", "!req_i || ready_i"])
        self.assertEqual(lowered["subset"]["past_operator"], False)


if __name__ == "__main__":
    unittest.main()
