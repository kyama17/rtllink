"""issue #156 Task 5: bounded fixed/range SVA delays in ``spec --sva``.

The direct SVA->Lean extended subset (issue #100 / #156) accepts fixed
delays ``##N`` and bounded ranges ``##[m:n]`` with ``0 <= N,m,n <= 8`` and
lowers them to single-clock, two-valued Lean propositions over the emitter's
``PORT_ATOMS`` signal map.  The #58 ``emit_sva_lean`` fixture remains
untouched and keeps rejecting these operators.  Unbounded/variable/reversed/
over-limit delays and multi-clock/four-valued/disable-iff constructs fail
closed with no files written.

Lean typechecking tests are skipped only when the pinned lean binary is not
available; they run against temporary design directories (never the bundled
examples).

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue156_sva_delay -v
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

from rtllink import cli as cli_mod              # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from rtllink import sva as sva_mod              # noqa: E402
from rtllink.config import ConfigError           # noqa: E402

ACCEPTED = (
    ("plain", "req_i |-> ready_i", 0, 0, "sva_req_imply_ready_witness"),
    ("delay0", "req_i |-> ##0 ready_i", 0, 0,
     "sva_req_imply_ready_delay0_witness"),
    ("delay1", "req_i |-> ##1 ready_i", 1, 1,
     "sva_req_imply_ready_delay1_witness"),
    ("delay2", "req_i |-> ##2 ready_i", 2, 2,
     "sva_req_imply_ready_delay2_witness"),
    ("range", "req_i |-> ##[1:3] ready_i", 1, 3,
     "sva_req_imply_ready_delay1_3_witness"),
    ("range_single", "req_i |-> ##[2:2] ready_i", 2, 2,
     "sva_req_imply_ready_delay2_2_witness"),
    ("consec", "req_i |=> ready_i", 1, 1,
     "sva_req_consec_ready_witness"),
    ("consec_delay", "req_i |=> ##2 ready_i", 3, 3,
     "sva_req_consec_ready_delay3_witness"),
    ("consec_range", "req_i |=> ##[1:2] ready_i", 2, 3,
     "sva_req_consec_ready_delay2_3_witness"),
    ("rose_past", "$rose(req_i) |-> ##2 $past(ready_i,2)", 2, 2,
     "sva_req_rose_imply_ready_past2_delay2_witness"),
)

REJECTED = (
    "req_i |-> ##[1:$] ready_i",
    "req_i |-> ##[*] ready_i",
    "req_i |-> ##[+] ready_i",
    "req_i |-> ##[$] ready_i",
    "req_i |-> ##9 ready_i",
    "req_i |-> ##[1:9] ready_i",
    "req_i |-> ##[3:1] ready_i",
    "req_i |-> ##n ready_i",
    "req_i |-> ##1 ##2 ready_i",
    "##1 req_i |-> ready_i",
    "!req_i || ##1 ready_i",
    "##1 ready_i",
    "req_i |-> ##[1] ready_i",
    "@(posedge clk_i) req_i |-> ready_i",
    "req_i |-> ready_i === 1'bx",
    "disable iff (sel_i) req_i |-> ready_i",
    "$past(req_i, 3) |-> ready_i",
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
    design = tmp / "design"
    design.mkdir()
    (design / "data").mkdir()
    shutil.copy2(EXAMPLE / "data" / "prim_fifo_d2_w8.json",
                 design / "data" / "prim_fifo_d2_w8.json")
    contract = {
        "task_id": "issue156_sva_delay_fixture",
        "title": "bounded SVA delay fixture",
        "nl_spec": "A fixture with a pinned image and bounded SVA delays.",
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


class BoundedDelayParserTests(unittest.TestCase):
    def test_accepted_delays_and_legacy_names(self):
        for label, prop, low, high, theorem in ACCEPTED:
            with self.subTest(label=label):
                item = signoff_mod._sva_property(prop, extended=True)
                self.assertEqual((item["delay_min"], item["delay_max"]),
                                 (low, high))
                self.assertEqual(item["theorem"], theorem)
                if low == high:
                    self.assertEqual(item["delay"], low)
                else:
                    self.assertIsNone(item["delay"])

    def test_rejected_delays_and_out_of_subset_fail_closed(self):
        for prop in REJECTED:
            with self.subTest(prop=prop):
                with self.assertRaises(ConfigError) as ctx:
                    signoff_mod._sva_property(prop, extended=True)
                self.assertIn("outside the subset", str(ctx.exception))

    def test_hash58_fixture_remains_untouched(self):
        with self.assertRaises(ConfigError):
            signoff_mod.emit_sva_lean(["req_i |-> ##2 ready_i"])
        with self.assertRaises(ConfigError):
            signoff_mod.emit_sva_lean(["req_i |-> ##[1:3] ready_i"])
        lowered = signoff_mod.emit_sva_lean(["req_i |-> ##1 ready_i"])
        self.assertFalse(lowered["subset"]["past_operator"])
        self.assertEqual(lowered["subset"]["operators"], ["!", "||", "|->", "##1"])
        self.assertEqual(lowered["properties"][0]["theorem"],
                         "sva_req_imply_ready_delay1_witness")


class BoundedDelayCliTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue156-sva-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.design = make_design(self.tmp)
        self.cfg_path = self.design / "design.toml"
        self.lean = lean_binary()

    def spec(self, text: str, *, name: str = "spec.sva") -> dict:
        source = self.design / name
        source.write_text(text, encoding="utf-8")
        code, out, err = run_cli("spec", "--sva", str(source),
                                 "--config", str(self.cfg_path), "--json")
        self.assertEqual((code, err), (0, ""), err)
        payload = json.loads(out)
        record = json.loads((self.design / "audit" / "sva.json").read_text())
        self.assertEqual(record["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"}))
        return payload

    def typecheck(self, path: Path) -> tuple[int, str]:
        proc = subprocess.run([self.lean, str(path)], capture_output=True,
                              text=True, timeout=120)
        return proc.returncode, (proc.stdout + proc.stderr).strip()

    def test_manifest_and_generated_lean_shape(self):
        manifest = self.spec("""module bounded;
          cover property (req_i);
          cover property (ready_i |-> ##[1:3] sel_i);
          assert property (req_i |-> ##0 ready_i);
          assert property (req_i |-> ##2 ready_i);
          assert property (req_i |-> ##[1:3] ready_i);
          assert property (req_i |=> ##2 ready_i);
          assert property ($rose(req_i) |-> ##[1:2] $past(ready_i,2));
        endmodule
        """)
        subset = manifest["subset"]
        self.assertTrue(subset["single_clock"])
        self.assertTrue(subset["two_valued"])
        self.assertTrue(subset["bounded_delay"])
        self.assertEqual(subset["bounded_delay_max"], 8)
        self.assertTrue(subset["bounded_delay_range"])
        for operator in ("##N", "##[m:n]", "|=>", "$past"):
            self.assertIn(operator, subset["operators"])
        by_text = {item["text"]: item for item in manifest["properties"]}
        self.assertEqual(by_text["req_i |-> ##[1:3] ready_i"]["delay_min"], 1)
        self.assertEqual(by_text["req_i |-> ##[1:3] ready_i"]["delay_max"], 3)
        self.assertIsNone(by_text["req_i |-> ##[1:3] ready_i"]["delay"])
        self.assertEqual(by_text["req_i |-> ##2 ready_i"]["delay"], 2)

        spec_text = (self.design / "Spec.lean").read_text(encoding="utf-8")
        self.assertIn("def sva_bounded_delay (q : Nat → Bool)", spec_text)
        self.assertIn("def sva_not_or_range", spec_text)
        self.assertIn("(tr (t + 2)).ready", spec_text)
        self.assertIn("(tr (t + 3)).ready", spec_text)
        self.assertIn("sva_not_or_range (tr t).req "
                      "(fun d => (tr (t + d)).ready) 1 3", spec_text)
        self.assertIn("(hlo : 1 ≤ k) (hhi : k ≤ 3)", spec_text)
        self.assertIn("sva_not_or_range (sva_rose_req tr t) "
                      "(fun d => (sva_past2_ready tr (t + d))) 1 2",
                      spec_text)
        vacuity = (self.design / "audit" / "vacuity.lean").read_text(
            encoding="utf-8")
        self.assertIn("sva_not_or_range", vacuity)
        self.assertIn("exact Or.inr ⟨1, by decide, by decide, by decide⟩",
                      vacuity)

    def test_out_of_subset_cli_is_exit_2_without_writing(self):
        original = self.cfg_path.read_text(encoding="utf-8")
        for index, prop in enumerate(REJECTED[:10]):
            with self.subTest(prop=prop):
                source = self.design / f"bad{index}.sva"
                source.write_text(
                    f"module bad; assert property ({prop}); endmodule\n",
                    encoding="utf-8")
                code, out, err = run_cli("spec", "--sva", str(source),
                                         "--config", str(self.cfg_path),
                                         "--json")
                self.assertEqual(code, 2)
                self.assertEqual(out, "")
                self.assertIn("outside the subset", err)
                self.assertEqual(
                    self.cfg_path.read_text(encoding="utf-8"), original)
                self.assertFalse((self.design / "Spec.lean").exists())
                self.assertFalse(
                    (self.design / "audit" / "sva.json").exists())

    @unittest.skipUnless(lean_binary(), "lean binary is unavailable")
    def test_generated_lean_and_vacuity_typecheck_and_mutants_fail(self):
        manifest = self.spec("""module bounded;
          cover property (req_i);
          cover property (ready_i |-> ##[1:3] sel_i);
          cover property ($rose(ready_i) |-> ##2 req_chk_i);
          cover property ($rose(req_i) |-> ##[1:2] $rose(req_i));
          assert property (req_i |-> ##0 ready_i);
          assert property (req_i |-> ##2 ready_i);
          assert property (req_i |-> ##[1:3] ready_i);
          assert property (req_i |-> ##[2:2] ready_i);
          assert property (req_i |=> ##2 ready_i);
          assert property ($rose(req_i) |-> ##[1:2] $past(ready_i,2));
        endmodule
        """)
        code, err = self.typecheck(self.design / "Spec.lean")
        self.assertEqual(code, 0, err)
        code, err = self.typecheck(self.design / "audit" / "vacuity.lean")
        self.assertEqual(code, 0, err)
        mutants = [self.design / item["path"]
                   for item in manifest["generated"]
                   if "/mutants/sva_" in item["path"]]
        self.assertTrue(mutants)
        for mutant in mutants:
            code, err = self.typecheck(mutant)
            self.assertNotEqual(code, 0, f"{mutant.name}: {err}")

    @unittest.skipUnless(lean_binary(), "lean binary is unavailable")
    def test_fixed_and_range_semantics_boundaries(self):
        self.spec("""module semantics;
          cover property (req_i);
          assert property (req_i |-> ##0 ready_i);
          assert property (req_i |-> ##2 ready_i);
          assert property (req_i |-> ##[1:3] ready_i);
          assert property (req_i |-> ##[1:2] ready_i);
        endmodule
        """)
        spec_text = (self.design / "Spec.lean").read_text(encoding="utf-8")
        probe = spec_text.rsplit("\nend ", 1)[0] + """
def probeTr : Trace := fun t =>
  if t = 0 then { ready := false, req := true }
  else if t = 1 then { ready := false, req := false }
  else if t = 2 then { ready := false, req := true }
  else if t = 3 then { ready := true, req := false }
  else if t = 4 then { ready := true, req := false }
  else { ready := false, req := false }

-- ##0: consequent is checked at the antecedent cycle (t=0 fails, t=1 holds).
example : ¬ sva_req_imply_ready_delay0 probeTr 0 := by
  unfold sva_req_imply_ready_delay0 sva_not_or
  decide
example : sva_req_imply_ready_delay0 probeTr 1 := by
  unfold sva_req_imply_ready_delay0 sva_not_or
  decide
-- ##2: ready at t+2 is false at t=0, true at t=2.
example : ¬ sva_req_imply_ready_delay2 probeTr 0 := by
  unfold sva_req_imply_ready_delay2 sva_not_or
  decide
example : sva_req_imply_ready_delay2 probeTr 2 := by
  unfold sva_req_imply_ready_delay2 sva_not_or
  decide
-- ##[1:3]: ready is true at k=3 (inside), hence property holds at t=0.
example : sva_req_imply_ready_delay1_3 probeTr 0 := by
  unfold sva_req_imply_ready_delay1_3 sva_not_or_range sva_bounded_delay
  exact Or.inr ⟨3, by decide, by decide, by decide⟩
-- ##[1:2]: ready is true only at k=3, outside the bounded range.
example : ¬ sva_req_imply_ready_delay1_2 probeTr 0 := by
  unfold sva_req_imply_ready_delay1_2 sva_not_or_range sva_bounded_delay
  rintro (hfalse | ⟨k, h1, h2, hk⟩)
  · simp [probeTr] at hfalse
  · have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl <;> simp [probeTr] at hk
end """ + spec_text.rsplit("\nend ", 1)[1]
        path = self.design / "semantics_probe.lean"
        path.write_text(probe, encoding="utf-8")
        code, err = self.typecheck(path)
        self.assertEqual(code, 0, err)

    def test_version_and_existing_evidence_stay_additive(self):
        pyproject = (ROOT / "pyproject.toml").read_text(encoding="utf-8")
        self.assertRegex(pyproject, r'(?m)^version = "0\.5\.12"$')
        lean = (ROOT / "lean" / "RTLLink" / "Spec" /
                "SvaLeanFixture.lean").read_text(encoding="utf-8")
        self.assertNotIn("sva_bounded_delay", lean)
        self.assertNotIn("sva_not_or_range", lean)


if __name__ == "__main__":
    unittest.main()
