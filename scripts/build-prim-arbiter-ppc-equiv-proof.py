#!/usr/bin/env python3
"""Assemble the full kernel-equivalence proof for prim_arbiter_ppc two images.

The two emitted generic models are inlined byte-for-byte (minus their top-level
`import Std`, which the assembled file provides once).  Everything after the
models is hand-written proof infrastructure; no model bytes are edited.

Usage: python3 scripts/build-prim-arbiter-ppc-equiv-proof.py [--check]
"""
from __future__ import annotations

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples" / "prim_arbiter_ppc"
MODEL_B = EX / "gen" / "PrimArbiterPpcSlang.lean"
MODEL_A = EX / "gen" / "PrimArbiterPpcIndep.lean"
OUT = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimArbiterPpcEquiv.lean"
STANDALONE = EX / "evidence" / "lean" / "PrimArbiterPpcEquiv.lean"

HEADER = r'''import Std

/-!
  issue #156 Task 4: kernel equivalence proof for the two emitted
  `prim_arbiter_ppc` generic models (N=4, EnDataPort=0, DW=32).

  Image B (module `prim_arbiter_ppc`) is the 19-cell byte-unmodified
  OpenTitan RTL image from Yosys 0.48+80 + slang.so; image A (module
  `prim_arbiter_ppc_indep`) is the same RTL from Yosys 0.71+164 + slang.so
  with `rename prim_arbiter_ppc prim_arbiter_ppc_indep` and `setundef -zero`.
  The two generated generic models are inlined below byte-for-byte (minus
  their top-level `import Std`, which this file provides once).

  The proof quantifies over ALL state bits (the single 4-bit mask register)
  and ALL inputs (including data_i[127:0], req_i, rst_ni, ready_i and
  req_chk_i).  No control-fixed case split is used.  No bv_decide,
  native_decide, sorry or hand-written axiom is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

'''

EQUIV = r'''
namespace RTLLink.Spec.Gen.PrimArbiterPpcEquiv

abbrev ASt := RTLLink.Spec.Gen.PrimArbiterPpcIndep.GState
abbrev BSt := RTLLink.Spec.Gen.PrimArbiterPpc.GState
abbrev AIn := RTLLink.Spec.Gen.PrimArbiterPpcIndep.Input
abbrev BIn := RTLLink.Spec.Gen.PrimArbiterPpc.Input
abbrev AOut := RTLLink.Spec.Gen.PrimArbiterPpcIndep.Output
abbrev BOut := RTLLink.Spec.Gen.PrimArbiterPpc.Output

def toB (s : ASt) : BSt :=
  { r_gen_normal_case_mask := s.r_gen_normal_case_mask }

def toIn (i : AIn) : BIn :=
  { clk_i := i.clk_i, data_i := i.data_i, ready_i := i.ready_i,
    req_chk_i := i.req_chk_i, req_i := i.req_i, rst_ni := i.rst_ni }

def same (a : ASt) (b : BSt) : Prop :=
  a.r_gen_normal_case_mask = b.r_gen_normal_case_mask

def sameOut (a : AOut) (b : BOut) : Prop :=
  a.data_o = b.data_o ∧ a.gnt_o = b.gnt_o ∧ a.idx_o = b.idx_o ∧
  a.valid_o = b.valid_o

theorem bit1_eq_zero_or_one (b : BitVec 1) :
    b = 0#1 ∨ b = 1#1 := by
  have hlt := BitVec.isLt b
  have hval : b.toNat = 0 ∨ b.toNat = 1 := by
    simp at hlt
    omega
  cases hval with
  | inl h => left; apply BitVec.eq_of_toNat_eq; simpa using h
  | inr h => right; apply BitVec.eq_of_toNat_eq; simpa using h

theorem pad_cond_bit1 (b : BitVec 1) :
    (0#1 ++ (if b = 1#1 then (1#1 : BitVec 1) else 0#1)) =
      (if b = 1#1 then (1#2 : BitVec 2) else 0#2) := by
  rcases bit1_eq_zero_or_one b with rfl | rfl <;> decide

/-- init: both images reset the mask register to zero. -/
theorem primarbiterppc_init_eq :
    same RTLLink.Spec.Gen.PrimArbiterPpcIndep.init
         RTLLink.Spec.Gen.PrimArbiterPpc.init := by
  simp [same, RTLLink.Spec.Gen.PrimArbiterPpcIndep.init,
        RTLLink.Spec.Gen.PrimArbiterPpc.init]

/-- step: full one-step equivalence over all state bits (4-bit mask) and all
    inputs (including the 128-bit data_i bus and req_chk_i). -/
theorem primarbiterppc_step_eq (s : ASt) (i : AIn) :
    same (RTLLink.Spec.Gen.PrimArbiterPpcIndep.step s i)
         (RTLLink.Spec.Gen.PrimArbiterPpc.step (toB s) (toIn i)) := by
  cases s
  cases i
  simp [same, toB, toIn, RTLLink.Spec.Gen.PrimArbiterPpcIndep.step,
        RTLLink.Spec.Gen.PrimArbiterPpc.step]

/-- out: all four primary outputs agree for every state and input. -/
theorem primarbiterppc_out_eq (s : ASt) (i : AIn) :
    sameOut (RTLLink.Spec.Gen.PrimArbiterPpcIndep.out s i)
            (RTLLink.Spec.Gen.PrimArbiterPpc.out (toB s) (toIn i)) := by
  cases s
  cases i
  simp [sameOut, toB, toIn, RTLLink.Spec.Gen.PrimArbiterPpcIndep.out,
        RTLLink.Spec.Gen.PrimArbiterPpc.out, pad_cond_bit1]

#print axioms primarbiterppc_init_eq
#print axioms primarbiterppc_step_eq
#print axioms primarbiterppc_out_eq

end RTLLink.Spec.Gen.PrimArbiterPpcEquiv
'''


def model_body(path: Path) -> str:
    text = path.read_text(encoding="utf-8")
    start = text.index("namespace ")
    return text[start:].rstrip() + "\n"


def assemble() -> str:
    return HEADER + model_body(MODEL_B) + "\n" + model_body(MODEL_A) + EQUIV


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    content = assemble()
    if args.check:
        for path in (OUT, STANDALONE):
            if not path.is_file() or path.read_text(encoding="utf-8") != content:
                print(f"stale or missing: {path}")
                return 1
        print("prim_arbiter_ppc equivalence proof is up to date")
        return 0
    OUT.parent.mkdir(parents=True, exist_ok=True)
    STANDALONE.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(content, encoding="utf-8")
    STANDALONE.write_text(content, encoding="utf-8")
    print(f"wrote {OUT}")
    print(f"wrote {STANDALONE}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
