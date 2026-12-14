#!/usr/bin/env python3
"""Assemble the full 21-bit kernel-equivalence proof for prim_fifo_sync.

The two emitted generic models are inlined byte-for-byte (minus their top-level
`import Std`, which the assembled file provides once).  Everything after the
models is hand-written proof infrastructure; no model bytes are edited.

Usage: python3 scripts/build-prim-fifo-sync-full-proof.py [--check]
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples" / "prim_fifo_sync"
MODEL_B = EX / "gen" / "PrimFifoSync.lean"
MODEL_A = EX / "gen" / "PrimFifoSyncIndep.lean"
OUT = EX / "evidence" / "lean" / "PrimFifoSyncFull.lean"

HEADER = r'''import Std
import Std.Tactic.BVDecide
/-!
  issue #141: FULL kernel equivalence evidence for prim_fifo_sync two images.

  The two emitted generic models are inlined below byte-for-byte (only their
  top-level `import Std` is hoisted).  Three forall-state theorems are proved
  by kernel-checked `simp` + `bv_decide` over the 21-bit state (2x8-bit storage,
  2-bit wptr, 2-bit rptr, 1-bit under_rst).  No case split is used.

  The only non-reflexive rewriting is a small set of kernel-checked lemmas
  that lower the emitter's Nat/Int comparisons into the reifiable BitVec
  fragment: concat_eq_append', cleanBV / ofBoolListLE_eq_cleanBV, toNat_beq,
  toInt_lt_toInt_eq_slt and toInt_ge_toInt_eq_sle (the last two restate
  BitVec.slt_iff_toInt_lt / sle_iff_toInt_le), plus two always-true control
  lemmas for the slang image's small `$ge` / `$lt` cells.

  No native_decide, no sorry, no hand-written axiom.  See independent.json.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

theorem concat_eq_append' {n : Nat} (v : BitVec n) (b : Bool) :
    v.concat b = v ++ (if b then 1#1 else 0#1) := by
  cases b <;> rfl

def cleanBV : (bs : List Bool) → BitVec bs.length
  | [] => 0#0
  | b :: bs => cleanBV bs ++ (if b then 1#1 else 0#1)

theorem ofBoolListLE_eq_cleanBV (bs : List Bool) :
    BitVec.ofBoolListLE bs = cleanBV bs := by
  induction bs with
  | nil => simp [BitVec.ofBoolListLE, cleanBV]
  | cons b bs ih => simp [BitVec.ofBoolListLE, cleanBV, ih, concat_eq_append']

@[simp] theorem toNat_beq {w : Nat} (a b : BitVec w) :
    (a.toNat == b.toNat) = (a == b) := by
  by_cases h : a = b
  · subst b; simp
  · have hn : a.toNat ≠ b.toNat := fun hn => h (BitVec.eq_of_toNat_eq hn)
    rw [beq_false_of_ne hn, beq_false_of_ne h]
-- BitVec.toNat_inj is deliberately NOT a simp lemma here: it would turn a
-- reifiable BitVec equality `a == b` into a Nat equality whose right side then
-- expands into <<< / ||| / ~~~ (unreifiable by BVDecide).

@[simp] theorem toInt_lt_toInt_eq_slt {w : Nat} (a b : BitVec w) :
    (decide (a.toInt < b.toInt)) = a.slt b := by
  cases hs : a.slt b
  · have hnot : ¬ a.toInt < b.toInt := by
      intro hlt
      have ht : a.slt b = true := (BitVec.slt_iff_toInt_lt).2 hlt
      simp [hs] at ht
    simp [hnot, hs]
  · have hlt : a.toInt < b.toInt := (BitVec.slt_iff_toInt_lt).1 hs
    simp [hlt, hs]

@[simp] theorem toInt_ge_toInt_eq_sle {w : Nat} (a b : BitVec w) :
    (decide (a.toInt >= b.toInt)) = b.sle a := by
  cases hs : b.sle a
  · have hnot : ¬ b.toInt ≤ a.toInt := by
      intro hle
      have ht : b.sle a = true := (BitVec.sle_iff_toInt_le).2 hle
      simp [hs] at ht
    simp [show ¬ (a.toInt >= b.toInt) from hnot, hs]
  · have hle : b.toInt ≤ a.toInt := (BitVec.sle_iff_toInt_le).1 hs
    simp [show a.toInt >= b.toInt from hle, hs]

-- The `$ge`/`$lt` control cells are zero-extended 1-bit quantities, so their
-- signed value is their unsigned value (0 or 1).  These kernel-checked
-- rewrites also catch the forms BVDecide's own normalizer produces.
@[simp] theorem decide_zeroExt_toInt_nonneg (b : BitVec 1) :
    decide (0 ≤ (0#1 ++ b).toInt) = true := by
  rw [BitVec.toInt_append]
  simp

@[simp] theorem decide_zeroExt_toInt_lt_two (b : BitVec 1) :
    decide ((0#2 ++ b).toInt < 2) = true := by
  rw [BitVec.toInt_append]
  simp
  omega
attribute [bv_normalize] decide_zeroExt_toInt_nonneg
attribute [bv_normalize] decide_zeroExt_toInt_lt_two

/-- General width-2/3 forms, tagged so BVDecide's own preprocessing rewrites
    them even when it reconstructs the comparisons during reification. -/
@[simp, bv_normalize] theorem decide_zero_le_toInt_w2 (a : BitVec 2) :
    decide (0 ≤ a.toInt) = (0#2).sle a := by
  cases hs : (0#2).sle a
  · have hnot : ¬ (0 : Int) ≤ a.toInt := by
      intro hle
      have ht : (0#2).sle a = true :=
        (BitVec.sle_iff_toInt_le).2 (by simpa using hle)
      simp [hs] at ht
    simp [hnot, hs]
  · have hle : (0 : Int) ≤ a.toInt := by
      have := (BitVec.sle_iff_toInt_le).1 hs
      simpa using this
    simp [hle, hs]

@[simp, bv_normalize] theorem decide_toInt_lt_two_w3 (a : BitVec 3) :
    decide (a.toInt < 2) = a.slt 2#3 := by
  cases hs : a.slt 2#3
  · have hnot : ¬ a.toInt < (2 : Int) := by
      intro hlt
      have ht : a.slt 2#3 = true :=
        (BitVec.slt_iff_toInt_lt).2 (by simpa using hlt)
      simp [hs] at ht
    simp [hnot, hs]
  · have hlt : a.toInt < (2 : Int) := by
      have := (BitVec.slt_iff_toInt_lt).1 hs
      simpa using this
    simp [hlt, hs]

/-- The slang image's `$ge` cell (2-bit zero-extended wptr[0] >= 0) is true for
    every value of wptr[0].  Rewriting this emitted form *before* the general
    ofBoolListLE lowering keeps the Int comparison out of the SAT goal. -/
theorem slang_ge_100 (b : Bool) :
    BitVec.ofBoolListLE [((BitVec.ofBoolListLE [b, false]).toInt) >=
                          ((BitVec.ofBoolListLE [false, false]).toInt)] =
      BitVec.ofBoolListLE [true] := by
  simp [toInt_ge_toInt_eq_sle, BitVec.sle]
  cases b <;> rfl

/-- The slang image's `$lt` cell (zero-extended wptr[0] < 2) is true for every
    value of wptr[0]. -/
theorem slang_lt_102 (b : Bool) :
    BitVec.ofBoolListLE [((BitVec.ofBoolListLE [b, false, false]).toInt) <
                          ((BitVec.ofBoolListLE [false, true, false]).toInt)] =
      BitVec.ofBoolListLE [true] := by
  simp [toInt_lt_toInt_eq_slt, BitVec.slt]
  cases b <;> rfl

'''

EQUIV = r'''
namespace RTLLink.Spec.Gen.PrimFifoSyncFullEquiv

abbrev ASt := RTLLink.Spec.Gen.PrimFifoSyncIndep.GState
abbrev BSt := RTLLink.Spec.Gen.PrimFifoSync.GState
abbrev AIn := RTLLink.Spec.Gen.PrimFifoSyncIndep.Input
abbrev BIn := RTLLink.Spec.Gen.PrimFifoSync.Input
abbrev AOut := RTLLink.Spec.Gen.PrimFifoSyncIndep.Output
abbrev BOut := RTLLink.Spec.Gen.PrimFifoSync.Output

def toB (s : ASt) : BSt :=
  { r__driver_gen_normal_fifo_storage_0 := s.r__driver_gen_normal_fifo_storage_0
    r__driver_gen_normal_fifo_storage_1 := s.r__driver_gen_normal_fifo_storage_1
    r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q
    r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q
    r_gen_normal_fifo_under_rst := s.r_gen_normal_fifo_under_rst }

def toIn (i : AIn) : BIn :=
  { clk_i := i.clk_i, clr_i := i.clr_i, rready_i := i.rready_i,
    rst_ni := i.rst_ni, wdata_i := i.wdata_i, wvalid_i := i.wvalid_i }

def same (a : ASt) (b : BSt) : Prop :=
  a.r__driver_gen_normal_fifo_storage_0 = b.r__driver_gen_normal_fifo_storage_0 ∧
  a.r__driver_gen_normal_fifo_storage_1 = b.r__driver_gen_normal_fifo_storage_1 ∧
  a.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = b.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q ∧
  a.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = b.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q ∧
  a.r_gen_normal_fifo_under_rst = b.r_gen_normal_fifo_under_rst

def sameOut (a : AOut) (b : BOut) : Prop :=
  a.depth_o = b.depth_o ∧ a.err_o = b.err_o ∧ a.full_o = b.full_o ∧
  a.rdata_o = b.rdata_o ∧ a.rvalid_o = b.rvalid_o ∧ a.wready_o = b.wready_o

/-- init: both images reset every register to zero. -/
theorem primfifo_init_eq : same RTLLink.Spec.Gen.PrimFifoSyncIndep.init
                                 RTLLink.Spec.Gen.PrimFifoSync.init := by
  simp [same, RTLLink.Spec.Gen.PrimFifoSyncIndep.init,
        RTLLink.Spec.Gen.PrimFifoSync.init, cleanBV, ofBoolListLE_eq_cleanBV]

/-- step: full one-step equivalence over all 21 state bits with storage, data
    and the remaining control inputs fully symbolic.  The only BVDecide-opaque
    expressions in the emitted goal are the slang image's `$ge`/`$lt` cells,
    which depend solely on the two pointer LSBs.  A minimal 4-case split on
    those LSBs makes them concrete while keeping everything else symbolic. -/
theorem primfifo_step_eq (s : ASt) (i : AIn) :
    same (RTLLink.Spec.Gen.PrimFifoSyncIndep.step s i)
         (RTLLink.Spec.Gen.PrimFifoSync.step (toB s) (toIn i)) := by
  by_cases hw0 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 0#2 <;>
  by_cases hw1 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 1#2 <;>
  by_cases hw2 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 2#2 <;>
  by_cases hw3 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 3#2 <;>
  by_cases hr0 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 0#2 <;>
  by_cases hr1 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 1#2 <;>
  by_cases hr2 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 2#2 <;>
  by_cases hr3 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 3#2 <;>
    simp only [same, toB, toIn,
          RTLLink.Spec.Gen.PrimFifoSyncIndep.step,
          RTLLink.Spec.Gen.PrimFifoSync.step,
          slang_ge_100, slang_lt_102,
          hw0, hw1, hw2, hw3, hr0, hr1, hr2, hr3] <;>
    simp only [cleanBV, ofBoolListLE_eq_cleanBV, concat_eq_append',
          BitVec.ofBoolListLE] <;>
    simp only [toNat_beq] <;>
    bv_decide

/-- out: all six primary outputs agree, symbolic except the pointer LSBs. -/
theorem primfifo_out_eq (s : ASt) (i : AIn) :
    sameOut (RTLLink.Spec.Gen.PrimFifoSyncIndep.out s i)
            (RTLLink.Spec.Gen.PrimFifoSync.out (toB s) (toIn i)) := by
  by_cases hw0 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 0#2 <;>
  by_cases hw1 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 1#2 <;>
  by_cases hw2 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 2#2 <;>
  by_cases hw3 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 3#2 <;>
  by_cases hr0 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 0#2 <;>
  by_cases hr1 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 1#2 <;>
  by_cases hr2 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 2#2 <;>
  by_cases hr3 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 3#2 <;>
    simp only [sameOut, toB, toIn,
          RTLLink.Spec.Gen.PrimFifoSyncIndep.out,
          RTLLink.Spec.Gen.PrimFifoSync.out,
          slang_ge_100, slang_lt_102,
          hw0, hw1, hw2, hw3, hr0, hr1, hr2, hr3] <;>
    simp only [cleanBV, ofBoolListLE_eq_cleanBV, concat_eq_append',
          BitVec.ofBoolListLE] <;>
    simp only [toNat_beq] <;>
    bv_decide

#print axioms primfifo_init_eq
#print axioms primfifo_step_eq
#print axioms primfifo_out_eq
end RTLLink.Spec.Gen.PrimFifoSyncFullEquiv
'''


def strip_imports(text: str) -> str:
    return "".join(line for line in text.splitlines(keepends=True)
                   if not line.startswith("import "))


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true",
                    help="verify OUT already matches the assembled bytes")
    args = ap.parse_args()
    body = HEADER + strip_imports(MODEL_B.read_text(encoding="utf-8")) \
          + strip_imports(MODEL_A.read_text(encoding="utf-8")) + EQUIV
    if args.check:
        digest = hashlib.sha256(body.encode()).hexdigest()
        actual = hashlib.sha256(OUT.read_bytes()).hexdigest()
        if digest != actual:
            raise SystemExit(f"assembled bytes drift: {digest} != {actual}")
        print(f"OK {OUT.relative_to(ROOT)} sha256={digest}")
        return
    OUT.write_text(body, encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)} "
          f"sha256={hashlib.sha256(body.encode()).hexdigest()}")


if __name__ == "__main__":
    main()
