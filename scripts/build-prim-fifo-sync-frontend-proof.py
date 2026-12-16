#!/usr/bin/env python3
"""Assemble the issue #156 Task 2 sv2v-vs-slang kernel-equivalence proof.

The three emitted generic models are inlined byte-for-byte (minus their
top-level `import Std`, which the assembled file provides once).  Everything
after the models is hand-written proof infrastructure; no model bytes are
edited.  Writes both the library module and its standalone evidence copy.

Usage: python3 scripts/build-prim-fifo-sync-frontend-proof.py [--check]
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples" / "prim_fifo_sync"
MODEL_B = EX / "gen" / "PrimFifoSync.lean"
MODEL_A = EX / "gen" / "PrimFifoSyncIndep.lean"
MODEL_C = EX / "gen" / "PrimFifoSyncSv2v.lean"
MODULE_OUT = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimFifoSyncFrontendEquiv.lean"
COPY_OUT = EX / "evidence" / "lean" / "PrimFifoSyncFrontendEquiv.lean"

HEADER = r'''import Std
/-!
  issue #156 Task 2: kernel equivalence between the sv2v + Yosys read_verilog
  `prim_fifo_sync_sv2v` emitted model (image C, 49 cells) and both slang
  emitted models (image A = issue #141 Yosys 0.71 read_slang + rename, 47
  cells; image B = Yosys 0.48 read_slang, 53 cells).  The three models are
  inlined below byte-for-byte (only `import Std` is hoisted).  No model bytes
  are edited.

  Quantification is over ALL 21 state bits (storage 2x8 / 16-bit split,
  2-bit wptr, 2-bit rptr, 1-bit under_rst) and ALL inputs.  Proof strategy is
  `simp` + kernel-checked helper lemmas only: no `bv_decide`, no
  `native_decide`, no `sorry`, no hand-written axiom.

  Measured init finding (not hidden): emitter maps Yosys `$adff` ARST_VALUE
  to `init`, so `PrimFifoSyncSv2v.init.under_rst = 1#1`, while the slang
  `$aldff` images have `init.under_rst = 0#1`.  Therefore exact init equality
  is false; this file proves the reset-state init equality (under_rst=1) and
  the under_rst difference witness honestly, while step/out are exact over all
  21 bits.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

'''

EQUIV = r'''namespace RTLLink.Spec.Gen.PrimFifoSyncFrontendEquiv

abbrev CSt := RTLLink.Spec.Gen.PrimFifoSyncSv2v.GState
abbrev ASt := RTLLink.Spec.Gen.PrimFifoSyncIndep.GState
abbrev BSt := RTLLink.Spec.Gen.PrimFifoSync.GState
abbrev CIn := RTLLink.Spec.Gen.PrimFifoSyncSv2v.Input
abbrev AIn := RTLLink.Spec.Gen.PrimFifoSyncIndep.Input
abbrev BIn := RTLLink.Spec.Gen.PrimFifoSync.Input
abbrev COut := RTLLink.Spec.Gen.PrimFifoSyncSv2v.Output
abbrev AOut := RTLLink.Spec.Gen.PrimFifoSyncIndep.Output
abbrev BOut := RTLLink.Spec.Gen.PrimFifoSync.Output

def toA (s : CSt) : ASt :=
  { r__driver_gen_normal_fifo_storage_0 := BitVec.extractLsb' 0 8 s.r_genblk1_gen_normal_fifo_storage
    r__driver_gen_normal_fifo_storage_1 := BitVec.extractLsb' 8 8 s.r_genblk1_gen_normal_fifo_storage
    r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q
    r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q
    r_gen_normal_fifo_under_rst := s.r_genblk1_gen_normal_fifo_under_rst }

def ofA (s : ASt) : CSt :=
  { r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q
    r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q
    r_genblk1_gen_normal_fifo_storage :=
      s.r__driver_gen_normal_fifo_storage_1 ++ s.r__driver_gen_normal_fifo_storage_0
    r_genblk1_gen_normal_fifo_under_rst := s.r_gen_normal_fifo_under_rst }

def toB (s : CSt) : BSt :=
  { r__driver_gen_normal_fifo_storage_0 := BitVec.extractLsb' 0 8 s.r_genblk1_gen_normal_fifo_storage
    r__driver_gen_normal_fifo_storage_1 := BitVec.extractLsb' 8 8 s.r_genblk1_gen_normal_fifo_storage
    r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q
    r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q
    r_gen_normal_fifo_under_rst := s.r_genblk1_gen_normal_fifo_under_rst }

def ofB (s : BSt) : CSt :=
  { r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q
    r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q
    r_genblk1_gen_normal_fifo_storage :=
      s.r__driver_gen_normal_fifo_storage_1 ++ s.r__driver_gen_normal_fifo_storage_0
    r_genblk1_gen_normal_fifo_under_rst := s.r_gen_normal_fifo_under_rst }

def toAIn (i : CIn) : AIn :=
  { clk_i := i.clk_i, clr_i := i.clr_i, rready_i := i.rready_i,
    rst_ni := i.rst_ni, wdata_i := i.wdata_i, wvalid_i := i.wvalid_i }

def toBIn (i : CIn) : BIn :=
  { clk_i := i.clk_i, clr_i := i.clr_i, rready_i := i.rready_i,
    rst_ni := i.rst_ni, wdata_i := i.wdata_i, wvalid_i := i.wvalid_i }

def toAOut (o : COut) : AOut :=
  { depth_o := o.depth_o, err_o := o.err_o, full_o := o.full_o,
    rdata_o := o.rdata_o, rvalid_o := o.rvalid_o, wready_o := o.wready_o }

def toBOut (o : COut) : BOut :=
  { depth_o := o.depth_o, err_o := o.err_o, full_o := o.full_o,
    rdata_o := o.rdata_o, rvalid_o := o.rvalid_o, wready_o := o.wready_o }

theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have hlt := BitVec.isLt b
  have h : b.toNat = 0 ∨ b.toNat = 1 := by simp at hlt; omega
  rcases h with h | h
  · left; apply BitVec.eq_of_toNat_eq; simpa using h
  · right; apply BitVec.eq_of_toNat_eq; simpa using h

theorem bit2_cases (b : BitVec 2) : b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by
  have hlt := BitVec.isLt b
  have h : b.toNat = 0 ∨ b.toNat = 1 ∨ b.toNat = 2 ∨ b.toNat = 3 := by simp at hlt; omega
  rcases h with h | h | h | h
  · left; apply BitVec.eq_of_toNat_eq; simpa using h
  · right; left; apply BitVec.eq_of_toNat_eq; simpa using h
  · right; right; left; apply BitVec.eq_of_toNat_eq; simpa using h
  · right; right; right; apply BitVec.eq_of_toNat_eq; simpa using h

theorem zeroExt8 (w : BitVec 8) : w.setWidth 16 = 0#8 ++ w := by
  apply BitVec.eq_of_toNat_eq
  have hw := BitVec.isLt w
  simp [BitVec.toNat_setWidth, BitVec.toNat_append, Nat.shiftLeft_eq]
  omega

theorem shl8_8 (w : BitVec 8) : (w.setWidth 16) <<< 8 = w ++ 0#8 := by
  apply BitVec.eq_of_toNat_eq
  have hw := BitVec.isLt w
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_append,
    Nat.shiftLeft_eq]
  omega

@[simp] theorem shl8_zeroExt (w : BitVec 8) :
    ((0#8 ++ w) <<< 8) = w ++ 0#8 := by
  rw [← zeroExt8 w, shl8_8]

@[simp] theorem extract_0_8_append (x y : BitVec 8) :
    BitVec.extractLsb' 0 8 (x ++ y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  rw [BitVec.getLsbD_append]
  simp [hi, BitVec.getLsbD_eq_getElem]

@[simp] theorem extract_8_8_append (x y : BitVec 8) :
    BitVec.extractLsb' 8 8 (x ++ y) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  rw [BitVec.getLsbD_append]
  have hnot : ¬ (8 + i < 8) := by omega
  simp [hnot, Nat.add_sub_cancel_left, hi]

@[simp] theorem append_extract_lsb (x : BitVec 16) :
    BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 0 8 x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 8
  · have h1 : i - 8 < 8 := by omega
    simp [BitVec.getLsbD_extractLsb', h, h1, BitVec.getLsbD_eq_getElem]
  · have h1 : i - 8 < 8 := by omega
    have h2 : 8 + (i - 8) = i := by omega
    simp [BitVec.getLsbD_extractLsb', h, h1, h2, BitVec.getLsbD_eq_getElem]

@[simp] theorem extract_0_8_ite {c : Prop} [Decidable c] (a b : BitVec 16) :
    BitVec.extractLsb' 0 8 (if c then a else b) =
    (if c then BitVec.extractLsb' 0 8 a else BitVec.extractLsb' 0 8 b) := by
  by_cases h : c <;> simp [h]

@[simp] theorem extract_8_8_ite {c : Prop} [Decidable c] (a b : BitVec 16) :
    BitVec.extractLsb' 8 8 (if c then a else b) =
    (if c then BitVec.extractLsb' 8 8 a else BitVec.extractLsb' 8 8 b) := by
  by_cases h : c <;> simp [h]

@[simp] theorem extract_0_8_and (x y : BitVec 16) :
    BitVec.extractLsb' 0 8 (x &&& y) =
    BitVec.extractLsb' 0 8 x &&& BitVec.extractLsb' 0 8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi]

@[simp] theorem extract_8_8_and (x y : BitVec 16) :
    BitVec.extractLsb' 8 8 (x &&& y) =
    BitVec.extractLsb' 8 8 x &&& BitVec.extractLsb' 8 8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi]

@[simp] theorem extract_0_8_or (x y : BitVec 16) :
    BitVec.extractLsb' 0 8 (x ||| y) =
    BitVec.extractLsb' 0 8 x ||| BitVec.extractLsb' 0 8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hi]

@[simp] theorem extract_8_8_or (x y : BitVec 16) :
    BitVec.extractLsb' 8 8 (x ||| y) =
    BitVec.extractLsb' 8 8 x ||| BitVec.extractLsb' 8 8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hi]

@[simp] theorem extract_0_8_zero : BitVec.extractLsb' 0 8 (0#16) = 0#8 := by decide
@[simp] theorem extract_8_8_zero : BitVec.extractLsb' 8 8 (0#16) = 0#8 := by decide
@[simp] theorem extract_0_8_ff00 : BitVec.extractLsb' 0 8 0xFF00#16 = 0#8 := by decide
@[simp] theorem extract_8_8_ff00 : BitVec.extractLsb' 8 8 0xFF00#16 = 0xFF#8 := by decide
@[simp] theorem extract_0_8_00ff : BitVec.extractLsb' 0 8 0x00FF#16 = 0xFF#8 := by decide
@[simp] theorem extract_8_8_00ff : BitVec.extractLsb' 8 8 0x00FF#16 = 0#8 := by decide

@[simp] theorem extract_0_8_ushr8 (x : BitVec 16) :
    BitVec.extractLsb' 0 8 (x >>> 8) = BitVec.extractLsb' 8 8 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hi]

theorem setWidth8_ushr8 (x : BitVec 16) :
    BitVec.setWidth 8 (x >>> 8) = BitVec.extractLsb' 8 8 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi]

theorem setWidth8_eq_extract0 (x : BitVec 16) :
    BitVec.setWidth 8 x = BitVec.extractLsb' 0 8 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi]

@[simp] theorem bv_and_one1 (x : BitVec 1) : x &&& 1#1 = x := by
  have hlt := BitVec.isLt x
  have h : x.toNat = 0 ∨ x.toNat = 1 := by simp at hlt; omega
  rcases h with h | h
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, h]
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, h]

@[simp] theorem bv_and_ff8 (x : BitVec 8) : x &&& 255#8 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  have hff : (255#8).getLsbD i = true := by
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hff]
  simp

universe u
@[simp] theorem ite_ite_same {c : Prop} [Decidable c] {α : Sort u} (a b : α) :
    (if c then a else if c then a else b) = if c then a else b := by
  by_cases h : c <;> simp [h]

@[simp] theorem ite_else_ite_same {c : Prop} [Decidable c] {α : Sort u} (a b d : α) :
    (if c then a else if c then b else d) = if c then a else d := by
  by_cases h : c <;> simp [h]

@[simp] theorem ite_then_ite_same {c : Prop} [Decidable c] {α : Sort u} (a b d : α) :
    (if c then (if c then a else b) else d) = if c then a else d := by
  by_cases h : c <;> simp [h]

@[simp] theorem ite_else_ite_nested_context {c p : Prop} [Decidable c] [Decidable p]
    {α : Sort u} (a b a' d : α) :
    (if c then a else if p then b else if c then a' else d) =
    (if c then a else if p then b else d) := by
  by_cases hc : c <;> by_cases hp : p <;> simp [hc, hp]

/-- The 53-cell slang image's redundant `$ge` comparison cell is constant 1. -/
theorem b_ge_cell (w : BitVec 2) :
    (bif (BitVec.sle (BitVec.signExtend 2 (0#1))
      ((0#1) ++ BitVec.extractLsb' 0 1 w)) then (1#1 : BitVec 1) else 0#1) = 1#1 := by
  rcases bit2_cases w with h | h | h | h <;> subst h <;> decide

/-- The 53-cell slang image's redundant `$lt` comparison cell is constant 1. -/
theorem b_lt_cell (w : BitVec 2) :
    (bif (BitVec.slt (BitVec.signExtend 3 ((0#1) ++ BitVec.extractLsb' 0 1 w))
      (2#3)) then (1#1 : BitVec 1) else 0#1) = 1#1 := by
  rcases bit2_cases w with h | h | h | h <;> subst h <;> decide

theorem toA_ofA (s : ASt) : toA (ofA s) = s := by
  rcases s with ⟨s0, s1, rp, wp, ur⟩
  simp [toA, ofA]

theorem ofA_toA (s : CSt) : ofA (toA s) = s := by
  rcases s with ⟨rp, wp, st, ur⟩
  simp [toA, ofA, append_extract_lsb]

theorem toB_ofB (s : BSt) : toB (ofB s) = s := by
  rcases s with ⟨s0, s1, rp, wp, ur⟩
  simp [toB, ofB]

theorem ofB_toB (s : CSt) : ofB (toB s) = s := by
  rcases s with ⟨rp, wp, st, ur⟩
  simp [toB, ofB, append_extract_lsb]

/-- C init equals slang reset-state init (under_rst = 1), not raw slang init. -/
def resetInitA : ASt :=
  { RTLLink.Spec.Gen.PrimFifoSyncIndep.init with
    r_gen_normal_fifo_under_rst := 1#1 }

def resetInitB : BSt :=
  { RTLLink.Spec.Gen.PrimFifoSync.init with
    r_gen_normal_fifo_under_rst := 1#1 }

theorem primfifo_sv2v_vs_indep_init_reset_eq :
    toA RTLLink.Spec.Gen.PrimFifoSyncSv2v.init = resetInitA := by
  simp [toA, resetInitA, RTLLink.Spec.Gen.PrimFifoSyncSv2v.init,
    RTLLink.Spec.Gen.PrimFifoSyncIndep.init]

theorem primfifo_sv2v_vs_indep_init_under_rst_diff :
    (toA RTLLink.Spec.Gen.PrimFifoSyncSv2v.init).r_gen_normal_fifo_under_rst = 1#1 ∧
    RTLLink.Spec.Gen.PrimFifoSyncIndep.init.r_gen_normal_fifo_under_rst = 0#1 := by
  decide

theorem primfifo_sv2v_vs_indep_init_not_eq :
    toA RTLLink.Spec.Gen.PrimFifoSyncSv2v.init ≠
    RTLLink.Spec.Gen.PrimFifoSyncIndep.init := by
  decide

theorem primfifo_sv2v_vs_slang_init_reset_eq :
    toB RTLLink.Spec.Gen.PrimFifoSyncSv2v.init = resetInitB := by
  simp [toB, resetInitB, RTLLink.Spec.Gen.PrimFifoSyncSv2v.init,
    RTLLink.Spec.Gen.PrimFifoSync.init]

theorem primfifo_sv2v_vs_slang_init_under_rst_diff :
    (toB RTLLink.Spec.Gen.PrimFifoSyncSv2v.init).r_gen_normal_fifo_under_rst = 1#1 ∧
    RTLLink.Spec.Gen.PrimFifoSync.init.r_gen_normal_fifo_under_rst = 0#1 := by
  decide

theorem primfifo_sv2v_vs_slang_init_not_eq :
    toB RTLLink.Spec.Gen.PrimFifoSyncSv2v.init ≠
    RTLLink.Spec.Gen.PrimFifoSync.init := by
  decide

/-- step C~A: full 21-bit state / all-input step equivalence. -/
theorem primfifo_sv2v_vs_indep_step_eq (s : CSt) (i : CIn) :
    toA (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step s i) =
    RTLLink.Spec.Gen.PrimFifoSyncIndep.step (toA s) (toAIn i) := by
  obtain ⟨r, w, st, u⟩ := s
  obtain ⟨clk, clr, rdy, rst, wd, wv⟩ := i
  rcases bit2_cases r with hr | hr | hr | hr <;>
  rcases bit2_cases w with hw | hw | hw | hw <;>
  subst hr <;> subst hw <;>
  simp only [toA, toAIn, RTLLink.Spec.Gen.PrimFifoSyncSv2v.step,
    RTLLink.Spec.Gen.PrimFifoSyncIndep.step, zeroExt8, shl8_8,
    shl8_zeroExt, extract_0_8_append, extract_8_8_append,
    extract_0_8_and, extract_8_8_and, extract_0_8_or, extract_8_8_or,
    extract_0_8_zero, extract_8_8_zero, extract_0_8_ff00, extract_8_8_ff00,
    extract_0_8_00ff, extract_8_8_00ff, extract_0_8_ite, extract_8_8_ite,
    extract_0_8_ushr8, bv_and_one1, bv_and_ff8] <;>
  simp [bv_and_one1, bv_and_ff8]

/-- out C~A: all six primary outputs agree for every state and input. -/
theorem primfifo_sv2v_vs_indep_out_eq (s : CSt) (i : CIn) :
    toAOut (RTLLink.Spec.Gen.PrimFifoSyncSv2v.out s i) =
    RTLLink.Spec.Gen.PrimFifoSyncIndep.out (toA s) (toAIn i) := by
  obtain ⟨r, w, st, u⟩ := s
  obtain ⟨clk, clr, rdy, rst, wd, wv⟩ := i
  rcases bit2_cases r with hr | hr | hr | hr <;>
  rcases bit2_cases w with hw | hw | hw | hw <;>
  subst hr <;> subst hw <;>
  simp only [toA, toAIn, toAOut, RTLLink.Spec.Gen.PrimFifoSyncSv2v.out,
    RTLLink.Spec.Gen.PrimFifoSyncIndep.out, zeroExt8, shl8_8,
    shl8_zeroExt, extract_0_8_append, extract_8_8_append,
    extract_0_8_and, extract_8_8_and, extract_0_8_or, extract_8_8_or,
    extract_0_8_zero, extract_8_8_zero, extract_0_8_ff00, extract_8_8_ff00,
    extract_0_8_00ff, extract_8_8_00ff, extract_0_8_ite, extract_8_8_ite,
    extract_0_8_ushr8, setWidth8_ushr8, setWidth8_eq_extract0,
    bv_and_one1, bv_and_ff8] <;>
  simp [bv_and_one1, bv_and_ff8]

/-- step C~B: full 21-bit state / all-input step equivalence (53-cell slang image). -/
theorem primfifo_sv2v_vs_slang_step_eq (s : CSt) (i : CIn) :
    toB (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step s i) =
    RTLLink.Spec.Gen.PrimFifoSync.step (toB s) (toBIn i) := by
  obtain ⟨r, w, st, u⟩ := s
  obtain ⟨clk, clr, rdy, rst, wd, wv⟩ := i
  rcases bit2_cases r with hr | hr | hr | hr <;>
  rcases bit2_cases w with hw | hw | hw | hw <;>
  subst hr <;> subst hw <;>
  simp only [toB, toBIn, RTLLink.Spec.Gen.PrimFifoSyncSv2v.step,
    RTLLink.Spec.Gen.PrimFifoSync.step, zeroExt8, shl8_8,
    shl8_zeroExt, extract_0_8_append, extract_8_8_append,
    extract_0_8_and, extract_8_8_and, extract_0_8_or, extract_8_8_or,
    extract_0_8_zero, extract_8_8_zero, extract_0_8_ff00, extract_8_8_ff00,
    extract_0_8_00ff, extract_8_8_00ff, extract_0_8_ite, extract_8_8_ite,
    extract_0_8_ushr8, bv_and_one1, bv_and_ff8, b_ge_cell, b_lt_cell] <;>
  simp [bv_and_one1, bv_and_ff8]

/-- out C~B: all six primary outputs agree for every state and input. -/
theorem primfifo_sv2v_vs_slang_out_eq (s : CSt) (i : CIn) :
    toBOut (RTLLink.Spec.Gen.PrimFifoSyncSv2v.out s i) =
    RTLLink.Spec.Gen.PrimFifoSync.out (toB s) (toBIn i) := by
  obtain ⟨r, w, st, u⟩ := s
  obtain ⟨clk, clr, rdy, rst, wd, wv⟩ := i
  rcases bit2_cases r with hr | hr | hr | hr <;>
  rcases bit2_cases w with hw | hw | hw | hw <;>
  subst hr <;> subst hw <;>
  simp only [toB, toBIn, toBOut, RTLLink.Spec.Gen.PrimFifoSyncSv2v.out,
    RTLLink.Spec.Gen.PrimFifoSync.out, zeroExt8, shl8_8,
    shl8_zeroExt, extract_0_8_append, extract_8_8_append,
    extract_0_8_and, extract_8_8_and, extract_0_8_or, extract_8_8_or,
    extract_0_8_zero, extract_8_8_zero, extract_0_8_ff00, extract_8_8_ff00,
    extract_0_8_00ff, extract_8_8_00ff, extract_0_8_ite, extract_8_8_ite,
    extract_0_8_ushr8, setWidth8_ushr8, setWidth8_eq_extract0, b_ge_cell,
    b_lt_cell, bv_and_one1, bv_and_ff8] <;>
  simp [bv_and_one1, bv_and_ff8]

#print axioms primfifo_sv2v_vs_indep_init_reset_eq
#print axioms primfifo_sv2v_vs_indep_init_under_rst_diff
#print axioms primfifo_sv2v_vs_indep_init_not_eq
#print axioms primfifo_sv2v_vs_indep_step_eq
#print axioms primfifo_sv2v_vs_indep_out_eq
#print axioms primfifo_sv2v_vs_slang_init_reset_eq
#print axioms primfifo_sv2v_vs_slang_init_under_rst_diff
#print axioms primfifo_sv2v_vs_slang_init_not_eq
#print axioms primfifo_sv2v_vs_slang_step_eq
#print axioms primfifo_sv2v_vs_slang_out_eq
#print axioms toA_ofA
#print axioms ofA_toA
#print axioms toB_ofB
#print axioms ofB_toB
end RTLLink.Spec.Gen.PrimFifoSyncFrontendEquiv
'''


def strip_imports(text: str) -> str:
    return "".join(line for line in text.splitlines(keepends=True)
                   if not line.startswith("import "))


def assembled() -> str:
    return (HEADER + strip_imports(MODEL_B.read_text(encoding="utf-8"))
            + strip_imports(MODEL_A.read_text(encoding="utf-8"))
            + strip_imports(MODEL_C.read_text(encoding="utf-8")) + EQUIV)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true",
                    help="verify both checked-in outputs match assembled bytes")
    args = ap.parse_args()
    body = assembled()
    digest = hashlib.sha256(body.encode()).hexdigest()
    if args.check:
        for out in (MODULE_OUT, COPY_OUT):
            actual = hashlib.sha256(out.read_bytes()).hexdigest()
            if digest != actual:
                raise SystemExit(
                    f"assembled bytes drift: {digest} != {actual} ({out.relative_to(ROOT)})")
        print(f"OK {MODULE_OUT.relative_to(ROOT)} sha256={digest}")
        print(f"OK {COPY_OUT.relative_to(ROOT)} sha256={digest}")
        return
    for out in (MODULE_OUT, COPY_OUT):
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(body, encoding="utf-8")
        print(f"wrote {out.relative_to(ROOT)} sha256={digest}")


if __name__ == "__main__":
    main()
