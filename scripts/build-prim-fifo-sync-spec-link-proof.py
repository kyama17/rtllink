#!/usr/bin/env python3
"""Assemble the issue #156 Task 4 spec-connection kernel proof.

The three unmodified emitted generic models are inlined byte-for-byte (only
their top-level `import Std` is hoisted).  The adapted `PrimFifoD2` / legacy
protocol functional-spec conventions are mirrored formula-for-formula in a
bare-`Std` namespace (with a local point update `upd` equivalent to
`Function.update`); the legacy files are SHA-256 pinned in evidence.  No model
or legacy file bytes are edited.  Writes both the library module and its
standalone evidence copy.

Usage: python3 scripts/build-prim-fifo-sync-spec-link-proof.py [--check]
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
MODULE_OUT = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimFifoSyncSpecLink.lean"
COPY_OUT = EX / "evidence" / "lean" / "PrimFifoSyncSpecLink.lean"

HEADER = r'''import Std
/-!
  issue #156 Task 4 (second half): generic refinement/spec-transfer layer and
  a concrete connection from the legacy adapted-netlist `PrimFifoD2`
  functional specification (`primFifo_one_step` / `primFifo_out`) to the
  three unmodified `prim_fifo_sync` emitted models:
    - image B `RTLLink.Spec.Gen.PrimFifoSync`      (53 cells, slang 0.48)
    - image A `RTLLink.Spec.Gen.PrimFifoSyncIndep` (47 cells, slang 0.71 + rename)
    - image C `RTLLink.Spec.Gen.PrimFifoSyncSv2v`  (49 cells, sv2v + read_verilog)

  The adapted `PrimFifoD2` state/step/out/init formulas (from
  `lean/RTLLink/Spec/Gen/PrimFifoD2.lean`) and the three unmodified models are
  inlined below; only the top-level `import Std` lines are hoisted.  No model
  theorem file is edited; this file is additive.

  Connection scope (deliberately narrow and honest):
    * `clr_i = 0#1` and `rst_ni = 1#1` are required for the one-step
      connection (the adapted model has `clr_i` tied 0 and holds storage on
      reset while the unmodified models may still compute a write during
      reset).
    * the reachable-state invariant `syncInvX s := primFifoInv (decodeX s)`
      keeps `under_rst = 0` and excludes the invalid pointer pair
      `wptr = rptr + 3 (mod 4)`; output equality fails outside it because the
      unmodified `rvalid_o` is not gated by `under_rst`.
    * raw init agrees with `gPost` for slang images B/A; sv2v image C has
      `under_rst = 1#1` and reaches `gPost` after one reset-deasserted
      (warm-up) cycle.
    * no new axiom, no `bv_decide`, no `native_decide`, no `sorry`; proofs use
      finite pointer/input case splits, `simp`, and kernel-checked helper
      lemmas.  `#print axioms` is recorded below and in
      `examples/prim_fifo_sync/evidence/lean/spec_connection.json`.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

'''

GENERIC = r'''namespace RTLLink.Spec.SpecTransfer

/-- A small deterministic Mealy transition system for the generic spec
transfer layer. -/
structure System (S I O : Type) where
  init : S
  step : S → I → S
  out : S → I → O

/-- State trajectory of a system under an input stream. -/
def System.run {S I O : Type} (T : System S I O) (inp : Nat → I) : Nat → S
  | 0 => T.init
  | t + 1 => T.step (T.run inp t) (inp t)

/-- Output trajectory (the input is sampled with the state at each cycle). -/
def System.eval {S I O : Type} (T : System S I O) (inp : Nat → I) (t : Nat) : O :=
  T.out (T.run inp t) (inp t)

/-- A one-step simulation/refinement relation between two systems. -/
structure Refinement {SA IA OA SB IB OB : Type}
    (A : System SA IA OA) (B : System SB IB OB)
    (R : SA → SB → Prop) (inMap : IA → IB) (outMap : OA → OB) : Prop where
  init : R A.init B.init
  step : ∀ a b ia, R a b → R (A.step a ia) (B.step b (inMap ia))
  out : ∀ a b ia, R a b → outMap (A.out a ia) = B.out b (inMap ia)

/-- The relation holds along the whole trajectory. -/
theorem Refinement.run {SA IA OA SB IB OB : Type}
    {A : System SA IA OA} {B : System SB IB OB}
    {R : SA → SB → Prop} {inMap : IA → IB} {outMap : OA → OB}
    (h : Refinement A B R inMap outMap) (inp : Nat → IA) :
    ∀ t : Nat, R (A.run inp t) (B.run (fun t => inMap (inp t)) t)
  | 0 => h.init
  | t + 1 => h.step _ _ _ (Refinement.run h inp t)

/-- Any state/output property of `A` transfers to `B` through `R`. -/
theorem Refinement.property_transfer {SA IA OA SB IB OB : Type}
    {A : System SA IA OA} {B : System SB IB OB}
    {R : SA → SB → Prop} {inMap : IA → IB} {outMap : OA → OB}
    (h : Refinement A B R inMap outMap) (inp : Nat → IA) (t : Nat)
    (P : SA → Prop) (Q : SB → Prop)
    (hmap : ∀ a b, R a b → P a → Q b)
    (hp : P (A.run inp t)) : Q (B.run (fun t => inMap (inp t)) t) :=
  hmap _ _ (h.run inp t) hp

/-- An invariant of `A` transfers to `B` along the whole trajectory. -/
theorem Refinement.invariant_transfer {SA IA OA SB IB OB : Type}
    {A : System SA IA OA} {B : System SB IB OB}
    {R : SA → SB → Prop} {inMap : IA → IB} {outMap : OA → OB}
    (h : Refinement A B R inMap outMap) (inp : Nat → IA)
    (InvA : SA → Prop) (InvB : SB → Prop)
    (hmap : ∀ a b, R a b → InvA a → InvB b)
    (hinv : ∀ t : Nat, InvA (A.run inp t)) :
    ∀ t : Nat, InvB (B.run (fun t => inMap (inp t)) t) :=
  fun t => hmap _ _ (h.run inp t) (hinv t)

/-- The mapped output trajectory agrees at every cycle. -/
theorem Refinement.eval_transfer {SA IA OA SB IB OB : Type}
    {A : System SA IA OA} {B : System SB IB OB}
    {R : SA → SB → Prop} {inMap : IA → IB} {outMap : OA → OB}
    (h : Refinement A B R inMap outMap) (inp : Nat → IA) (t : Nat) :
    outMap (A.eval inp t) = B.eval (fun t => inMap (inp t)) t :=
  h.out _ _ (inp t) (h.run inp t)

end RTLLink.Spec.SpecTransfer

'''

LEGACY = r'''namespace RTLLink.Spec.Gen.PrimFifoSyncSpecLink

/-! ## Standalone mirror of the legacy FIFO protocol and adapted model

The definitions below are the exact formulas used by the standalone proof;
`FifoInput`/`FifoOutput`/`rtlFifoStep`/`rtlFifoOut` mirror
`lean/RTLLink/Protocol/SyncFifo.lean` + `lean/RTLLink/Spec/RtlSyncFifo.lean`
at `N = 1`, and `D2State`/`d2Step`/`d2Out`/`d2Post`/`toRtl`/`primFifoInv`
mirror `lean/RTLLink/Spec/Gen/PrimFifoD2.lean` +
`lean/RTLLink/Spec/PrimFifoLink.lean`.  The only textual deviation is the
standard point update `upd` (equivalent to `Function.update` in Mathlib,
which is not imported by this bare-`Std` evidence file). -/

structure FifoInput (α : Type) where
  inValid : Bool
  inData : α
  outReady : Bool
  deriving Repr

structure FifoOutput (α : Type) where
  outValid : Bool
  outData : Option α
  inReady : Bool
  deriving Repr

def fifoDepth (N : Nat) : Nat := N + 1
theorem fifoDepth_pos (N : Nat) : 0 < fifoDepth N := by simp [fifoDepth]

structure RtlFifoState (α : Type) (N : Nat) where
  head : Nat
  tail : Nat
  count : Nat
  mem : Fin (fifoDepth N) → α

def rtlFifoWrap (N : Nat) (p : Nat) : Nat :=
  if p = fifoDepth N - 1 then 0 else p + 1

def rtlFifoPush {α : Type} (N : Nat) (s : RtlFifoState α N)
    (i : FifoInput α) : Bool :=
  i.inValid && decide (s.count < fifoDepth N)

def rtlFifoPop {α : Type} (N : Nat) (s : RtlFifoState α N)
    (i : FifoInput α) : Bool :=
  i.outReady && decide (0 < s.count)

def upd {α : Type} {n : Nat} (f : Fin n → α) (k : Fin n) (v : α) :
    Fin n → α :=
  fun j => if j = k then v else f j

def rtlFifoStep {α : Type} (N : Nat) (s : RtlFifoState α N)
    (i : FifoInput α) : RtlFifoState α N :=
  let push := rtlFifoPush N s i
  let pop := rtlFifoPop N s i
  { head := if pop then rtlFifoWrap N s.head else s.head
    tail := if push then rtlFifoWrap N s.tail else s.tail
    count := if push then (if pop then s.count else s.count + 1)
             else (if pop then s.count - 1 else s.count)
    mem := if push then
        upd s.mem ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩
          i.inData
      else s.mem }

def rtlFifoOut {α : Type} (N : Nat) (s : RtlFifoState α N)
    (_i : FifoInput α) : FifoOutput α where
  outValid := decide (0 < s.count)
  outData :=
    if 0 < s.count then
      some (s.mem ⟨s.head % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩)
    else none
  inReady := decide (s.count < fifoDepth N)

/-- Mirror of the adapted `PrimFifoD2` state. -/
structure D2State where
  wptr : BitVec 2
  rptr : BitVec 2
  underRst : Bool
  mem : Fin 2 → BitVec 8

def d2Step (s : D2State) (rst_n : Bool) (i : FifoInput (BitVec 8)) : D2State :=
  if !rst_n then
    { wptr := 0, rptr := 0, underRst := true, mem := s.mem }
  else
    let push := i.inValid && (!(s.wptr == s.rptr + 2)) && (!s.underRst)
    let pop := i.outReady && (!(s.wptr == s.rptr)) && (!s.underRst)
    { wptr := if push then s.wptr + 1 else s.wptr
      rptr := if pop then s.rptr + 1 else s.rptr
      underRst := false
      mem := if push then
          upd s.mem ⟨s.wptr.toNat % 2, Nat.mod_lt _ (by decide)⟩ i.inData
        else s.mem }

def d2Out (s : D2State) : FifoOutput (BitVec 8) :=
  { outValid := (!(s.wptr == s.rptr)) && (!s.underRst)
    outData := if (!(s.wptr == s.rptr)) && (!s.underRst) then
        some (s.mem ⟨s.rptr.toNat % 2, Nat.mod_lt _ (by decide)⟩)
      else none
    inReady := (!(s.wptr == s.rptr + 2)) && (!s.underRst) }

def d2Post : D2State :=
  { wptr := 0, rptr := 0, underRst := false, mem := fun _ => 0 }

def toRtl (s : D2State) : RtlFifoState (BitVec 8) 1 where
  head := s.rptr.toNat % 2
  tail := s.wptr.toNat % 2
  count := if s.wptr = s.rptr then 0
           else if s.wptr = s.rptr + 2 then 2
           else 1
  mem := s.mem

def primFifoInv (s : D2State) : Prop :=
  s.underRst = false ∧
    (s.wptr = s.rptr ∨ s.wptr = s.rptr + 1 ∨ s.wptr = s.rptr + 2)

theorem d2State_ext {a b : D2State}
    (hw : a.wptr = b.wptr) (hr : a.rptr = b.rptr)
    (hu : a.underRst = b.underRst) (hm : a.mem = b.mem) : a = b := by
  cases a; cases b; simp_all

end RTLLink.Spec.Gen.PrimFifoSyncSpecLink

'''

PROOF_PART1 = r'''namespace RTLLink.Spec.Gen.PrimFifoSyncSpecLink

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

theorem fin2_cases (k : Fin 2) : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ := by
  rcases k with ⟨n, hn⟩
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with h | h
  · left; subst h; rfl
  · right; subst h; rfl

@[simp] theorem bit1_and_one (x : BitVec 1) : x &&& 1#1 = x := by
  rcases bit1_cases x with h | h <;> subst h <;> decide

@[simp] theorem zeroExt8 (w : BitVec 8) : w.setWidth 16 = 0#8 ++ w := by
  apply BitVec.eq_of_toNat_eq
  have hw := BitVec.isLt w
  simp [BitVec.toNat_setWidth, BitVec.toNat_append, Nat.shiftLeft_eq]
  omega

@[simp] theorem shl8_8 (w : BitVec 8) : (w.setWidth 16) <<< 8 = w ++ 0#8 := by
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

@[simp] theorem bv_and_ff8 (x : BitVec 8) : x &&& 255#8 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  have hff : (255#8).getLsbD i = true := by
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hff]
  simp

@[simp] theorem bv_and_zero8 (x : BitVec 8) : x &&& 0#8 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_and, BitVec.getLsbD_eq_getElem]

@[simp] theorem bv_or_zero8 (x : BitVec 8) : x ||| 0#8 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_or, BitVec.getLsbD_eq_getElem]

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

/-! ## Adapted `PrimFifoD2` mirror: invariant, spec step and output -/

theorem d2_inv_post : primFifoInv d2Post := by
  simp [primFifoInv, d2Post]

theorem d2_inv_step (s : D2State) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) : primFifoInv (d2Step s true i) := by
  obtain ⟨hw, hr, hu, hm⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  obtain ⟨hunder, hcase⟩ := h
  rcases bit2_cases hw with hw0 | hw1 | hw2 | hw3 <;>
  rcases bit2_cases hr with hr0 | hr1 | hr2 | hr3 <;>
  cases hu <;> cases iv <;> cases ory <;>
  simp_all [primFifoInv, d2Step, d2Post]

theorem d2_one_step (s : D2State) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    toRtl (d2Step s true i) = rtlFifoStep 1 (toRtl s) i := by
  obtain ⟨hw, hr, hu, hm⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  obtain ⟨hunder, hcase⟩ := h
  rcases bit2_cases hw with hw0 | hw1 | hw2 | hw3 <;>
  rcases bit2_cases hr with hr0 | hr1 | hr2 | hr3 <;>
  cases hu <;> cases iv <;> cases ory <;>
  simp_all [primFifoInv, d2Step, toRtl, rtlFifoStep, rtlFifoPush, rtlFifoPop,
    rtlFifoWrap, fifoDepth, upd]
  all_goals try (funext k; rcases fin2_cases k with hk | hk <;> subst hk <;> simp [upd])

theorem d2_out (s : D2State) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    d2Out s = rtlFifoOut 1 (toRtl s) i := by
  obtain ⟨hw, hr, hu, hm⟩ := s
  obtain ⟨hunder, hcase⟩ := h
  rcases bit2_cases hw with hw0 | hw1 | hw2 | hw3 <;>
  rcases bit2_cases hr with hr0 | hr1 | hr2 | hr3 <;>
  cases hu <;>
  simp_all [primFifoInv, d2Out, toRtl, rtlFifoOut, fifoDepth]

/-- Trajectory of the adapted model from the post-warm-up state. -/
def d2Run (inp : Nat → FifoInput (BitVec 8)) : Nat → D2State
  | 0 => d2Post
  | t + 1 => d2Step (d2Run inp t) true (inp t)

theorem d2Run_inv (inp : Nat → FifoInput (BitVec 8)) :
    ∀ t : Nat, primFifoInv (d2Run inp t)
  | 0 => d2_inv_post
  | t + 1 => d2_inv_step _ _ (d2Run_inv inp t)
'''

def model_block(path: Path) -> str:
    text = path.read_text(encoding="utf-8")
    return text.replace("import Std\n", "", 1).replace(
        "import RTLLink.Spec.RtlSyncFifo\n", "", 1)

PROOF_TAIL = r'''/-! ## 53-cell slang image B (`PrimFifoSync`) -/

abbrev BSt := RTLLink.Spec.Gen.PrimFifoSync.GState
abbrev BIn := RTLLink.Spec.Gen.PrimFifoSync.Input
abbrev BOut := RTLLink.Spec.Gen.PrimFifoSync.Output

def decodeB (s : BSt) : D2State :=
  { wptr := s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q
    rptr := s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q
    underRst := (s.r_gen_normal_fifo_under_rst == 1#1)
    mem := fun k => if k = ⟨0, by decide⟩ then
        s.r__driver_gen_normal_fifo_storage_0
      else s.r__driver_gen_normal_fifo_storage_1 }

def mapInputB (i : BIn) : FifoInput (BitVec 8) :=
  { inValid := (i.wvalid_i == 1#1)
    inData := i.wdata_i
    outReady := (i.rready_i == 1#1) }

def mapOutputB (o : BOut) : FifoOutput (BitVec 8) :=
  { outValid := (o.rvalid_o == 1#1)
    outData := if o.rvalid_o == 1#1 then some o.rdata_o else none
    inReady := (o.wready_o == 1#1) }

def syncInvB (s : BSt) : Prop :=
  primFifoInv (decodeB s)

theorem primfifo_spec_step_B (s : BSt) (i : BIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvB s) :
    decodeB (RTLLink.Spec.Gen.PrimFifoSync.step s i) =
      d2Step (decodeB s) true (mapInputB i) := by
  obtain ⟨h0, h1, hrp, hwp, hur⟩ := s
  obtain ⟨icl, iclk, irr, irst, iwd, iwv⟩ := i
  simp only [syncInvB, primFifoInv, decodeB] at hinv
  obtain ⟨hunder, hcase⟩ := hinv
  simp only at hunder hclr hrst
  rcases bit2_cases hwp with hwp0 | hwp1 | hwp2 | hwp3 <;>
  rcases bit2_cases hrp with hrp0 | hrp1 | hrp2 | hrp3 <;>
  rcases bit1_cases hur with hur0 | hur1 <;>
  rcases bit1_cases iwv with iwv0 | iwv1 <;>
  rcases bit1_cases irr with irr0 | irr1 <;>
  subst iclk <;> subst irst <;> subst_vars
  all_goals
    simp_all [RTLLink.Spec.Gen.PrimFifoSync.step, d2Step, decodeB, mapInputB, upd,
      bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8]
  all_goals try (funext k; rcases fin2_cases k with hk | hk <;> subst hk <;> simp [upd])

theorem primfifo_spec_out_B (s : BSt) (i : BIn) (hinv : syncInvB s) :
    mapOutputB (RTLLink.Spec.Gen.PrimFifoSync.out s i) = d2Out (decodeB s) := by
  obtain ⟨h0, h1, hrp, hwp, hur⟩ := s
  simp only [syncInvB, primFifoInv, decodeB] at hinv
  obtain ⟨hunder, hcase⟩ := hinv
  rcases bit2_cases hwp with hwp0 | hwp1 | hwp2 | hwp3 <;>
  rcases bit2_cases hrp with hrp0 | hrp1 | hrp2 | hrp3 <;>
  rcases bit1_cases hur with hur0 | hur1 <;>
  subst_vars
  all_goals
    simp_all [RTLLink.Spec.Gen.PrimFifoSync.out, d2Out, decodeB, mapOutputB,
      bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8]

theorem primfifo_spec_inv_step_B (s : BSt) (i : BIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvB s) :
    syncInvB (RTLLink.Spec.Gen.PrimFifoSync.step s i) := by
  rw [syncInvB, primfifo_spec_step_B s i hclr hrst hinv]
  exact d2_inv_step (decodeB s) (mapInputB i) hinv

theorem primfifo_one_step_transfer_B (s : BSt) (i : BIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvB s) :
    toRtl (decodeB (RTLLink.Spec.Gen.PrimFifoSync.step s i)) =
      rtlFifoStep 1 (toRtl (decodeB s)) (mapInputB i) := by
  rw [primfifo_spec_step_B s i hclr hrst hinv]
  exact d2_one_step (decodeB s) (mapInputB i) hinv

theorem primfifo_out_transfer_B (s : BSt) (i : BIn) (hinv : syncInvB s) :
    mapOutputB (RTLLink.Spec.Gen.PrimFifoSync.out s i) =
      rtlFifoOut 1 (toRtl (decodeB s)) (mapInputB i) := by
  rw [primfifo_spec_out_B s i hinv]
  exact d2_out (decodeB s) (mapInputB i) hinv

theorem primfifo_spec_init_B :
    decodeB (RTLLink.Spec.Gen.PrimFifoSync.init : BSt) = d2Post := by
  simp only [decodeB, d2Post, RTLLink.Spec.Gen.PrimFifoSync.init]
  congr 1
  funext k
  rcases fin2_cases k with hk | hk <;> subst hk <;> rfl

def bRun (inp : Nat → BIn) : Nat → BSt
  | 0 => RTLLink.Spec.Gen.PrimFifoSync.init
  | t + 1 => RTLLink.Spec.Gen.PrimFifoSync.step (bRun inp t) (inp t)

theorem primfifo_spec_run_B (inp : Nat → BIn)
    (hvalid : ∀ t : Nat, (inp t).clr_i = 0#1 ∧ (inp t).rst_ni = 1#1) :
    ∀ t : Nat,
      decodeB (bRun inp t) = d2Run (fun t => mapInputB (inp t)) t
  | 0 => primfifo_spec_init_B
  | t + 1 => by
      have hdec := primfifo_spec_run_B inp hvalid t
      have hinv : syncInvB (bRun inp t) := by
        rw [syncInvB, hdec]
        exact d2Run_inv (fun t => mapInputB (inp t)) t
      calc
        decodeB (RTLLink.Spec.Gen.PrimFifoSync.step (bRun inp t) (inp t))
            = d2Step (decodeB (bRun inp t)) true (mapInputB (inp t)) :=
                primfifo_spec_step_B _ _ (hvalid t).1 (hvalid t).2 hinv
        _ = d2Step (d2Run (fun t => mapInputB (inp t)) t) true (mapInputB (inp t)) := by
              rw [hdec]

theorem primfifo_spec_eval_B (inp : Nat → BIn)
    (hvalid : ∀ t : Nat, (inp t).clr_i = 0#1 ∧ (inp t).rst_ni = 1#1)
    (t : Nat) :
    mapOutputB (RTLLink.Spec.Gen.PrimFifoSync.out (bRun inp t) (inp t)) =
      rtlFifoOut 1 (toRtl (d2Run (fun t => mapInputB (inp t)) t))
        (mapInputB (inp t)) := by
  have hdec := primfifo_spec_run_B inp hvalid t
  have hinv : syncInvB (bRun inp t) := by
    rw [syncInvB, hdec]
    exact d2Run_inv (fun t => mapInputB (inp t)) t
  rw [primfifo_out_transfer_B _ _ hinv, hdec]

/-! ## 47-cell slang image A (`PrimFifoSyncIndep`) -/

abbrev ASt := RTLLink.Spec.Gen.PrimFifoSyncIndep.GState
abbrev AIn := RTLLink.Spec.Gen.PrimFifoSyncIndep.Input
abbrev AOut := RTLLink.Spec.Gen.PrimFifoSyncIndep.Output

def decodeA (s : ASt) : D2State :=
  { wptr := s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q
    rptr := s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q
    underRst := (s.r_gen_normal_fifo_under_rst == 1#1)
    mem := fun k => if k = ⟨0, by decide⟩ then
        s.r__driver_gen_normal_fifo_storage_0
      else s.r__driver_gen_normal_fifo_storage_1 }

def mapInputA (i : AIn) : FifoInput (BitVec 8) :=
  { inValid := (i.wvalid_i == 1#1)
    inData := i.wdata_i
    outReady := (i.rready_i == 1#1) }

def mapOutputA (o : AOut) : FifoOutput (BitVec 8) :=
  { outValid := (o.rvalid_o == 1#1)
    outData := if o.rvalid_o == 1#1 then some o.rdata_o else none
    inReady := (o.wready_o == 1#1) }

def syncInvA (s : ASt) : Prop :=
  primFifoInv (decodeA s)

theorem primfifo_spec_step_A (s : ASt) (i : AIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvA s) :
    decodeA (RTLLink.Spec.Gen.PrimFifoSyncIndep.step s i) =
      d2Step (decodeA s) true (mapInputA i) := by
  obtain ⟨h0, h1, hrp, hwp, hur⟩ := s
  obtain ⟨icl, iclk, irr, irst, iwd, iwv⟩ := i
  simp only [syncInvA, primFifoInv, decodeA] at hinv
  obtain ⟨hunder, hcase⟩ := hinv
  simp only at hunder hclr hrst
  rcases bit2_cases hwp with hwp0 | hwp1 | hwp2 | hwp3 <;>
  rcases bit2_cases hrp with hrp0 | hrp1 | hrp2 | hrp3 <;>
  rcases bit1_cases hur with hur0 | hur1 <;>
  rcases bit1_cases iwv with iwv0 | iwv1 <;>
  rcases bit1_cases irr with irr0 | irr1 <;>
  subst iclk <;> subst irst <;> subst_vars
  all_goals
    simp_all [RTLLink.Spec.Gen.PrimFifoSyncIndep.step, d2Step, decodeA, mapInputA, upd,
      bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8]
  all_goals try (funext k; rcases fin2_cases k with hk | hk <;> subst hk <;> simp [upd])

theorem primfifo_spec_out_A (s : ASt) (i : AIn) (hinv : syncInvA s) :
    mapOutputA (RTLLink.Spec.Gen.PrimFifoSyncIndep.out s i) = d2Out (decodeA s) := by
  obtain ⟨h0, h1, hrp, hwp, hur⟩ := s
  simp only [syncInvA, primFifoInv, decodeA] at hinv
  obtain ⟨hunder, hcase⟩ := hinv
  rcases bit2_cases hwp with hwp0 | hwp1 | hwp2 | hwp3 <;>
  rcases bit2_cases hrp with hrp0 | hrp1 | hrp2 | hrp3 <;>
  rcases bit1_cases hur with hur0 | hur1 <;>
  subst_vars
  all_goals
    simp_all [RTLLink.Spec.Gen.PrimFifoSyncIndep.out, d2Out, decodeA, mapOutputA,
      bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8]

theorem primfifo_spec_inv_step_A (s : ASt) (i : AIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvA s) :
    syncInvA (RTLLink.Spec.Gen.PrimFifoSyncIndep.step s i) := by
  rw [syncInvA, primfifo_spec_step_A s i hclr hrst hinv]
  exact d2_inv_step (decodeA s) (mapInputA i) hinv

theorem primfifo_one_step_transfer_A (s : ASt) (i : AIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvA s) :
    toRtl (decodeA (RTLLink.Spec.Gen.PrimFifoSyncIndep.step s i)) =
      rtlFifoStep 1 (toRtl (decodeA s)) (mapInputA i) := by
  rw [primfifo_spec_step_A s i hclr hrst hinv]
  exact d2_one_step (decodeA s) (mapInputA i) hinv

theorem primfifo_out_transfer_A (s : ASt) (i : AIn) (hinv : syncInvA s) :
    mapOutputA (RTLLink.Spec.Gen.PrimFifoSyncIndep.out s i) =
      rtlFifoOut 1 (toRtl (decodeA s)) (mapInputA i) := by
  rw [primfifo_spec_out_A s i hinv]
  exact d2_out (decodeA s) (mapInputA i) hinv

theorem primfifo_spec_init_A :
    decodeA (RTLLink.Spec.Gen.PrimFifoSyncIndep.init : ASt) = d2Post := by
  simp only [decodeA, d2Post, RTLLink.Spec.Gen.PrimFifoSyncIndep.init]
  congr 1
  funext k
  rcases fin2_cases k with hk | hk <;> subst hk <;> rfl

def aRun (inp : Nat → AIn) : Nat → ASt
  | 0 => RTLLink.Spec.Gen.PrimFifoSyncIndep.init
  | t + 1 => RTLLink.Spec.Gen.PrimFifoSyncIndep.step (aRun inp t) (inp t)

theorem primfifo_spec_run_A (inp : Nat → AIn)
    (hvalid : ∀ t : Nat, (inp t).clr_i = 0#1 ∧ (inp t).rst_ni = 1#1) :
    ∀ t : Nat,
      decodeA (aRun inp t) = d2Run (fun t => mapInputA (inp t)) t
  | 0 => primfifo_spec_init_A
  | t + 1 => by
      have hdec := primfifo_spec_run_A inp hvalid t
      have hinv : syncInvA (aRun inp t) := by
        rw [syncInvA, hdec]
        exact d2Run_inv (fun t => mapInputA (inp t)) t
      calc
        decodeA (RTLLink.Spec.Gen.PrimFifoSyncIndep.step (aRun inp t) (inp t))
            = d2Step (decodeA (aRun inp t)) true (mapInputA (inp t)) :=
                primfifo_spec_step_A _ _ (hvalid t).1 (hvalid t).2 hinv
        _ = d2Step (d2Run (fun t => mapInputA (inp t)) t) true (mapInputA (inp t)) := by
              rw [hdec]

theorem primfifo_spec_eval_A (inp : Nat → AIn)
    (hvalid : ∀ t : Nat, (inp t).clr_i = 0#1 ∧ (inp t).rst_ni = 1#1)
    (t : Nat) :
    mapOutputA (RTLLink.Spec.Gen.PrimFifoSyncIndep.out (aRun inp t) (inp t)) =
      rtlFifoOut 1 (toRtl (d2Run (fun t => mapInputA (inp t)) t))
        (mapInputA (inp t)) := by
  have hdec := primfifo_spec_run_A inp hvalid t
  have hinv : syncInvA (aRun inp t) := by
    rw [syncInvA, hdec]
    exact d2Run_inv (fun t => mapInputA (inp t)) t
  rw [primfifo_out_transfer_A _ _ hinv, hdec]

/-! ## 49-cell sv2v image C (`PrimFifoSyncSv2v`) -/

abbrev CSt := RTLLink.Spec.Gen.PrimFifoSyncSv2v.GState
abbrev CIn := RTLLink.Spec.Gen.PrimFifoSyncSv2v.Input
abbrev COut := RTLLink.Spec.Gen.PrimFifoSyncSv2v.Output

def decodeC (s : CSt) : D2State :=
  { wptr := s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q
    rptr := s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q
    underRst := (s.r_genblk1_gen_normal_fifo_under_rst == 1#1)
    mem := fun k => if k = ⟨0, by decide⟩ then
        BitVec.extractLsb' 0 8 s.r_genblk1_gen_normal_fifo_storage
      else BitVec.extractLsb' 8 8 s.r_genblk1_gen_normal_fifo_storage }

def mapInputC (i : CIn) : FifoInput (BitVec 8) :=
  { inValid := (i.wvalid_i == 1#1)
    inData := i.wdata_i
    outReady := (i.rready_i == 1#1) }

def mapOutputC (o : COut) : FifoOutput (BitVec 8) :=
  { outValid := (o.rvalid_o == 1#1)
    outData := if o.rvalid_o == 1#1 then some o.rdata_o else none
    inReady := (o.wready_o == 1#1) }

def syncInvC (s : CSt) : Prop :=
  primFifoInv (decodeC s)

theorem primfifo_spec_step_C (s : CSt) (i : CIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvC s) :
    decodeC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step s i) =
      d2Step (decodeC s) true (mapInputC i) := by
  obtain ⟨hrp, hwp, hst, hur⟩ := s
  obtain ⟨icl, iclk, irr, irst, iwd, iwv⟩ := i
  simp only [syncInvC, primFifoInv, decodeC] at hinv
  obtain ⟨hunder, hcase⟩ := hinv
  simp only at hunder hclr hrst
  rcases bit2_cases hwp with hwp0 | hwp1 | hwp2 | hwp3 <;>
  rcases bit2_cases hrp with hrp0 | hrp1 | hrp2 | hrp3 <;>
  rcases bit1_cases hur with hur0 | hur1 <;>
  rcases bit1_cases iwv with iwv0 | iwv1 <;>
  rcases bit1_cases irr with irr0 | irr1 <;>
  subst iclk <;> subst irst <;> subst_vars
  all_goals
    simp_all [RTLLink.Spec.Gen.PrimFifoSyncSv2v.step, d2Step, decodeC, mapInputC, upd,
      bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8,
      extract_0_8_ushr8, setWidth8_ushr8, setWidth8_eq_extract0]
  all_goals try (funext k; rcases fin2_cases k with hk | hk <;> subst hk <;> simp [upd])

theorem primfifo_spec_out_C (s : CSt) (i : CIn) (hinv : syncInvC s) :
    mapOutputC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.out s i) = d2Out (decodeC s) := by
  obtain ⟨hrp, hwp, hst, hur⟩ := s
  simp only [syncInvC, primFifoInv, decodeC] at hinv
  obtain ⟨hunder, hcase⟩ := hinv
  rcases bit2_cases hwp with hwp0 | hwp1 | hwp2 | hwp3 <;>
  rcases bit2_cases hrp with hrp0 | hrp1 | hrp2 | hrp3 <;>
  rcases bit1_cases hur with hur0 | hur1 <;>
  subst_vars
  all_goals
    simp_all [RTLLink.Spec.Gen.PrimFifoSyncSv2v.out, d2Out, decodeC, mapOutputC,
      bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8,
      extract_0_8_ushr8, setWidth8_ushr8, setWidth8_eq_extract0]

theorem primfifo_spec_inv_step_C (s : CSt) (i : CIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvC s) :
    syncInvC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step s i) := by
  rw [syncInvC, primfifo_spec_step_C s i hclr hrst hinv]
  exact d2_inv_step (decodeC s) (mapInputC i) hinv

theorem primfifo_one_step_transfer_C (s : CSt) (i : CIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvC s) :
    toRtl (decodeC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step s i)) =
      rtlFifoStep 1 (toRtl (decodeC s)) (mapInputC i) := by
  rw [primfifo_spec_step_C s i hclr hrst hinv]
  exact d2_one_step (decodeC s) (mapInputC i) hinv

theorem primfifo_out_transfer_C (s : CSt) (i : CIn) (hinv : syncInvC s) :
    mapOutputC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.out s i) =
      rtlFifoOut 1 (toRtl (decodeC s)) (mapInputC i) := by
  rw [primfifo_spec_out_C s i hinv]
  exact d2_out (decodeC s) (mapInputC i) hinv

theorem primfifo_spec_init_C (i : CIn) (hrst : i.rst_ni = 1#1) :
    decodeC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step
      (RTLLink.Spec.Gen.PrimFifoSyncSv2v.init : CSt) i) = d2Post := by
  obtain ⟨icl, iclk, irr, irst, iwd, iwv⟩ := i
  simp only at hrst
  subst irst
  rcases bit1_cases iclk with iclk0 | iclk1 <;>
  rcases bit1_cases iwv with iwv0 | iwv1 <;>
  rcases bit1_cases irr with irr0 | irr1 <;>
  subst_vars
  all_goals
    apply d2State_ext <;>
    simp_all [RTLLink.Spec.Gen.PrimFifoSyncSv2v.step,
      RTLLink.Spec.Gen.PrimFifoSyncSv2v.init, decodeC, d2Post,
      upd, bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8,
      extract_0_8_ushr8, setWidth8_ushr8, setWidth8_eq_extract0]
  all_goals try (funext k; rcases fin2_cases k with hk | hk <;> subst hk <;> simp)

/-- Run of sv2v image C after one reset-deasserted warm-up cycle. -/
def cRun (inp : Nat → CIn) : Nat → CSt
  | 0 => RTLLink.Spec.Gen.PrimFifoSyncSv2v.init
  | t + 1 => RTLLink.Spec.Gen.PrimFifoSyncSv2v.step (cRun inp t) (inp t)

theorem primfifo_spec_run_C (inp : Nat → CIn)
    (hvalid : ∀ t : Nat, (inp t).clr_i = 0#1 ∧ (inp t).rst_ni = 1#1) :
    ∀ t : Nat,
      decodeC (cRun inp (t + 1)) =
        d2Run (fun t => mapInputC (inp (t + 1))) t
  | 0 => by
      show decodeC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step
        (RTLLink.Spec.Gen.PrimFifoSyncSv2v.init) (inp 0)) = d2Post
      exact primfifo_spec_init_C (inp 0) (hvalid 0).2
  | t + 1 => by
      have hdec := primfifo_spec_run_C inp hvalid t
      have hstep : decodeC (cRun inp (t + 2)) =
          d2Step (decodeC (cRun inp (t + 1))) true (mapInputC (inp (t + 1))) := by
        have hv := hvalid (t + 1)
        exact primfifo_spec_step_C _ _ hv.1 hv.2 (by
          rw [syncInvC, hdec]
          exact d2Run_inv (fun t => mapInputC (inp (t + 1))) t)
      change decodeC (cRun inp (t + 2)) =
        d2Step (d2Run (fun t => mapInputC (inp (t + 1))) t)
          true (mapInputC (inp (t + 1)))
      rw [hstep, hdec]

theorem primfifo_spec_eval_C (inp : Nat → CIn)
    (hvalid : ∀ t : Nat, (inp t).clr_i = 0#1 ∧ (inp t).rst_ni = 1#1)
    (t : Nat) :
    mapOutputC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.out
        (cRun inp (t + 1)) (inp (t + 1))) =
      rtlFifoOut 1 (toRtl (d2Run (fun t => mapInputC (inp (t + 1))) t))
        (mapInputC (inp (t + 1))) := by
  have hdec := primfifo_spec_run_C inp hvalid t
  have hinv : syncInvC (cRun inp (t + 1)) := by
    rw [syncInvC, hdec]
    exact d2Run_inv (fun t => mapInputC (inp (t + 1))) t
  rw [primfifo_out_transfer_C _ _ hinv, hdec]

/-! ## Generic refinement instances (SpecTransfer applied to the connections) -/

def d2System : RTLLink.Spec.SpecTransfer.System D2State
    (FifoInput (BitVec 8)) (FifoOutput (BitVec 8)) where
  init := d2Post
  step := fun s i => d2Step s true i
  out := fun s _ => d2Out s

abbrev BValidIn := { i : BIn // i.clr_i = 0#1 ∧ i.rst_ni = 1#1 }

def bSystem : RTLLink.Spec.SpecTransfer.System BSt BValidIn (FifoOutput (BitVec 8)) where
  init := RTLLink.Spec.Gen.PrimFifoSync.init
  step := fun s i => RTLLink.Spec.Gen.PrimFifoSync.step s i.val
  out := fun s i => mapOutputB (RTLLink.Spec.Gen.PrimFifoSync.out s i.val)

theorem primfifo_refinement_B :
    RTLLink.Spec.SpecTransfer.Refinement bSystem d2System
      (fun sx sd => decodeB sx = sd ∧ syncInvB sx)
      (fun i => mapInputB i.val) id where
  init := by
    constructor
    · exact primfifo_spec_init_B
    · change primFifoInv (decodeB RTLLink.Spec.Gen.PrimFifoSync.init)
      rw [primfifo_spec_init_B]; exact d2_inv_post
  step := by
    intro a b i h
    obtain ⟨hdec, hinv⟩ := h
    constructor
    · change decodeB (RTLLink.Spec.Gen.PrimFifoSync.step a i.val) =
        d2Step b true (mapInputB i.val)
      rw [primfifo_spec_step_B a i.val i.property.1 i.property.2 hinv, hdec]
    · exact primfifo_spec_inv_step_B a i.val i.property.1 i.property.2 hinv
  out := by
    intro a b i h
    obtain ⟨hdec, hinv⟩ := h
    show mapOutputB (RTLLink.Spec.Gen.PrimFifoSync.out a i.val) = d2Out b
    rw [← hdec]
    exact primfifo_spec_out_B a i.val hinv

abbrev AValidIn := { i : AIn // i.clr_i = 0#1 ∧ i.rst_ni = 1#1 }

def aSystem : RTLLink.Spec.SpecTransfer.System ASt AValidIn (FifoOutput (BitVec 8)) where
  init := RTLLink.Spec.Gen.PrimFifoSyncIndep.init
  step := fun s i => RTLLink.Spec.Gen.PrimFifoSyncIndep.step s i.val
  out := fun s i => mapOutputA (RTLLink.Spec.Gen.PrimFifoSyncIndep.out s i.val)

theorem primfifo_refinement_A :
    RTLLink.Spec.SpecTransfer.Refinement aSystem d2System
      (fun sx sd => decodeA sx = sd ∧ syncInvA sx)
      (fun i => mapInputA i.val) id where
  init := by
    constructor
    · exact primfifo_spec_init_A
    · change primFifoInv (decodeA RTLLink.Spec.Gen.PrimFifoSyncIndep.init)
      rw [primfifo_spec_init_A]; exact d2_inv_post
  step := by
    intro a b i h
    obtain ⟨hdec, hinv⟩ := h
    constructor
    · change decodeA (RTLLink.Spec.Gen.PrimFifoSyncIndep.step a i.val) =
        d2Step b true (mapInputA i.val)
      rw [primfifo_spec_step_A a i.val i.property.1 i.property.2 hinv, hdec]
    · exact primfifo_spec_inv_step_A a i.val i.property.1 i.property.2 hinv
  out := by
    intro a b i h
    obtain ⟨hdec, hinv⟩ := h
    show mapOutputA (RTLLink.Spec.Gen.PrimFifoSyncIndep.out a i.val) = d2Out b
    rw [← hdec]
    exact primfifo_spec_out_A a i.val hinv

abbrev CValidIn := { i : CIn // i.clr_i = 0#1 ∧ i.rst_ni = 1#1 }

def cWarmupInput : CIn :=
  { clk_i := 0#1, clr_i := 0#1, rready_i := 0#1, rst_ni := 1#1,
    wdata_i := 0#8, wvalid_i := 0#1 }

def cSystem : RTLLink.Spec.SpecTransfer.System CSt CValidIn (FifoOutput (BitVec 8)) where
  init := RTLLink.Spec.Gen.PrimFifoSyncSv2v.step
    RTLLink.Spec.Gen.PrimFifoSyncSv2v.init cWarmupInput
  step := fun s i => RTLLink.Spec.Gen.PrimFifoSyncSv2v.step s i.val
  out := fun s i => mapOutputC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.out s i.val)

theorem primfifo_refinement_C :
    RTLLink.Spec.SpecTransfer.Refinement cSystem d2System
      (fun sx sd => decodeC sx = sd ∧ syncInvC sx)
      (fun i => mapInputC i.val) id where
  init := by
    constructor
    · exact primfifo_spec_init_C cWarmupInput rfl
    · change primFifoInv (decodeC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step
        RTLLink.Spec.Gen.PrimFifoSyncSv2v.init cWarmupInput))
      rw [primfifo_spec_init_C cWarmupInput rfl]; exact d2_inv_post
  step := by
    intro a b i h
    obtain ⟨hdec, hinv⟩ := h
    constructor
    · change decodeC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step a i.val) =
        d2Step b true (mapInputC i.val)
      rw [primfifo_spec_step_C a i.val i.property.1 i.property.2 hinv, hdec]
    · exact primfifo_spec_inv_step_C a i.val i.property.1 i.property.2 hinv
  out := by
    intro a b i h
    obtain ⟨hdec, hinv⟩ := h
    show mapOutputC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.out a i.val) = d2Out b
    rw [← hdec]
    exact primfifo_spec_out_C a i.val hinv

/-! ## Measured `#print axioms` (all in [propext, Classical.choice, Quot.sound]) -/

#print axioms RTLLink.Spec.SpecTransfer.Refinement.run
#print axioms RTLLink.Spec.SpecTransfer.Refinement.property_transfer
#print axioms RTLLink.Spec.SpecTransfer.Refinement.invariant_transfer
#print axioms RTLLink.Spec.SpecTransfer.Refinement.eval_transfer
#print axioms d2_inv_post
#print axioms d2_inv_step
#print axioms d2_one_step
#print axioms d2_out
#print axioms d2Run_inv
#print axioms primfifo_spec_step_B
#print axioms primfifo_spec_out_B
#print axioms primfifo_spec_inv_step_B
#print axioms primfifo_one_step_transfer_B
#print axioms primfifo_out_transfer_B
#print axioms primfifo_spec_init_B
#print axioms primfifo_spec_run_B
#print axioms primfifo_spec_eval_B
#print axioms primfifo_spec_step_A
#print axioms primfifo_spec_out_A
#print axioms primfifo_spec_inv_step_A
#print axioms primfifo_one_step_transfer_A
#print axioms primfifo_out_transfer_A
#print axioms primfifo_spec_init_A
#print axioms primfifo_spec_run_A
#print axioms primfifo_spec_eval_A
#print axioms primfifo_spec_step_C
#print axioms primfifo_spec_out_C
#print axioms primfifo_spec_inv_step_C
#print axioms primfifo_one_step_transfer_C
#print axioms primfifo_out_transfer_C
#print axioms primfifo_spec_init_C
#print axioms primfifo_spec_run_C
#print axioms primfifo_spec_eval_C
#print axioms primfifo_refinement_B
#print axioms primfifo_refinement_A
#print axioms primfifo_refinement_C

end RTLLink.Spec.Gen.PrimFifoSyncSpecLink
'''

def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--out", default=None)
    args = parser.parse_args()

    assembled = (
        HEADER
        + GENERIC
        + LEGACY
        + model_block(MODEL_B)
        + "\n"
        + model_block(MODEL_A)
        + "\n"
        + model_block(MODEL_C)
        + "\n"
        + PROOF_PART1
        + PROOF_TAIL
    ).encode("utf-8")
    digest = hashlib.sha256(assembled).hexdigest()
    if args.out:
        out = Path(args.out)
    else:
        out = MODULE_OUT
        copy = COPY_OUT
        if args.check:
            ok = True
            for path in (MODULE_OUT, COPY_OUT):
                if not path.is_file():
                    print(f"missing {path}")
                    ok = False
                else:
                    actual = path.read_bytes()
                    if actual != assembled:
                        print(f"out of date: {path}")
                        ok = False
            if not ok:
                return 1
            print(f"ok sha256={digest}")
            return 0
        out.write_bytes(assembled)
        copy.write_bytes(assembled)
        print(f"wrote {out} and {copy} sha256={digest}")
        return 0
    out.write_bytes(assembled)
    print(f"wrote {out} sha256={digest}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
