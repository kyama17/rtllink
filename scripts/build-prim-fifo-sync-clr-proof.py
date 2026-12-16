#!/usr/bin/env python3
"""Assemble the issue #156 Task 3 clr_i=1 kernel proof.

The three emitted generic models are inlined byte-for-byte (minus their
top-level `import Std`, which the assembled file provides once).  Everything
after the models is hand-written proof infrastructure; no model bytes are
edited.  Writes both the library module and its standalone evidence copy.

Usage: python3 scripts/build-prim-fifo-sync-clr-proof.py [--check]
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
MODULE_OUT = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimFifoSyncClr.lean"
COPY_OUT = EX / "evidence" / "lean" / "PrimFifoSyncClr.lean"

HEADER = r'''import Std
/-!
  issue #156 Task 3: explicit `clr_i = 1` one-step theorem for all three
  emitted generic models of the byte-unmodified depth-2 / width-8
  prim_fifo_sync RTL:
    - image A `RTLLink.Spec.Gen.PrimFifoSyncIndep`  (47 cells, slang 0.71 read_slang + rename)
    - image B `RTLLink.Spec.Gen.PrimFifoSync`       (53 cells, slang 0.48 read_slang)
    - image C `RTLLink.Spec.Gen.PrimFifoSyncSv2v`   (49 cells, sv2v v0.0.13 + read_verilog)

  The three models are inlined byte-for-byte (only `import Std` is hoisted).
  No model bytes are edited.  The existing #145 / Task 2 proof modules and
  their SHA pins are untouched; this file is additive.

  Measured semantics (derived from the RTL and the generated model equations):
    * In `prim_fifo_sync_cnt`, the wrap pointers are assigned 0 on `!rst_ni`
      and then on `clr_i` before wrap/increment.  Every model therefore sets
      both next pointers to 0#2 whenever `clr_i = 1#1`, regardless of `rst_ni`.
    * The storage write is `if fifo_incr_wptr` with
      `fifo_incr_wptr = wvalid_i & ~full_o & ~under_rst`; it does not read
      `clr_i`.  Clearing does NOT flush storage: the next storage equals the
      `clr_i := 0#1` next storage (a same-cycle push may still write at the old
      write pointer).
    * `under_rst` is independent of `clr_i`; next `under_rst` is 0#1 when
      `rst_ni = 1#1` and 1#1 when `rst_ni = 0#1`.
    * `out` does not reference `clr_i`, so outputs are unchanged by clearing.

  Quantification is over ALL 21 state bits and ALL inputs; the only hypothesis
  is `i.clr_i = 1#1` (no invariant, no reset-state restriction).  Proofs use
  `simp` and one 1-bit helper lemma only: no `bv_decide`, no `native_decide`,
  no `sorry`, no hand-written axiom.  `#print axioms` is recorded below and in
  `examples/prim_fifo_sync/evidence/lean/clr_condition.json`.

  Non-claim: this characterizes the one-step emitted-model behavior of
  `clr_i = 1`; it does not connect it to an abstract flush specification, does
  not claim storage is cleared, and is not about other parameters, X/Z,
  timing, or the adapted-netlist `primFifo_one_step` model (where `clr_i` is
  tied 0 by emitter law P8).
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

'''

PROOF = r'''namespace RTLLink.Spec.Gen.PrimFifoSyncClr

open RTLLink.Spec.Gen

abbrev BSt := PrimFifoSync.GState
abbrev BIn := PrimFifoSync.Input
abbrev ASt := PrimFifoSyncIndep.GState
abbrev AIn := PrimFifoSyncIndep.Input
abbrev CSt := PrimFifoSyncSv2v.GState
abbrev CIn := PrimFifoSyncSv2v.Input

def bZero (i : BIn) : BIn := { i with clr_i := 0#1 }
def aZero (i : AIn) : AIn := { i with clr_i := 0#1 }
def cZero (i : CIn) : CIn := { i with clr_i := 0#1 }

theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have hlt := BitVec.isLt b
  have h : b.toNat = 0 ∨ b.toNat = 1 := by simp at hlt; omega
  rcases h with h | h
  · left; apply BitVec.eq_of_toNat_eq; simpa using h
  · right; apply BitVec.eq_of_toNat_eq; simpa using h

theorem bit1_under_rst_zero (u : BitVec 1) :
    (if u = 1#1 then ~~~u else u) = 0#1 := by
  rcases bit1_cases u with h | h <;> subst h <;> decide

/-! 53-cell slang image B (`PrimFifoSync`). -/

theorem primfifo_clr_pointers (s : BSt) (i : BIn) (h : i.clr_i = 1#1) :
    (PrimFifoSync.step s i).r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 0#2 ∧
    (PrimFifoSync.step s i).r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 0#2 := by
  simp [PrimFifoSync.step, h]

theorem primfifo_clr_under_rst (s : BSt) (i : BIn) (h : i.clr_i = 1#1) :
    (PrimFifoSync.step s i).r_gen_normal_fifo_under_rst =
      (if i.rst_ni = 1#1 then 0#1 else 1#1) := by
  simp [PrimFifoSync.step, h, bit1_under_rst_zero]

theorem primfifo_clr_storage_eq (s : BSt) (i : BIn) (h : i.clr_i = 1#1) :
    (PrimFifoSync.step s i).r__driver_gen_normal_fifo_storage_0 =
      (PrimFifoSync.step s (bZero i)).r__driver_gen_normal_fifo_storage_0 ∧
    (PrimFifoSync.step s i).r__driver_gen_normal_fifo_storage_1 =
      (PrimFifoSync.step s (bZero i)).r__driver_gen_normal_fifo_storage_1 := by
  simp [PrimFifoSync.step, bZero, h]

theorem primfifo_clr_out_eq (s : BSt) (i : BIn) :
    PrimFifoSync.out s i = PrimFifoSync.out s (bZero i) := by
  simp [PrimFifoSync.out, bZero]

theorem primfifo_clr_step (s : BSt) (i : BIn) (h : i.clr_i = 1#1) :
    PrimFifoSync.step s i =
      { r__driver_gen_normal_fifo_storage_0 := (PrimFifoSync.step s (bZero i)).r__driver_gen_normal_fifo_storage_0
        r__driver_gen_normal_fifo_storage_1 := (PrimFifoSync.step s (bZero i)).r__driver_gen_normal_fifo_storage_1
        r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := 0#2
        r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := 0#2
        r_gen_normal_fifo_under_rst := if i.rst_ni = 1#1 then 0#1 else 1#1 } := by
  simp [PrimFifoSync.step, bZero, h, bit1_under_rst_zero]

/-! 47-cell slang image A (`PrimFifoSyncIndep`). -/

theorem primfifo_indep_clr_pointers (s : ASt) (i : AIn) (h : i.clr_i = 1#1) :
    (PrimFifoSyncIndep.step s i).r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 0#2 ∧
    (PrimFifoSyncIndep.step s i).r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 0#2 := by
  simp [PrimFifoSyncIndep.step, h]

theorem primfifo_indep_clr_under_rst (s : ASt) (i : AIn) (h : i.clr_i = 1#1) :
    (PrimFifoSyncIndep.step s i).r_gen_normal_fifo_under_rst =
      (if i.rst_ni = 1#1 then 0#1 else 1#1) := by
  simp [PrimFifoSyncIndep.step, h, bit1_under_rst_zero]

theorem primfifo_indep_clr_storage_eq (s : ASt) (i : AIn) (h : i.clr_i = 1#1) :
    (PrimFifoSyncIndep.step s i).r__driver_gen_normal_fifo_storage_0 =
      (PrimFifoSyncIndep.step s (aZero i)).r__driver_gen_normal_fifo_storage_0 ∧
    (PrimFifoSyncIndep.step s i).r__driver_gen_normal_fifo_storage_1 =
      (PrimFifoSyncIndep.step s (aZero i)).r__driver_gen_normal_fifo_storage_1 := by
  simp [PrimFifoSyncIndep.step, aZero, h]

theorem primfifo_indep_clr_out_eq (s : ASt) (i : AIn) :
    PrimFifoSyncIndep.out s i = PrimFifoSyncIndep.out s (aZero i) := by
  simp [PrimFifoSyncIndep.out, aZero]

theorem primfifo_indep_clr_step (s : ASt) (i : AIn) (h : i.clr_i = 1#1) :
    PrimFifoSyncIndep.step s i =
      { r__driver_gen_normal_fifo_storage_0 := (PrimFifoSyncIndep.step s (aZero i)).r__driver_gen_normal_fifo_storage_0
        r__driver_gen_normal_fifo_storage_1 := (PrimFifoSyncIndep.step s (aZero i)).r__driver_gen_normal_fifo_storage_1
        r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := 0#2
        r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := 0#2
        r_gen_normal_fifo_under_rst := if i.rst_ni = 1#1 then 0#1 else 1#1 } := by
  simp [PrimFifoSyncIndep.step, aZero, h, bit1_under_rst_zero]

/-! 49-cell sv2v image C (`PrimFifoSyncSv2v`). -/

theorem primfifo_sv2v_clr_pointers (s : CSt) (i : CIn) (h : i.clr_i = 1#1) :
    (PrimFifoSyncSv2v.step s i).r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 0#2 ∧
    (PrimFifoSyncSv2v.step s i).r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 0#2 := by
  simp [PrimFifoSyncSv2v.step, h]

theorem primfifo_sv2v_clr_under_rst (s : CSt) (i : CIn) (h : i.clr_i = 1#1) :
    (PrimFifoSyncSv2v.step s i).r_genblk1_gen_normal_fifo_under_rst =
      (if i.rst_ni = 1#1 then 0#1 else 1#1) := by
  simp [PrimFifoSyncSv2v.step, h, bit1_under_rst_zero]

theorem primfifo_sv2v_clr_storage_eq (s : CSt) (i : CIn) (h : i.clr_i = 1#1) :
    (PrimFifoSyncSv2v.step s i).r_genblk1_gen_normal_fifo_storage =
      (PrimFifoSyncSv2v.step s (cZero i)).r_genblk1_gen_normal_fifo_storage := by
  simp [PrimFifoSyncSv2v.step, cZero, h]

theorem primfifo_sv2v_clr_out_eq (s : CSt) (i : CIn) :
    PrimFifoSyncSv2v.out s i = PrimFifoSyncSv2v.out s (cZero i) := by
  simp [PrimFifoSyncSv2v.out, cZero]

theorem primfifo_sv2v_clr_step (s : CSt) (i : CIn) (h : i.clr_i = 1#1) :
    PrimFifoSyncSv2v.step s i =
      { r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := 0#2
        r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := 0#2
        r_genblk1_gen_normal_fifo_storage := (PrimFifoSyncSv2v.step s (cZero i)).r_genblk1_gen_normal_fifo_storage
        r_genblk1_gen_normal_fifo_under_rst := if i.rst_ni = 1#1 then 0#1 else 1#1 } := by
  simp [PrimFifoSyncSv2v.step, cZero, h, bit1_under_rst_zero]

#print axioms primfifo_clr_step
#print axioms primfifo_clr_pointers
#print axioms primfifo_clr_under_rst
#print axioms primfifo_clr_storage_eq
#print axioms primfifo_clr_out_eq
#print axioms primfifo_indep_clr_step
#print axioms primfifo_indep_clr_pointers
#print axioms primfifo_indep_clr_under_rst
#print axioms primfifo_indep_clr_storage_eq
#print axioms primfifo_indep_clr_out_eq
#print axioms primfifo_sv2v_clr_step
#print axioms primfifo_sv2v_clr_pointers
#print axioms primfifo_sv2v_clr_under_rst
#print axioms primfifo_sv2v_clr_storage_eq
#print axioms primfifo_sv2v_clr_out_eq

end RTLLink.Spec.Gen.PrimFifoSyncClr
'''


def strip_imports(text: str) -> str:
    return "".join(line for line in text.splitlines(keepends=True)
                   if not line.startswith("import "))


def assembled() -> str:
    return (HEADER + strip_imports(MODEL_A.read_text(encoding="utf-8"))
            + strip_imports(MODEL_B.read_text(encoding="utf-8"))
            + strip_imports(MODEL_C.read_text(encoding="utf-8")) + PROOF)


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
