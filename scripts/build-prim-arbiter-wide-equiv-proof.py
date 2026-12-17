#!/usr/bin/env python3
"""Assemble the full kernel-equivalence proof for prim_arbiter_wide two images.

The two emitted generic models are inlined byte-for-byte (minus their top-level
`import Std`, which the assembled file provides once).  Everything after the
models is hand-written proof infrastructure; no model bytes are edited.

Usage: python3 scripts/build-prim-arbiter-wide-equiv-proof.py [--check]
"""
from __future__ import annotations

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples" / "prim_arbiter_wide"
MODEL_B = EX / "gen" / "PrimArbiterWideSlang.lean"
MODEL_A = EX / "gen" / "PrimArbiterWideIndep.lean"
OUT = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimArbiterWideEquiv.lean"
STANDALONE = EX / "evidence" / "lean" / "PrimArbiterWideEquiv.lean"

HEADER = r'''import Std

/-!
  issue #156 Task 4: kernel equivalence proof for the two emitted
  `prim_arbiter_wide` generic models (OpenTitan prim_arbiter_ppc,
  N=4, EnDataPort=1, DW=8).

  Image B (module `prim_arbiter_wide_slang`) is the 23-cell byte-unmodified
  OpenTitan RTL image from Yosys 0.48+80 + slang.so; image A (module
  `prim_arbiter_wide_indep`) is the same RTL from Yosys 0.71+164 + slang.so
  with `rename prim_arbiter_ppc prim_arbiter_wide_indep` and `setundef -zero`.
  The two generated generic models are inlined below byte-for-byte (minus
  their top-level `import Std`, which this file provides once).

  The proof quantifies over ALL state bits (the single 4-bit mask register)
  and ALL inputs (including data_i[31:0], req_i, rst_ni, ready_i, req_chk_i
  and clk_i).  No control-fixed case split is used.  No bv_decide,
  native_decide, sorry or hand-written axiom is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

'''

EQUIV = r'''
namespace RTLLink.Spec.Gen.PrimArbiterWideEquiv

abbrev ASt := RTLLink.Spec.Gen.PrimArbiterWideIndep.GState
abbrev BSt := RTLLink.Spec.Gen.PrimArbiterWideSlang.GState
abbrev AIn := RTLLink.Spec.Gen.PrimArbiterWideIndep.Input
abbrev BIn := RTLLink.Spec.Gen.PrimArbiterWideSlang.Input
abbrev AOut := RTLLink.Spec.Gen.PrimArbiterWideIndep.Output
abbrev BOut := RTLLink.Spec.Gen.PrimArbiterWideSlang.Output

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

theorem pad_cond_bit1 (p : Prop) [Decidable p] :
    (0#1 ++ (if p then (1#1 : BitVec 1) else 0#1)) =
      (if p then (1#2 : BitVec 2) else 0#2) := by
  by_cases h : p <;> simp [h]

/-- init: both images reset the mask register to zero. -/
theorem primarbiterwide_init_eq :
    same RTLLink.Spec.Gen.PrimArbiterWideIndep.init
         RTLLink.Spec.Gen.PrimArbiterWideSlang.init := by
  simp [same, RTLLink.Spec.Gen.PrimArbiterWideIndep.init,
        RTLLink.Spec.Gen.PrimArbiterWideSlang.init]

/-- step: full one-step equivalence over all state bits (4-bit mask) and all
    inputs (including the 32-bit data_i bus and req_chk_i). -/
theorem primarbiterwide_step_eq (s : ASt) (i : AIn) :
    same (RTLLink.Spec.Gen.PrimArbiterWideIndep.step s i)
         (RTLLink.Spec.Gen.PrimArbiterWideSlang.step (toB s) (toIn i)) := by
  cases s
  cases i
  simp [same, toB, toIn, RTLLink.Spec.Gen.PrimArbiterWideIndep.step,
        RTLLink.Spec.Gen.PrimArbiterWideSlang.step]

/-- out: all four primary outputs agree for every state and input. -/
theorem primarbiterwide_out_eq (s : ASt) (i : AIn) :
    sameOut (RTLLink.Spec.Gen.PrimArbiterWideIndep.out s i)
            (RTLLink.Spec.Gen.PrimArbiterWideSlang.out (toB s) (toIn i)) := by
  cases s
  cases i
  simp [sameOut, toB, toIn, RTLLink.Spec.Gen.PrimArbiterWideIndep.out,
        RTLLink.Spec.Gen.PrimArbiterWideSlang.out, pad_cond_bit1]

#print axioms primarbiterwide_init_eq
#print axioms primarbiterwide_step_eq
#print axioms primarbiterwide_out_eq

end RTLLink.Spec.Gen.PrimArbiterWideEquiv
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
        print("prim_arbiter_wide equivalence proof is up to date")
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
