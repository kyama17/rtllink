import Std.Tactic.BVDecide

/-!
# 21-bit one-step equivalence template for `prim_fifo_sync` (issue #136)

**This is a strategy template, not a two-image equivalence proof.**

The unmodified `prim_fifo_sync` state is 21 bit wide: 2 x 8-bit storage words,
a 2-bit write pointer, a 2-bit read pointer and the 1-bit `under_rst` flag
(2^21 = 2,097,152 states).  The #101 counter proof used kernel `decide`, which
enumerates the whole state space per input; at 21 bit that is not viable.  The
goal is therefore stated once over symbolic `BitVec` values and closed with
`bv_decide`: reify to fixed width, bit-blast, obtain a CaDiCal LRAT UNSAT
certificate, and let the Lean kernel check it.  No `decide`, no `native_decide`,
no hand-written axiom.

## How to turn this into the real proof

1. Land #135 (4-cell emitter support) and generate the two models from the
   unmodified 53-cell slang image plus the second frontend image (see docs/
   SIGNOFF.md, "prim_fifo_sync の段階 3+4" for the current blockers).
2. Import both generated modules here and replace `stepA` / `stepB` below with
   their real `step` functions (keeping the 21-bit state encoding).  Extend the
   theorem to the observable `init` / `out` boundary as in #101.
3. Keep the proof body `by bv_decide`.  The generated axiom footprint of
   v4.36.0 is `<theorem>._native.bv_decide.ax_1_5` (older toolchains emit an
   unscoped `_native.bv_decide.ax_1_5`); bind it in the #134 evidence JSON,
   never in a new axiom.

Until step 1 is done, the two `step` definitions below are explicit
placeholders: a Shannon-expansion identity over the 21-bit state.  They make
the *shape* of the obligation kernel-checkable, but they say nothing about the
RTL.  Do not attach this module to a signoff gate.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace RTLLink.Spec.Gen.PrimFifoSync21StepTemplate

/-- 2 x 8-bit storage + 2-bit wptr + 2-bit rptr + 1-bit underRst = 21 bit. -/
abbrev State := BitVec 21

/-- Template input word (real proof: `FifoInput (BitVec 8)` from both models). -/
abbrev Input := BitVec 21

/-- Placeholder for `GenA.step`.  Replace once both generated models exist. -/
def stepA (s : State) (i : Input) : State :=
  (s &&& i) ||| (s &&& ~~~i)

/-- Placeholder for `GenB.step`, syntactically different but equivalent. -/
def stepB (s : State) (_i : Input) : State :=
  s

/-- The ∀ state, inp one-step equivalence, closed by SAT+LRAT, not by
    `decide` enumeration.  The placeholders make it a true identity; the real
    models must be substituted before any claim about `prim_fifo_sync`. -/
theorem genA_step_eq_genB_step_21bit (s : State) (i : Input) :
    stepA s i = stepB s i := by
  unfold stepA stepB
  bv_decide

#print axioms genA_step_eq_genB_step_21bit

end RTLLink.Spec.Gen.PrimFifoSync21StepTemplate
