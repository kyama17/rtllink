import RTLLink.Spec.PrimArbiterPpcLarge

/-!
# Reviewer-authored mutant `indep_n8_gnt_prefix_or` -- MUST FAIL

Author: independent reviewer (signoff-v1 independent-author evidence for
`prim_arbiter_wide`).  This is a **different** mutation from the three
implementer-authored mutants and from `indep_edp1_backpressure_leak`: it
targets the N=8 grant one-hot-or-zero law, not the data mux, mask wrap,
idx/gnt agreement or backpressure lock.

At N=8 / EnDataPort=0 the frozen `gnt_o` is `winner = ppc ^ (ppc << 1)`, which
is one-hot-or-zero.  The mutant emits the prefix-OR word `ppc` itself, so two
or more low requests grant several agents at once.

Refuting state: `mask=00000000`, `req=00000011`, `ready=true`.  The correct
`gnt=00000001` is one-hot; the mutant gives `gnt=11111111`, which violates
`onehot0_8` and `primArbiterPpcN8GntOnehot0`.  The failure is a concrete
`decide` counterexample, not a syntax error.
-/

set_option autoImplicit false

namespace ReviewerMutGnt

open RTLLink.Spec
open RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0

local notation "gOut8" => RTLLink.Spec.PrimArbiterPpcLargeLink.gOut8

/-- Mutant output: `gnt_o` becomes the multi-bit prefix-OR word. -/
def badOut (s : GState) (req : BitVec 8) : PpcOut :=
  { gnt := if req = 0 then 0 else ppcOut s req
    idx := index s req
    valid := req != 0
    data := 0 }

def s : GState := { mask := 0 }

example : (gOut8 s 0b00000011 true).gnt = 0b00000001 := by decide
example : (badOut s 0b00000011).gnt = 0b11111111 := by decide
example : ¬ onehot0_8 (badOut s 0b00000011).gnt := by decide

/-- Frozen one-hot-or-zero grant law at the mutant: FALSE, so `decide` fails. -/
theorem indep_n8_gnt_prefix_or :
    onehot0_8 (badOut s 0b00000011).gnt := by
  decide

end ReviewerMutGnt
