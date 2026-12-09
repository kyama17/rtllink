import RTLLink.Spec.PrimArbiterPpcLarge

/-!
# Reviewer-authored mutant `indep_edp1_backpressure_leak` -- MUST FAIL

Author: independent reviewer (signoff-v1 independent-author evidence for
`prim_arbiter_wide`).  This is a **different** mutation from the three
implementer-authored mutants: it targets the EDP=1 *backpressure* law, not the
data mux, the N=8 mask wrap or the N=8 idx/gnt agreement.

At N=4 / EnDataPort=1 / DW=8 the frozen `maskNext` holds the prefix-OR word
under backpressure (`ready = false`).  The mutant ignores backpressure and
shifts the word as if every cycle were accepted, so the leading-one index
changes on the next cycle.

Refuting state: `mask=0000`, `req=0011`, `ready=false`.  The correct next mask
is `1111` and both indices are `0`; the mutant next mask is `1110` and its
index is `1`.  The frozen `primArbiterPpcBackpressureLockEdp1` law (and the
concrete `decide` below) reject it.  The failure is a counterexample, not a
syntax error.
-/

set_option autoImplicit false

namespace ReviewerMutBackpressure

open RTLLink.Spec
open RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8

local notation "gStep4" => RTLLink.Spec.PrimArbiterPpcLargeLink.gStep4
local notation "gOut4" => RTLLink.Spec.PrimArbiterPpcLargeLink.gOut4

/-- Mutant step: acceptance is leaked through `!ready_i`. -/
def badStep (s : GState) (req : BitVec 4) (_ready : Bool) : GState :=
  let p := ppcOut s req
  { mask := if req != 0 then p <<< 1 else s.mask }

def s : GState := { mask := 0 }
def d : Fin 4 → BitVec 8 := fun i => if i = 0 then 0x01 else 0

example : (gStep4 s true 0b0011 false).mask = 0b1111 := by decide
example : (badStep s 0b0011 false).mask = 0b1110 := by decide
example : (gOut4 (gStep4 s true 0b0011 false) 0b0011 d false).idx = 0 := by decide
example : (gOut4 (badStep s 0b0011 false) 0b0011 d false).idx = 1 := by decide

/-- Frozen backpressure-index lock at the mutant: FALSE, so `decide` fails. -/
theorem indep_edp1_backpressure_leak :
    (gOut4 (badStep s 0b0011 false) 0b0011 d false).idx =
      (gOut4 s 0b0011 d false).idx := by
  decide

end ReviewerMutBackpressure
