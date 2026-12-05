import RTLLink.Spec.PrimArbiterPpcLink

/-!
# Independent mutant `indep_reset_ignored` -- MUST FAIL to compile

Reviewer-authored at Stage 4 from `contract.json` alone.  Mutation target:
the generated clock-edge transition ignores the active-low asynchronous
reset `rst_ni`, so the sole `$adff` is never cleared (the frozen
`primArbiterPpc_reset` says `gStep s false req ready = gInit` for every
`s`, `req`, `ready`).  No implementer mutant touches the reset path, so this
is an independent sample.

Refuting state (concrete): `mask = 1000`, `rst_n = false`, `req = 0011`,
`ready = true`.  The netlist clears the register to `0000 = gInit.mask`,
while the mutant keeps `maskNext = 1110`.  Equality with `gInit` is false, so
`primArbiterPpc_reset` kills the mutant.  The `decide` failure must be a real
counterexample, not an unknown identifier or a syntax error.
-/

set_option autoImplicit false

namespace PrimArbiterPpcAuditIndep

open RTLLink.Spec
open RTLLink.Spec.Gen.PrimArbiterPpcN4

local notation "gStep" => RTLLink.Spec.PrimArbiterPpcLink.gStep
local notation "gInit" => RTLLink.Spec.PrimArbiterPpcLink.gInit

def sMasked : GState := { mask := 0b1000 }
def reqLow : BitVec 4 := 0b0011

/-- The sole `$adff` update with the asynchronous reset disconnected. -/
def badStep (s : GState) (req : BitVec 4) (ready : Bool) : GState :=
  { mask := maskNext s req ready }

/-- Documentation: correct reset versus the mutant at the refuting state. -/
example : (gStep sMasked false reqLow true) = gInit := by decide
example : (badStep sMasked reqLow true).mask = 0b1110 := by decide
example : (badStep sMasked reqLow true) ≠ gInit := by decide

/-- The frozen reset law at the mutant: FALSE, so `decide` fails. -/
theorem indep_reset_ignored : badStep sMasked reqLow true = gInit := by
  decide

end PrimArbiterPpcAuditIndep
