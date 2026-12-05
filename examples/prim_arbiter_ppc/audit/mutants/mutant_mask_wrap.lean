import RTLLink.Spec.PrimArbiterPpcLink

/-!
# Mutant `mut_mask_wrap` -- MUST FAIL to compile

Contract mutation: on `valid && ready`, rotate the mask with wraparound,
`mask' = {ppc_out[2:0], ppc_out[3]}`, instead of appending a zero.

Killing witness: `mask=0000`, `req=1000`, `ready=true`.  The netlist gives
`ppc_out=1000`, so the correct `mask'=0000` (top-closed) but the mutant gives
`mask'=0001` (bit 0 asserted, bit 1 clear), which violates `maskTopInv` and
therefore `primArbiterPpc_mask_top_step` / `primArbiterPpc_first`.
-/

set_option autoImplicit false

namespace PrimArbiterPpcAudit

open RTLLink.Spec
open RTLLink.Spec.Gen.PrimArbiterPpcN4

local notation "gStep" => RTLLink.Spec.PrimArbiterPpcLink.gStep
local notation "gOut" => RTLLink.Spec.PrimArbiterPpcLink.gOut
local notation "gInit" => RTLLink.Spec.PrimArbiterPpcLink.gInit

def s0 : GState := { mask := 0 }
def reqHigh : BitVec 4 := 0b1000

/-- The wraparound mutation of the acceptance update. -/
def badStep (s : GState) (req : BitVec 4) : GState :=
  let p := ppcOut s req
  { mask := if req != 0 then
      BitVec.ofBoolListLE [p.getLsbD 3, p.getLsbD 0, p.getLsbD 1, p.getLsbD 2]
    else s.mask }

/-- Correct and mutant values at the witness (documentation checks). -/
example : (gStep s0 true reqHigh true).mask = 0 := by decide
example : (badStep s0 reqHigh).mask = 1 := by decide

/-- The frozen invariant at the mutant's witness: FALSE, so `decide` fails. -/
theorem mut_mask_wrap : maskTopInv (badStep s0 reqHigh).mask := by
  decide

end PrimArbiterPpcAudit
