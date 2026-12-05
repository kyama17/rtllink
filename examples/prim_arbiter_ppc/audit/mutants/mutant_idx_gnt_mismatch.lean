import RTLLink.Spec.PrimArbiterPpcLink

/-!
# Mutant `mut_idx_gnt_mismatch` -- MUST FAIL to compile

Contract mutation: decode `idx_o` from the highest asserted request (MSB of
`ppc_out`) rather than the leading-one (lowest asserted request), so `idx_o`
no longer names the granted requester.

Witness: `mask=0000`, `req=0011`, `ready=true`: the netlist gives
`ppc_out=1111`, `gnt=0001`, `idx=0`; the mutant gives `idx=3` (the frozen
contract prose said 1, which is another netlist-number correction in
`notes.md`).  Then `gnt.getLsbD idx = false`, refuting
`primArbiterPpc_idx_gnt_agree`.
-/

set_option autoImplicit false

namespace PrimArbiterPpcAudit

open RTLLink.Spec
open RTLLink.Spec.Gen.PrimArbiterPpcN4

local notation "gStep" => RTLLink.Spec.PrimArbiterPpcLink.gStep
local notation "gOut" => RTLLink.Spec.PrimArbiterPpcLink.gOut
local notation "gInit" => RTLLink.Spec.PrimArbiterPpcLink.gInit

def s0 : GState := { mask := 0 }
def reqLow : BitVec 4 := 0b0011

/-- The highest-asserted-request index instead of the leading one. -/
def badIdx (s : GState) (req : BitVec 4) : BitVec 2 :=
  let p := ppcOut s req
  if p.getLsbD 3 then 3 else if p.getLsbD 2 then 2
  else if p.getLsbD 1 then 1 else 0

example : (gOut s0 reqLow true).gnt = 0b0001 := by decide
example : (gOut s0 reqLow true).idx = 0 := by decide
example : badIdx s0 reqLow = 3 := by decide

/-- The frozen agreement at the mutant's witness: FALSE, so `decide` fails. -/
theorem mut_idx_gnt_mismatch :
    (gOut s0 reqLow true).gnt = (1 : BitVec 4) <<< (badIdx s0 reqLow).toNat := by
  decide

end PrimArbiterPpcAudit
