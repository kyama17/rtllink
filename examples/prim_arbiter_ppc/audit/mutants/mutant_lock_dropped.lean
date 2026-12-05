import RTLLink.Spec.PrimArbiterPpcLink

/-!
# Mutant `mut_lock_dropped` -- MUST FAIL to compile

Contract mutation: on `valid && !ready`, update the mask with the rotating
`{ppc_out[2:0], 0}` instead of holding the whole `ppc_out`, dropping the
first-come-first-served lock.

Netlist-correct witness (see `notes.md` for the contract-number correction):
`mask=0000`, `req=0011`, cycle t `ready=false` gives `mask'=1111=ppc_out`;
the mutant gives `1110`.  Releasing `ready` at t+1 with the same req keeps
`idx=0` in the netlist but moves it to `1` in the mutant, refuting
`primArbiterPpc_backpressure_lock`.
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

/-- The under-backpressure branch with the lock dropped. -/
def badStep (s : GState) (req : BitVec 4) : GState :=
  let p := ppcOut s req
  { mask := if req != 0 then
      BitVec.ofBoolListLE [false, p.getLsbD 0, p.getLsbD 1, p.getLsbD 2]
    else s.mask }

example : (gStep s0 true reqLow false).mask = 0b1111 := by decide
example : (badStep s0 reqLow).mask = 0b1110 := by decide
example : (gOut (gStep s0 true reqLow false) reqLow false).idx = 0 := by decide

/-- The frozen lock at the mutant's second cycle: FALSE, so `decide` fails. -/
theorem mut_lock_dropped :
    (gOut (badStep s0 reqLow) reqLow false).idx =
      (gOut s0 reqLow false).idx := by
  decide

end PrimArbiterPpcAudit
