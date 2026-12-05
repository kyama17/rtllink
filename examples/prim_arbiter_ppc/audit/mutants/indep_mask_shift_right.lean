import RTLLink.Spec.PrimArbiterPpcLink

/-!
# Independent mutant `indep_mask_shift_right` -- MUST FAIL to compile

Reviewer-authored at Stage 4 from `contract.json` alone.  Mutation target:
on acceptance (`valid && ready`) the mask register is updated with
`ppc_out >> 1` instead of the netlist's `ppc_out << 1` (the contract's
suggested independent target (a)).  This is distinct from the implementer's
wraparound mutant: no bit is rotated back into bit 0; the prefix-OR word is
simply shifted the wrong way.

Refuting state (concrete, netlist-derived): `mask = 0000`, `req = 1000`,
`ready = true`.  The inclusive prefix OR gives `ppc_out = 1000`; the correct
next mask is `0000` (top-closed), while the mutant gives `0100` (bit 2 set,
bit 3 clear).  `maskTopInv 0100` is false, so
`primArbiterPpc_mask_top_step` (and hence `primArbiterPpc_first`) rejects the
mutant.  The `decide` failure below must be a real counterexample, not an
unknown identifier or a syntax error.
-/

set_option autoImplicit false

namespace PrimArbiterPpcAuditIndep

open RTLLink.Spec
open RTLLink.Spec.Gen.PrimArbiterPpcN4

local notation "gStep" => RTLLink.Spec.PrimArbiterPpcLink.gStep

def sEmpty : GState := { mask := 0 }
def reqHigh : BitVec 4 := 0b1000

/-- Acceptance shifts the prefix-OR word right instead of left. -/
def badStep (s : GState) (req : BitVec 4) (ready : Bool) : GState :=
  let p := ppcOut s req
  { mask := if req != 0 && ready then
      BitVec.ofBoolListLE [p.getLsbD 1, p.getLsbD 2, p.getLsbD 3, false]
    else if req != 0 && !ready then p else s.mask }

/-- Documentation: the two values at the refuting state. -/
example : (gStep sEmpty true reqHigh true).mask = 0 := by decide
example : (badStep sEmpty reqHigh true).mask = 0b0100 := by decide
example : ¬ maskTopInv (badStep sEmpty reqHigh true).mask := by decide

/-- The frozen invariant at the mutant: FALSE, so `decide` fails. -/
theorem indep_mask_shift_right :
    maskTopInv (badStep sEmpty reqHigh true).mask := by
  decide

end PrimArbiterPpcAuditIndep
