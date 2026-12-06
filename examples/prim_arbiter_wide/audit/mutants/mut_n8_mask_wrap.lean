import RTLLink.Spec.PrimArbiterPpcLarge

/-!
# Implementer mutant `mut_n8_mask_wrap` -- MUST FAIL

At N=8 / EnDataPort=0, on acceptance the mask appends a zero
(`mask_next = ppc_out << 1`).  The mutant rotates the top bit into bit 0:
`mask_next = (ppc_out << 1) ||| (ppc_out >>> 7)`.

Refuting state: `mask=00000000`, `req=10000000`, `ready=true`.  The correct
next mask is `00000000` (top-closed); the mutant gives `00000001`, which is
not top-closed.  `primArbiterPpcN8MaskTopStep` (and the concrete `decide`
below) reject it.
-/

set_option autoImplicit false

namespace ModelReduceBenchMutMask

open RTLLink.Spec
open RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0

def badStep (s : GState) (req : BitVec 8) (ready : Bool) : GState :=
  let p := ppcOut s req
  { mask := if req != 0 && ready then (p <<< 1) ||| (p >>> 7)
            else if req != 0 && !ready then p else s.mask }

def s : GState := { mask := 0 }

example : (RTLLink.Spec.PrimArbiterPpcLargeLink.gStep8 s true 0b10000000 true).mask = 0 := by decide
example : (badStep s 0b10000000 true).mask = 0b00000001 := by decide
example : ¬ maskTopInv8 (badStep s 0b10000000 true).mask := by decide

/-- Frozen N=8 top-closed step at the mutant: FALSE, so `decide` fails. -/
theorem mut_n8_mask_wrap :
    maskTopInv8 (badStep s 0b10000000 true).mask := by
  decide

end ModelReduceBenchMutMask
