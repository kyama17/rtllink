import RTLLink.Spec.PrimArbiterPpcLarge

/-!
# Implementer mutant `mut_n8_idx_gnt_mismatch` -- MUST FAIL

At N=8 the frozen `idx_o` is the leading one (the LSB of `winner`).  The
mutant decodes the index from the *highest asserted request bit* for a zero
mask, which disagrees with `gnt_o` when several low requests are present.

Refuting state: `mask=00000000`, `req=00000011`, `ready=true`.  Correct
`gnt=00000001` and `idx=0`; the mutant decodes `idx=1`, so
`gnt.getLsbD idx = false`.  `primArbiterPpcN8IdxGntAgree` (and the concrete
`decide` below) reject it.
-/

set_option autoImplicit false

namespace ModelReduceBenchMutIdx

open RTLLink.Spec
open RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0

local notation "gOut8" => RTLLink.Spec.PrimArbiterPpcLargeLink.gOut8

def badIdx (req : BitVec 8) : BitVec 3 :=
  if req.getLsbD 7 then 7 else if req.getLsbD 6 then 6
  else if req.getLsbD 5 then 5 else if req.getLsbD 4 then 4
  else if req.getLsbD 3 then 3 else if req.getLsbD 2 then 2
  else if req.getLsbD 1 then 1 else 0

def s : GState := { mask := 0 }

example : (gOut8 s 0b00000011 true).gnt = 0b00000001 := by decide
example : (gOut8 s 0b00000011 true).idx = 0 := by decide
example : badIdx 0b00000011 = 1 := by decide

/-- Frozen `gnt = 1 << idx` law at the mutant: FALSE, so `decide` fails. -/
theorem mut_n8_idx_gnt_mismatch :
    (gOut8 s 0b00000011 true).gnt = (1 : BitVec 8) <<< (badIdx 0b00000011).toNat := by
  decide

end ModelReduceBenchMutIdx
