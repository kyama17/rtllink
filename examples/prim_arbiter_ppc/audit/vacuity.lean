import RTLLink.Spec.PrimArbiterPpcLink

/-!
# Vacuity witness for `prim-arbiter-curiosity`

Concrete instantiations of the **generated** adapted OpenTitan
`prim_arbiter_ppc` model and of the frozen headline.  The five states are the
contract's `acceptance.vacuity_content` items; items (2)/(3) use the
netlist-correct numbers (contract clarification in `notes.md`): `ppc_out` is
the *inclusive* prefix OR, so `req=0011` yields `ppc_out=1111` and
`mask'=1110`, not `0110`/`0011`.

1. post-reset: `mask=0000`, `req=0000`, `ready=true`; `valid=false`,
   `gnt=0000`, mask stays `0000`, `maskTopInv` holds.
2. normal grant: `mask=1000`, `req=0011`, `ready=true` -> `arb_req=0011`,
   `ppc_out=1111`, `winner=0001`, `gnt=0001`, `idx=0`, `mask'=1110`
   (top-closed; also the witness that kills "mask onehot0" at req=1111).
3. backpressure: `mask=1000`, `req=0011`, `ready=false` -> `gnt=0000`,
   `mask'=1111=ppc_out`; at the next cycle with the same req `idx=0` is kept.
4. onehot0 kill: `mask=0000`, `req=1111`, `ready=true` -> `mask'=1110`
   (popcount 3), so `mask onehot0` is false and must not reappear.
5. non-invariant state: `mask=0001` is not top-closed and is unreachable
   from reset; `maskTopInv` is not the whole 16-state space.
-/

set_option autoImplicit false

namespace PrimArbiterPpcAudit

open RTLLink.Spec
open RTLLink.Spec.Gen.PrimArbiterPpcN4

local notation "gStep" => RTLLink.Spec.PrimArbiterPpcLink.gStep
local notation "gOut" => RTLLink.Spec.PrimArbiterPpcLink.gOut
local notation "gInit" => RTLLink.Spec.PrimArbiterPpcLink.gInit

/-- (1) The post-reset state. -/
def sPost : GState := { mask := 0 }

/-- (2)/(3) A top-closed mask with bit 3 asserted. -/
def sGrant : GState := { mask := 0b1000 }

/-- (4) The empty mask. -/
def sEmpty : GState := { mask := 0 }

/-- (5) A non-top-closed, unreachable mask. -/
def sBad : GState := { mask := 0b0001 }

def reqNone : BitVec 4 := 0
def reqLow : BitVec 4 := 0b0011
def reqAll : BitVec 4 := 0b1111
def reqHigh : BitVec 4 := 0b1000

/-! ## (1) post-reset -/

example : maskTopInv sPost.mask := by decide
example : (gOut sPost reqNone true).valid = false := by decide
example : (gOut sPost reqNone true).gnt = 0 := by decide
example : (gStep sPost true reqNone true).mask = 0 := by decide
example : maskTopInv (gStep sPost true reqNone true).mask := by decide

/-- The headline instantiates at the post-reset state. -/
example :
    maskTopInv (gStep sPost true reqNone true).mask ∧
      onehot0 (gOut sPost reqNone true).gnt ∧
      (reqNone ≠ 0 → true = false →
        (gOut (gStep sPost true reqNone false) reqNone false).idx =
          (gOut sPost reqNone false).idx) :=
  primArbiterPpc_first sPost reqNone true (by decide)

/-! ## (2) normal grant -/

example : arbReq sGrant reqLow = 0b0011 := by decide
example : ppcOut sGrant reqLow = 0b1111 := by decide
example : winner sGrant reqLow = 0b0001 := by decide
example : (gOut sGrant reqLow true).gnt = 0b0001 := by decide
example : (gOut sGrant reqLow true).idx = 0 := by decide
example : (gStep sGrant true reqLow true).mask = 0b1110 := by decide
example : maskTopInv (gStep sGrant true reqLow true).mask := by decide

/-- The headline instantiates at the normal-grant state. -/
example :
    maskTopInv (gStep sGrant true reqLow true).mask ∧
      onehot0 (gOut sGrant reqLow true).gnt := by
  have h := primArbiterPpc_first sGrant reqLow true (by decide)
  exact ⟨h.1, h.2.1⟩

/-! ## (3) backpressure -/

example : (gOut sGrant reqLow false).gnt = 0 := by decide
example : (gStep sGrant true reqLow false).mask = 0b1111 := by decide
example : (gOut (gStep sGrant true reqLow false) reqLow false).idx = 0 := by decide
example :
    (gOut (gStep sGrant true reqLow false) reqLow false).idx =
      (gOut sGrant reqLow false).idx :=
  primArbiterPpc_backpressure_lock sGrant reqLow (by decide) (by decide)

/-! ## (4) the onehot0 kill -/

example : (gStep sEmpty true reqAll true).mask = 0b1110 := by decide
example : ¬ onehot0 (gStep sEmpty true reqAll true).mask := by decide
example : onehot0 (gOut sEmpty reqAll true).gnt := by decide

/-! ## (5) the invariant is not the whole state space -/

example : ¬ maskTopInv sBad.mask := by decide
example : sBad.mask ≠ 0 ∧ sBad.mask ≠ 0b1000 ∧ sBad.mask ≠ 0b1100 ∧
    sBad.mask ≠ 0b1110 ∧ sBad.mask ≠ 0b1111 := by decide

/-- The five reachable masks are exactly the top-closed ones. -/
example (m : BitVec 4) :
    maskTopInv m ↔ m = 0 ∨ m = 0b1000 ∨ m = 0b1100 ∨ m = 0b1110 ∨ m = 0b1111 := by
  decide +revert

end PrimArbiterPpcAudit
