import RTLLink.Reduce
import RTLLink.Spec.PrimArbiterPpcN8Helpers

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

namespace RTLLink.Spec

local notation "gStep8" => RTLLink.Spec.PrimArbiterPpcLargeLink.gStep8
local notation "gOut8" => RTLLink.Spec.PrimArbiterPpcLargeLink.gOut8

/-- Top-closed mask is preserved at N=8; kills the mask-wrap mutant. -/
theorem primArbiterPpcN8MaskTopStep (s : RTLLink.Spec.PrimArbiterPpcLargeLink.GState8) (req : BitVec 8)
    (ready : Bool) (hM : maskTopInv8 s.mask) :
    maskTopInv8 (gStep8 s true req ready).mask := by
  rcases s with ⟨mask⟩
  rw [maskTopInv8_iff_bv] at hM ⊢
  model_reduce
  simp [hw_simp]
  by_cases hr : ready
  · simp [hr]
    by_cases hreq0 : req = (0#8)
    · subst req
      simp
      exact hM
    · rw [ite_eq_right hreq0]
      let a : BitVec 8 := if mask &&& req = (0#8) then req else mask &&& req
      change topClosed8 (ppc8 a <<< 1)
      exact (n8_arb_req_mask_top a).2
  · simp [hr]
    by_cases hreq0 : req = (0#8)
    · subst req
      simp
      exact hM
    · rw [ite_eq_right hreq0]
      let a : BitVec 8 := if mask &&& req = (0#8) then req else mask &&& req
      change topClosed8 (ppc8 a)
      exact (n8_arb_req_mask_top a).1

end RTLLink.Spec
