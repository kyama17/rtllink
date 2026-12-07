import RTLLink.Reduce
import RTLLink.Spec.PrimArbiterPpcN8Helpers

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace RTLLink.Spec

local notation "gStep8" => RTLLink.Spec.PrimArbiterPpcLargeLink.gStep8
local notation "gOut8" => RTLLink.Spec.PrimArbiterPpcLargeLink.gOut8

/-- Index lock under backpressure at N=8. -/
theorem primArbiterPpcN8BackpressureLock (s : RTLLink.Spec.PrimArbiterPpcLargeLink.GState8) (req : BitVec 8)
    (hM : maskTopInv8 s.mask) (hreq : req ≠ 0) :
    (gOut8 (gStep8 s true req false) req false).idx = (gOut8 s req false).idx := by
  rcases s with ⟨mask⟩
  rw [maskTopInv8_iff_bv] at hM
  simp at hM
  model_reduce
  -- Keep `index` folded: only step/maskNext are reduced, so the two sides
  -- are generated `index` applications on the held and updated masks.
  have hv : (req != (0#8)) = true := by
    simp
    exact hreq
  simp [RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.step,
        RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.maskNext, hv]
  rw [n8_gen_index_eq_helper, n8_gen_index_eq_helper]
  simp [RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.arbReq,
        RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.ppcOut, ppc8]
  exact n8_arb_req_idx_lock_full mask req hM hreq

end RTLLink.Spec
