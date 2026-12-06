import RTLLink.Reduce
import RTLLink.Spec.PrimArbiterPpcN8Base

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
  cone_eq

end RTLLink.Spec
