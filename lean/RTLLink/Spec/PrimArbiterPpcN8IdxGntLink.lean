import RTLLink.Reduce
import RTLLink.Spec.PrimArbiterPpcN8Helpers

/-
N=8 index/grant agreement link (issue #52).  Uses the 256-case kernel fact
`n8_arb_winner_idx_gnt` over the arbReq word instead of enumerating the full
256x256x2 state/input space.  Together with the mask link this kills the
idx/gnt-mismatch and mask-wrap mutants.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace RTLLink.Spec

local notation "gOut8" => RTLLink.Spec.PrimArbiterPpcLargeLink.gOut8

theorem primArbiterPpcN8IdxGntAgree (s : RTLLink.Spec.PrimArbiterPpcLargeLink.GState8) (req : BitVec 8) (hreq : req ≠ 0) :
    (gOut8 s req true).gnt = (1 : BitVec 8) <<< (gOut8 s req true).idx.toNat := by
  rcases s with ⟨mask⟩
  model_reduce
  simp [hw_simp]
  let a : BitVec 8 := if mask &&& req = 0 then req else mask &&& req
  have ha : a ≠ 0 := by
    intro hzero
    change (if mask &&& req = 0 then req else mask &&& req) = 0 at hzero
    split at hzero
    · exact hreq hzero
    · rename_i hcond
      exact (hcond hzero).elim
  simpa [a, idxOfW] using n8_arb_winner_idx_gnt a ha

end RTLLink.Spec
