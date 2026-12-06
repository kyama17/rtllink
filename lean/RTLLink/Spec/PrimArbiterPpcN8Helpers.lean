import RTLLink.Spec.PrimArbiterPpcN8Base

/-
Small kernel-checked bit-trick helpers for the N=8 link (#52).  Each is
proved by `decide +revert` over ONE 8-bit arbReq word (256 cases) instead of
enumerating the full 256x256x2 state/input space, which would exhaust the
7.6 GiB host.  No axiom and no native computation.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace RTLLink.Spec

/-- The leading-one decoder of the generated `index`, applied to a word. -/
def idxOfW (w : BitVec 8) : BitVec 3 :=
  if w.getLsbD 7 then 7 else if w.getLsbD 6 then 6
  else if w.getLsbD 5 then 5 else if w.getLsbD 4 then 4
  else if w.getLsbD 3 then 3 else if w.getLsbD 2 then 2
  else if w.getLsbD 1 then 1 else 0

theorem n8_arb_winner_onehot0 (a : BitVec 8) :
    ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) ^^^ ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) <<< 1)) &&& (((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) ^^^ ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) <<< 1)) - 1) = 0 := by
  decide +revert

theorem n8_arb_winner_idx_gnt (a : BitVec 8) (ha : a ≠ 0) :
    ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) ^^^ ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) <<< 1)) = (1 : BitVec 8) <<< (idxOfW ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) ^^^ ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) <<< 1))).toNat := by
  decide +revert

end RTLLink.Spec
