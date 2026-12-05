import RTLLink.Spec.PrimArbiterPpcLink
import Mathlib

/-
Kernel-checked liveness at N=4 for the pinned OpenTitan `prim_arbiter_ppc`
(issue #56).  Additive to the frozen #50 safety link; no frozen hash changes.

F1 fired: `decide` closes the constant-input bounded-response and the rank
step over the finite BitVec state space.  The rank is an explanatory
certificate only -- no well-founded induction principle is added to the
kernel and `native_decide` is not used.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Expose finite-quantifier decision procedures for the reverted goals,
-- exactly as the frozen link module does.  Constructive, no new axiom.
attribute [instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

namespace RTLLink.Spec

open RTLLink.Spec.Gen.PrimArbiterPpcN4
open RTLLink.Spec.PrimArbiterPpcLink

/-- Constant-request, ready-asserted run of the generated N=4 model. -/
def ppcRun4 (s : GState) (req : BitVec 4) : Nat → GState
  | 0 => s
  | k + 1 => gStep (ppcRun4 s req k) true req true

/-- Explanatory rank: cyclic distance from the priority cut `4 - popcount(m)`. -/
def ppcRank4 (m : BitVec 4) (i : Fin 4) : Nat :=
  (i.val + (BitVec.cpop m).toNat) % 4

/-- One-step rank certificate.  The disjunction is necessary: at the
granting cycle the rank may increase, so the bare strict inequality is
false.  Backpressure is handled by the frozen idx-lock theorem. -/
theorem ppc_rank_step4 (s : GState) (req : BitVec 4) (i : Fin 4)
    (hM : maskTopInv s.mask) (hi : req.getLsbD i.val = true) :
    (gOut s req true).gnt.getLsbD i.val = true ∨
      ppcRank4 (gStep s true req true).mask i < ppcRank4 s.mask i := by
  decide +revert

/-- **Headline (first lemma).**  A continuously asserted requester under
`rst_n=true, ready=true` is granted within `k <= 4` edges.  Plain `decide`
over 16 masks x 16 requests x 4 indices x 5 k; the bound is deliberately
not sharpened (exploratory worst case k=3). -/
theorem ppc_bounded_response4 (s : GState) (req : BitVec 4) (i : Fin 4)
    (hM : maskTopInv s.mask) (hi : req.getLsbD i.val = true) :
    ∃ k : Fin 5, (gOut (ppcRun4 s req k.val) req true).gnt.getLsbD i.val = true := by
  decide +revert

/-! ### RTL -> abstract one-step transfer data (N=4)

The frozen abstract arbiter has `N+1 = 5` clients while the RTL has 4.
Client 4 is held idle.  `alpha4(mask) = if m = 0 then 0 else 4 - popcount(m)`
is the priority cut; after granting requester 3 the abstract pointer moves
to the idle client 4, which `beta4` projects back to 0. -/

def alpha4 (m : BitVec 4) : Nat := if m = 0 then 0 else 4 - (BitVec.cpop m).toNat

def beta4 (p : Nat) : Nat := if p = 4 then 0 else p

def absReq4 (req : BitVec 4) : Nat → Bool :=
  fun j => if j < 4 then req.getLsbD j else false

def absInp4 (req : BitVec 4) : Nat → RTLLink.Protocol.ArbInput :=
  fun _ => ⟨absReq4 req⟩

/-- The top-closed invariant is inductive along the constant-input run. -/
theorem ppcRun4_top (req : BitVec 4) : ∀ t, maskTopInv (ppcRun4 init req t).mask := by
  intro t
  induction t with
  | zero => simp [ppcRun4, init]; decide
  | succ t ih =>
      change maskTopInv (gStep (ppcRun4 init req t) true req true).mask
      exact primArbiterPpc_mask_top_step (ppcRun4 init req t) req true ih

/-- Grant decode and pointer update commute with `alpha4` at one step. -/
theorem ppc_grant_abs4 (m : BitVec 4) (req : BitVec 4) (i : Fin 4)
    (hM : maskTopInv m) :
    (gOut ({ mask := m } : GState) req true).gnt.getLsbD i.val = true →
      (RTLLink.Protocol.mkGrant
          (RTLLink.Protocol.findGrant 5 (alpha4 m) (absReq4 req)) i.val = true) ∧
      (beta4 (RTLLink.Protocol.arbNextPtr 4 (alpha4 m) (absReq4 req)) =
        alpha4 (gStep ({ mask := m } : GState) true req true).mask) := by
  decide +revert

/-- The idle abstract client 4 makes scanning from pointer 4 equivalent to
scanning from pointer 0. -/
theorem ppc_findGrant_beta4 (p : Fin 5) (req : BitVec 4) :
    RTLLink.Protocol.findGrant 5 p.val (absReq4 req) =
      RTLLink.Protocol.findGrant 5 (beta4 p.val) (absReq4 req) := by
  decide +revert

/-- Projected one-step pointer commutation for any abstract pointer whose
projection equals the RTL priority cut. -/
theorem ppc_alpha_step4_proj (m : BitVec 4) (req : BitVec 4) (p : Fin 5)
    (hM : maskTopInv m) (hp : beta4 p.val = alpha4 m) :
    beta4 (RTLLink.Protocol.arbNextPtr 4 p.val (absReq4 req)) =
      alpha4 (gStep ({ mask := m } : GState) true req true).mask := by
  decide +revert

/-- By induction, the projected abstract pointer at cycle t equals the RTL
priority cut of the state at cycle t (constant request stream). -/
theorem ppc_ptr_run4_eq_alpha (req : BitVec 4) (t : Nat) :
    beta4 (RTLLink.Protocol.ptrRunFrom 4 0 (absInp4 req) t) =
      alpha4 (ppcRun4 init req t).mask := by
  induction t with
  | zero => simp [RTLLink.Protocol.ptrRunFrom, ppcRun4, init, beta4, alpha4]
  | succ t ih =>
      simp only [RTLLink.Protocol.ptrRunFrom, absInp4, ppcRun4]
      have hlt : RTLLink.Protocol.ptrRunFrom 4 0 (absInp4 req) t < 5 := by
        exact RTLLink.Protocol.ptrRunFrom_lt 4 0 (absInp4 req) t (by omega)
      exact ppc_alpha_step4_proj (ppcRun4 init req t).mask req
        ⟨RTLLink.Protocol.ptrRunFrom 4 0 (absInp4 req) t, hlt⟩
        (ppcRun4_top req t) ih

end RTLLink.Spec
