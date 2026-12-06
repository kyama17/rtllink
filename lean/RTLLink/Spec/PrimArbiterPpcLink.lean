import RTLLink.Spec.Gen.PrimArbiterPpcN4
import RTLLink.Protocol.RoundRobinArbiter
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Basic

/-
# Generated `prim_arbiter_ppc` (N=4, EnDataPort=0) -> first kernel facts

This is the first stateful external-RTL link.  The module
`RTLLink.Spec.Gen.PrimArbiterPpcN4` is emitted by
`scripts/yosys_to_lean.py --prim-arbiter-ppc-n4` from the checked-in 18-cell
Yosys 0.71 JSON of the *adapted* OpenTitan block (commit d1ab82dc, documented
`shimA/` layout, N=4, DW=32 default, EnDataPort=0).  Nothing in the generated
file is hand-edited; `--check` re-emits it byte-for-byte.  The emitter
simulates all 18 cells at 16 masks x 16 requests x 2 ready values (56,320 bit
checks) before accepting its closed forms.

The claim is deliberately small: one kernel-checked step of the mask and
grant decode.  `maskTopInv` is *top-closed* (a suffix of ones), not one-hot:
the Stage 1 phrase "mask onehot0" is false at req=1111 (mask'=1110, popcount
3).  `gnt` is one-hot-or-zero; holding req with `valid_o && !ready_i` keeps
the leading-one index stable.  Every theorem closes at one step over the
16 x 16 x 2 state/input space with `decide`; no pono call, no invariant
synthesis, no `native_decide`, no extra axiom.

Scope: adapted netlist only, N=4, EDP=0, reset deasserted in the linked step,
two-valued logic, no synthesis/timing/assertion claim.  `primArbiterPpc_trace`
(a trace equivalence with `RoundRobinArbiter`) is a stretch goal and is not
part of this contract.
-/

set_option autoImplicit false

-- A Mathlib combinatorics file marks `Fintype.decidableForallFintype` as a
-- non-instance globally.  Restore the two finite-quantifier instances here so
-- `decide` can enumerate the `Fin 3`/`Fin 4` quantifiers in `maskTopInv` and
-- `onehot0`.  This is a constructive, axiom-free instance selection.
attribute [instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

namespace RTLLink.Spec

open RTLLink.Spec.Gen.PrimArbiterPpcN4

-- `gStep`/`gOut`/`gInit` are already global names of the FIFO link.  Keep the
-- three generated projections in a link-local namespace and expose them to
-- the frozen theorem statements with local notations, exactly as the existing
-- `ArbiterLink` does.  No new global declaration collides with earlier links.
namespace PrimArbiterPpcLink

open RTLLink.Spec.Gen.PrimArbiterPpcN4

/-- The generated clock-edge transition with reset deasserted. -/
abbrev gStep (s : GState) (rst_n : Bool) (req : BitVec 4) (ready : Bool) : GState :=
  step s rst_n req ready

/-- The generated combinational decode (`gnt`, `idx`, `valid`, `data`). -/
abbrev gOut (s : GState) (req : BitVec 4) (ready : Bool) : PpcOut :=
  out s req ready

/-- The generated post-reset state (`mask = 0`). -/
abbrev gInit : GState := init

end PrimArbiterPpcLink

local notation "gStep" => RTLLink.Spec.PrimArbiterPpcLink.gStep
local notation "gOut" => RTLLink.Spec.PrimArbiterPpcLink.gOut
local notation "gInit" => RTLLink.Spec.PrimArbiterPpcLink.gInit

/-- Top-closed mask: every asserted bit is followed by an asserted bit.
The reachable set from reset is exactly {0000,1000,1100,1110,1111}. -/
def maskTopInv (m : BitVec 4) : Prop :=
  forall i : Fin 3, m.getLsbD i.val = true -> m.getLsbD (i.val + 1) = true

/-- At most one asserted grant bit. -/
def onehot0 (x : BitVec 4) : Prop :=
  x = 0 ∨ ∃ i : Fin 4, x = (1 : BitVec 4) <<< i.val

-- Instance search does not unfold the two definitions above, so `decide`
-- cannot see their finite quantifiers.  These constructive instances expose
-- the unfolded propositions; they add no axiom and no trusted computation.
instance (m : BitVec 4) : Decidable (maskTopInv m) :=
  decidable_of_iff (∀ i : Fin 3, m.getLsbD i.val = true -> m.getLsbD (i.val + 1) = true)
    Iff.rfl

instance (x : BitVec 4) : Decidable (onehot0 x) :=
  decidable_of_iff (x = 0 ∨ ∃ i : Fin 4, x = (1 : BitVec 4) <<< i.val) Iff.rfl

/-- The contract's mask-wrap mutant: on acceptance the leading `ppc_out[3]`
is rotated into bit 0 instead of appending a zero. -/
def gStepMutMaskWrap (s : GState) (rst_n : Bool) (req : BitVec 4) (ready : Bool) : GState :=
  let p := ppcOut s req
  { mask := if rst_n then
      (if req != 0 && ready then
        BitVec.ofBoolListLE [p.getLsbD 3, p.getLsbD 0, p.getLsbD 1, p.getLsbD 2]
       else if req != 0 && !ready then p else s.mask)
    else 0 }

/-- **Headline.**  The top-closed mask is inductive, the grant is
one-hot-or-zero, and a held request under backpressure keeps its index. -/
theorem primArbiterPpc_first (s : GState) (req : BitVec 4) (ready : Bool)
    (hM : maskTopInv s.mask) :
    maskTopInv (gStep s true req ready).mask ∧
      onehot0 (gOut s req ready).gnt ∧
      (req ≠ 0 → ready = false →
        (gOut (gStep s true req false) req false).idx =
          (gOut s req false).idx) := by
  decide +revert

/-- One-step inductivity of the top-closed mask. -/
theorem primArbiterPpc_mask_top_step (s : GState) (req : BitVec 4) (ready : Bool)
    (hM : maskTopInv s.mask) : maskTopInv (gStep s true req ready).mask := by
  decide +revert

/-- `gnt_o` is `winner` when ready, otherwise zero; `winner` is prefix-OR
xored with its left shift, hence one-hot-or-zero. -/
theorem primArbiterPpc_gnt_onehot0 (s : GState) (req : BitVec 4) (ready : Bool) :
    onehot0 (gOut s req ready).gnt := by
  decide +revert

/-- With `valid_o && !ready_i` the whole `ppc_out` is held in the mask, so
the leading one (and hence `idx_o`) is unchanged on the next cycle. -/
theorem primArbiterPpc_backpressure_lock (s : GState) (req : BitVec 4)
    (hM : maskTopInv s.mask) (hreq : req ≠ 0) :
    (gOut (gStep s true req false) req false).idx = (gOut s req false).idx := by
  decide +revert

/-- For a non-zero request the grant bit is exactly `1 << idx_o`. -/
theorem primArbiterPpc_idx_gnt_agree (s : GState) (req : BitVec 4) (hreq : req ≠ 0) :
    (gOut s req true).gnt = (1 : BitVec 4) <<< (gOut s req true).idx.toNat := by
  decide +revert

/-- The active-low asynchronous reset clears the sole register. -/
theorem primArbiterPpc_reset (s : GState) (req : BitVec 4) (ready : Bool) :
    gStep s false req ready = gInit := by
  decide +revert

/-- The frozen mask-wrap mutant is distinguishable whenever a request is
present.  The `req ≠ 0` hypothesis is necessary: with no request both steps
hold the mask.  Contract clarification recorded in `notes.md`. -/
theorem primArbiterPpc_mask_wrap_killed (s : GState) (req : BitVec 4)
    (hM : maskTopInv s.mask) (hreq : req ≠ 0) :
    (gStepMutMaskWrap s true req true).mask ≠ (gStep s true req true).mask := by
  decide +revert

end RTLLink.Spec
