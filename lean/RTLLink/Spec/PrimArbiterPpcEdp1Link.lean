import RTLLink.Reduce
import RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Basic
import Lean.Elab.Tactic.Omega

/-
EDP=1 / N=4 / DW=8 regression link (issue #52, task `model-reduce-bench`).
Split out of the frozen facade `YosysPrimArbiterPpcLarge` so that the kernel
`decide +revert` proof terms do not exhaust the host's memory in one process.
All declarations stay in namespace `RTLLink.Spec`; the facade and the claim
ledger refer to these names unchanged.

The generated module is emitted by
`scripts/yosys_to_lean.py --prim-arbiter-ppc-n4-edp1-dw8`; no generated
definition is hand-edited.  The shim pinned from #50 declares `data_i` as ONE
`[DW-1:0]` word, so `data_i[idx]` is one zero-extended bit; the faithful
datapath law below contains `&&& 1`.  The Stage-1/2 full-word variant is
recorded as STUCK in `research/tasks/model-reduce-bench/sketches/`.
-/

set_option autoImplicit false

attribute [instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

namespace RTLLink.Spec

/- Link-local aliases: no collision with the seven #50 theorems. -/
namespace PrimArbiterPpcLargeLink

abbrev GState4 := RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8.GState
abbrev gStep4 (s : GState4) (rst_n : Bool) (req : BitVec 4) (ready : Bool) : GState4 :=
  RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8.step s rst_n req ready
abbrev gOut4 (s : GState4) (req : BitVec 4) (data : Fin 4 → BitVec 8) (ready : Bool) :=
  RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8.out s req data ready
abbrev gInit4 : GState4 := RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8.init

end PrimArbiterPpcLargeLink

open PrimArbiterPpcLargeLink

-- Generated definitions are frozen: the task-local `hw_simp` simplifier used
-- by `cone_eq` is configured here, with no hand edit to the generated file.
attribute [hw_simp]
  RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8.arbReq
  RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8.ppcOut
  RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8.winner
  RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8.index
  RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8.maskNext
  RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8.step
  RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8.out

-- Kernel enumeration of the finite 16x16x2 state/input space; no new axiom.
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

local notation "gStep4" => PrimArbiterPpcLargeLink.gStep4
local notation "gOut4" => PrimArbiterPpcLargeLink.gOut4

/-- Top-closed mask at N=4: every asserted bit is followed by an asserted bit. -/
def maskTopInv4 (m : BitVec 4) : Prop :=
  ∀ i : Fin 3, m.getLsbD i.val = true → m.getLsbD (i.val + 1) = true

/-- At most one asserted grant bit (N=4 shape). -/
def onehot0_4 (x : BitVec 4) : Prop :=
  x = 0 ∨ ∃ i : Fin 4, x = (1 : BitVec 4) <<< i.val

instance (m : BitVec 4) : Decidable (maskTopInv4 m) :=
  decidable_of_iff (∀ i : Fin 3, m.getLsbD i.val = true → m.getLsbD (i.val + 1) = true) Iff.rfl
instance (x : BitVec 4) : Decidable (onehot0_4 x) :=
  decidable_of_iff (x = 0 ∨ ∃ i : Fin 4, x = (1 : BitVec 4) <<< i.val) Iff.rfl

/-- The inherited Fin shape is equivalent to a bit-trick shape (16 cases). -/
theorem maskTopInv4_iff_bv (m : BitVec 4) :
    maskTopInv4 m ↔ (m <<< 1) &&& m = m <<< 1 := by
  decide +revert

theorem onehot0_4_iff_bv (x : BitVec 4) :
    onehot0_4 x ↔ x &&& (x - 1) = 0 := by
  decide +revert

/-- The faithful EDP=1 datapath law (frozen signature, netlist-correct RHS). -/
theorem primArbiterPpcData_eq (s : GState4) (req : BitVec 4)
    (data : Fin 4 → BitVec 8) (hreq : req ≠ 0) :
    (gOut4 s req data true).data =
      data ⟨(gOut4 s req data true).idx.toNat, by omega⟩ &&& 1 := by
  rcases s with ⟨mask⟩
  model_reduce
  cone_eq

/-- The top-closed mask is one-step inductive at EDP=1. -/
theorem primArbiterPpcMaskTopStepEdp1 (s : GState4) (req : BitVec 4)
    (ready : Bool) (hM : maskTopInv4 s.mask) :
    maskTopInv4 (gStep4 s true req ready).mask := by
  rcases s with ⟨mask⟩
  rw [maskTopInv4_iff_bv] at hM ⊢
  model_reduce
  cone_eq

/-- `gnt_o` is one-hot-or-zero at EDP=1 (the datapath does not affect it). -/
theorem primArbiterPpcGntOnehot0Edp1 (s : GState4) (req : BitVec 4)
    (data : Fin 4 → BitVec 8) (ready : Bool) :
    onehot0_4 (gOut4 s req data ready).gnt := by
  rcases s with ⟨mask⟩
  rw [onehot0_4_iff_bv]
  model_reduce
  clear data
  cone_eq

/-- For a non-zero request the grant bit is `1 << idx_o` at EDP=1. -/
theorem primArbiterPpcIdxGntAgreeEdp1 (s : GState4) (req : BitVec 4)
    (data : Fin 4 → BitVec 8) (hreq : req ≠ 0) :
    (gOut4 s req data true).gnt = (1 : BitVec 4) <<< (gOut4 s req data true).idx.toNat := by
  rcases s with ⟨mask⟩
  model_reduce
  clear data
  cone_eq

/-- Holding a request under backpressure keeps the leading-one index. -/
theorem primArbiterPpcBackpressureLockEdp1 (s : GState4) (req : BitVec 4)
    (data : Fin 4 → BitVec 8) (hM : maskTopInv4 s.mask) (hreq : req ≠ 0) :
    (gOut4 (gStep4 s true req false) req data false).idx =
      (gOut4 s req data false).idx := by
  rcases s with ⟨mask⟩
  rw [maskTopInv4_iff_bv] at hM
  simp at hM
  model_reduce
  clear data
  cone_eq

end RTLLink.Spec
