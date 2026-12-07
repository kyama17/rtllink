import RTLLink.Reduce
import RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Basic

/-
Shared declarations for the N=8 / EDP=0 / DW=32 regression links (#52).
The four one-step theorems live in separate modules so that each kernel
`decide +revert` proof is elaborated in its own process (the host has 7.6 GiB
RAM).  All declarations stay in namespace `RTLLink.Spec`.
-/

set_option autoImplicit false

attribute [instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

namespace RTLLink.Spec

namespace PrimArbiterPpcLargeLink

abbrev GState8 := RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.GState
abbrev gStep8 (s : GState8) (rst_n : Bool) (req : BitVec 8) (ready : Bool) : GState8 :=
  RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.step s rst_n req ready
abbrev gOut8 (s : GState8) (req : BitVec 8) (ready : Bool) :=
  RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.out s req ready
abbrev gInit8 : GState8 := RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.init

end PrimArbiterPpcLargeLink

open PrimArbiterPpcLargeLink

attribute [hw_simp]
  RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.arbReq
  RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.ppcOut
  RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.winner
  RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.index
  RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.maskNext
  RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.step
  RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.out

set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

local notation "gStep8" => PrimArbiterPpcLargeLink.gStep8
local notation "gOut8" => PrimArbiterPpcLargeLink.gOut8

/-- Top-closed mask at N=8. -/
def maskTopInv8 (m : BitVec 8) : Prop :=
  ∀ i : Fin 7, m.getLsbD i.val = true → m.getLsbD (i.val + 1) = true

/-- At most one asserted grant bit (N=8 shape). -/
def onehot0_8 (x : BitVec 8) : Prop :=
  x = 0 ∨ ∃ i : Fin 8, x = (1 : BitVec 8) <<< i.val

instance (m : BitVec 8) : Decidable (maskTopInv8 m) :=
  decidable_of_iff (∀ i : Fin 7, m.getLsbD i.val = true → m.getLsbD (i.val + 1) = true) Iff.rfl
instance (x : BitVec 8) : Decidable (onehot0_8 x) :=
  decidable_of_iff (x = 0 ∨ ∃ i : Fin 8, x = (1 : BitVec 8) <<< i.val) Iff.rfl

theorem maskTopInv8_iff_bv (m : BitVec 8) :
    maskTopInv8 m ↔ (m <<< 1) &&& m = m <<< 1 := by
  decide +revert

theorem onehot0_8_iff_bv (x : BitVec 8) :
    onehot0_8 x ↔ x &&& (x - 1) = 0 := by
  decide +revert

end RTLLink.Spec
