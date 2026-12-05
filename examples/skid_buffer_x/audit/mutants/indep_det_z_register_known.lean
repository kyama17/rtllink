/-
INDEPENDENT MUTANT (must be rejected): the detector treats a Z register bit
as a known zero instead of an uncertainty.

Authored at Stage 4 from the frozen contract only.  `nl_spec` says `xDet`
maps "X/Z/underRst/muxX states to top", and `frozen_definitions` gives the
match arm `| .x | .z => .top`.  A natural misreading is to regard an undriven
`Z` bit as harmless and give it the exact constant `.cst false` (as if Z were
0).  This is distinct from the contract-supplied `indep_z_select_unmarked`,
which mutates the *mux select* marker, not the *register* verdict.

Kill / refuting state: `s = { reg := .z, underRst := false, muxX := false }`.
The contract's `xDet_sound` requires `Dom.gamma (xDet s) s.reg`; the frozen
detector returns `.top` (sound), while this mutant returns `.cst false` and
`gamma (.cst false) .z` is false, so the theorem below cannot elaborate.
-/
import RTLLink.XVal

set_option autoImplicit false

namespace RTLLink.Spec

/-- Make the concretisation predicate decidable for the kernel `decide` kill. -/
local instance (d : Dom) (v : FourState) : Decidable (Dom.gamma d v) := by
  cases d <;> dsimp [Dom.gamma] <;> infer_instance

/-- Mutant detector: an undriven Z register is mistaken for a known zero. -/
def xDetMutZK (s : XState) : Dom :=
  if s.underRst || s.muxX then .top else
  match s.reg with
  | .zero => .cst false
  | .one => .cst true
  | .x => .top
  | .z => .cst false

/-- The kill: detector soundness at the concrete Z-register state. -/
theorem indep_det_z_register_known :
    Dom.gamma (xDetMutZK (⟨.z, false, false⟩ : XState)) (.z : FourState) := by
  decide

end RTLLink.Spec
