/-
MUTANT (must be rejected): `xMux` never marks an X/Z select in `muxX`.

The frozen definition sets `muxX := c = .x || c = .z`.  This mutant always
sets `muxX := false`, so the detector stops being conservative at a control
mux.  The kill is the contract's concrete false-positive witness at `c = .x`,
two equal known branches (`mux4 .x .one .one = .one` is X-free): the real
detector returns `.top`, the mutant returns `.cst true`, so the theorem below
cannot elaborate.
-/
import RTLLink.XVal

set_option autoImplicit false

namespace RTLLink.Spec

/-- Make the X-free predicate decidable for the kernel `decide` kill. -/
local instance (v : FourState) : Decidable (XFree v) := by
  unfold XFree
  infer_instance

/-- Mutant mux: the concrete register selection is kept, the marker is dropped. -/
def xMuxMutNoMark (c : FourState) (t f : XState) : XState :=
  { reg := mux4 c t.reg f.reg
    underRst := t.underRst && f.underRst
    muxX := false }

/-- The kill: the frozen false-positive witness at its concrete instantiation. -/
theorem mutant_mux_ignores_x_select :
    xDet (xMuxMutNoMark .x ⟨.one, false, false⟩ ⟨.one, false, false⟩) = .top ∧
      XFree (mux4 .x .one .one) := by
  decide

end RTLLink.Spec
