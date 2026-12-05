/-
INDEPENDENT MUTANT (must be rejected): the detector ignores the local
reset-uninitialized flag `underRst`.

Authored at Stage 4 from the frozen contract only.  `nl_spec` says
"`xDet : XState -> Dom` maps known bits to exact constants and X/Z/underRst/muxX
states to top", and `frozen_definitions` gives
  `if s.underRst || s.muxX then .top else ...`.
A natural contract-only misreading is to treat the flag as bookkeeping for the
reset boundary theorem and let the detector read only the register and the mux
marker.  This is independent of the implementer's mux-marker and reset-value
mutants: it keeps `xReset`, `xStep` and `xMux` exactly as frozen.

Kill / refuting state: `s = { reg := .zero, underRst := true, muxX := false }`
(the contract's own vacuity witness `(reg=.zero, underRst=true)`).  The frozen
contract requires `xDet s = .top`, while this mutant returns `.cst false`, so
the theorem below cannot elaborate.
-/
import RTLLink.XVal

set_option autoImplicit false

namespace RTLLink.Spec

/-- Mutant detector: reset-uninitialized states are no longer conservative. -/
def xDetMutNoResetFlag (s : XState) : Dom :=
  if s.muxX then .top else
  match s.reg with
  | .zero => .cst false
  | .one => .cst true
  | .x | .z => .top

/-- The kill: the contract's concrete reset witness must still report top. -/
theorem indep_det_ignores_reset_flag :
    xDetMutNoResetFlag (⟨.zero, true, false⟩ : XState) = .top := by
  decide

end RTLLink.Spec
