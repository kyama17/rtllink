/-
MUTANT (must be rejected): `xStep` clears `.x` to `.zero` instead of holding it.

The frozen definition is
  reg := if s.reg = .x then .x else i.inData
so X is absorbing.  This mutant flips the then-branch to `.zero`, turning the
stateful detector into a one-cycle forgetful one.  The kill is the contract's
first lemma `xHold_step`: at `s.reg = .x` the mutant's result is `.zero`, so
the theorem below cannot elaborate.  Killed by `xHold_step` and `xRun_hold`.
-/
import RTLLink.XVal

set_option autoImplicit false

namespace RTLLink.Spec

/-- Mutant transition: an X register is cleared instead of held. -/
def xStepMutClear (s : XState) (i : SkidInput4) : XState :=
  { reg := if s.reg = .x then .zero else i.inData
    underRst := false
    muxX := false }

/-- The kill: the frozen first lemma restated for the mutant. -/
theorem mutant_x_clears_on_step :
    (xStepMutClear (⟨.x, false, false⟩ : XState)
      (⟨.one, .zero, .one⟩ : SkidInput4)).reg = .x := by
  decide

end RTLLink.Spec
