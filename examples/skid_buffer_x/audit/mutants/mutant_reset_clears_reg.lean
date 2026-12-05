/-
MUTANT (must be rejected): `xReset` writes `.zero` while asserting `underRst`.

The frozen definition sets `reg := .x, underRst := true`.  This mutant keeps the
reset flag but drops the uninitialized register, so the reset boundary is
mis-modelled.  The kill is the contract's `xReset_reg_is_x`: the first conjunct
`.zero = .x` is false, so the theorem below cannot elaborate.
-/
import RTLLink.XVal

set_option autoImplicit false

namespace RTLLink.Spec

/-- Mutant reset: the flag is asserted but the register is cleared. -/
def xResetMutClear (s : XState) : XState :=
  { reg := .zero
    underRst := true
    muxX := false }

/-- The kill: the frozen reset statement restated for the mutant. -/
theorem mutant_reset_clears_reg :
    (xResetMutClear (⟨.one, false, false⟩ : XState)).reg = .x ∧
      (xResetMutClear (⟨.one, false, false⟩ : XState)).underRst = true := by
  decide

end RTLLink.Spec
