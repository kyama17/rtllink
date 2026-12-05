/-
INDEPENDENT MUTANT (must be rejected): the detector marks an `X` select but
forgets the `Z` select.

Authored from the frozen contract's `nl_spec` alone: "xMux ... marks an X/Z
select as muxX = true".  A natural misreading is to set the marker only for
`.x`, treating `.z` as an ordinary undriven-but-harmless value.  This is a
different error from the implementer's `mutant_mux_ignores_x_select` (which
drops the marker for both X and Z), so it is an independent sample: it tests
the contract's own `X/Z` wording rather than the implementer's reading of the
code.  Stage 4 reviewers may add a further independent mutant.

Kill: the false-positive witness at `c = .z` over two equal known branches.
The frozen `mux4 .z .one .one = .one` is X-free while the real detector returns
`.top`; this mutant returns `.cst true`, so the theorem below fails.
-/
import RTLLink.XVal

set_option autoImplicit false

namespace RTLLink.Spec

/-- Make the X-free predicate decidable for the kernel `decide` kill. -/
local instance (v : FourState) : Decidable (XFree v) := by
  unfold XFree
  infer_instance

/-- Mutant mux: only an `X` select sets the optimism marker; `Z` does not. -/
def xMuxMutXOnly (c : FourState) (t f : XState) : XState :=
  { reg := mux4 c t.reg f.reg
    underRst := t.underRst && f.underRst
    muxX := c = .x }

/-- The kill: X-free false-positive witness at a `Z` select. -/
theorem indep_z_select_unmarked :
    xDet (xMuxMutXOnly .z ⟨.one, false, false⟩ ⟨.one, false, false⟩) = .top ∧
      XFree (mux4 .z .one .one) := by
  decide

end RTLLink.Spec
