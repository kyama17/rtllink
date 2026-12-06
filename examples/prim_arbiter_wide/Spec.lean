import RTLLink.Spec.PrimArbiterPpcLarge
import RTLLink.BVDecideBridge

/-!
# User specification: wide adapted OpenTitan `prim_arbiter_ppc`

Two pinned word-level instances: `N=4, EnDataPort=1, DW=8` and
`N=8, EnDataPort=0, DW=32`.  The generated models are
`RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8` and
`RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0`; the link theorems live in
`RTLLink.Spec.PrimArbiterPpcLarge` and use the delayed cone expansion tactic
from `RTLLink.Reduce`.  `RTLLink.BVDecideBridge` supplies the `bv_decide`
backend for fixed-width BitVec lemmas.
-/

set_option autoImplicit false

namespace RTLLink.Example.PrimArbiterWide

/-- Generated state of the claimed N=4 / EDP=1 / DW=8 image. -/
abbrev State4 := RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8.GState

/-- Generated state of the N=8 / EDP=0 / DW=32 image. -/
abbrev State8 := RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.GState

end RTLLink.Example.PrimArbiterWide
