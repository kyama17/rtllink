/-
MUTANT (must FAIL typecheck): shorten `prim_flop_2sync` to one stage, so the
stale bound becomes k <= 1.  The contract's trace 2 has a resolved first
stage that is still old; the two-stage snapshot is exactly k = 2 stale.

The predicate is an `abbrev` (not a `def`) so that `decide` unfolds it during
instance synthesis, and the snapshots are concrete decoded values from the
pinned two-stage trace: (p=2, sync=0) and (p=3, sync=1), both k = 2.  The
refutation is therefore the intended "k=2 violates the one-stage bound", not
a missing Decidable instance.
-/

import RTLLink.Spec.CdcFifoAsync

set_option autoImplicit false

namespace RTLLink.Spec

open RTLLink.Protocol

abbrev staleOneStage (p sync : Fin 8) : Prop :=
  sync.val = p.val ∨ sync.val = (p.val + 7) % 8

-- BUG: one-stage bound on the concrete two-stage stale witness (p = 2,
-- decoded sync = 0, i.e. k = 2).
example : staleOneStage (2 : Fin 8) (0 : Fin 8) := by
  decide

-- BUG: the other two-stage snapshot (p = 3, sync = 1) is also k = 2.
example : staleOneStage (3 : Fin 8) (1 : Fin 8) := by
  decide

end RTLLink.Spec
