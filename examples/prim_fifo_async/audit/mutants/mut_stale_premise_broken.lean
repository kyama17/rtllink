/-
MUTANT (must FAIL typecheck): drop the stale premise and let the synchronized
pointer run ahead of the true pointer (sync = p + 1).  The full flag is then
computed against a future pointer and a 5th write is admitted while occ would
exceed 4.  The killers are `primFifoAsync_full_conservative` and
`primFifoAsync_empty_conservative`.
-/

import RTLLink.Spec.CdcFifoAsync

set_option autoImplicit false

namespace RTLLink.Spec

-- BUG: no stale premise; `sync` may be `rptr + 1`.
def wreadyBroken (w r sync : Fin 8) : Bool := decide (w ≠ (sync ^^^ 4))

example : ∀ (w r sync : Fin 8),
    wreadyBroken w r sync = false → occ w r ≤ 4 := by
  decide +revert

-- The concrete killer: w = 5, r = 0, sync = 0 (no stale premise) gives
-- full_o deasserted and occ = 5; the correct contract rejects this state.
example : ¬(wreadyBroken (5 : Fin 8) (0 : Fin 8) (0 : Fin 8) = true ∧
    occ (5 : Fin 8) (0 : Fin 8) > 4) := by
  decide

end RTLLink.Spec
