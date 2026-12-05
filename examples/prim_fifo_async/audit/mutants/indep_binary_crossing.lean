/-
Independent mutant (authored from `contract.json` alone as the Stage-3
stand-in; the Stage-4 reviewer may add further `indep_*.lean` files): cross
the binary pointer value directly over the domain boundary instead of its
Gray code.  The contract's `primFifoAsync_bin2gray_roundtrip` and
`primFifoAsync_gray_hamming_le_one` must refute it.  This file MUST FAIL
typecheck.
-/

import RTLLink.Spec.CdcFifoAsync

set_option autoImplicit false

namespace RTLLink.Spec

-- BUG: the raw binary pointer is sampled, not `dec2gray d`.
def binCrossing (d : Fin 8) : BitVec 3 := BitVec.ofNat 3 d.val

example : ∀ d : Fin 8, primFifoAsync_gray2bin (binCrossing d) = d := by
  decide +revert

example : hamming (binCrossing (4 : Fin 8)) (binCrossing (3 : Fin 8)) ≤ 1 := by
  decide

end RTLLink.Spec
