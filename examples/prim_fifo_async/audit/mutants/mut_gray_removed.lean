/-
MUTANT (must FAIL typecheck): cross the binary pointers directly over the
CDC boundary (delete dec2gray/gray2dec).  At the 3->4 wrap the Hamming
distance is 3, not 1, and `resolve 3 4 1 = 2` is a ghost pointer.  The
contract killer is `primFifoAsync_bin2gray_roundtrip`,
`primFifoAsync_gray_hamming_le_one` and `primFifoAsync_no_ghost_pointer`.
-/

import RTLLink.Spec.CdcFifoAsync

set_option autoImplicit false

namespace RTLLink.Spec

-- BUG: binary encoding across the boundary instead of Gray.
example : (3 : BitVec 3) ≠ (4 : BitVec 3) ∧ hamming (3 : BitVec 3) (4 : BitVec 3) ≤ 1 := by
  decide

example : resolve (3 : BitVec 3) (4 : BitVec 3) 1 = (3 : BitVec 3) ∨
    resolve (3 : BitVec 3) (4 : BitVec 3) 1 = (4 : BitVec 3) := by
  decide

end RTLLink.Spec
