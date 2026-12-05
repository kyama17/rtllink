import RTLLink.Spec.PrimFifoLink

/-!
# Independent mutant `indep_count_mod_depth` for `opentitan-fifo` -- must FAIL

Authored at Stage 4 from `contract.json` alone (the reviewer did not write the
proof).  The contract's `nl_spec` and `P3`/`P4` fix the occupancy as the frozen
if-chain over the two wrap counters:

    count = 0 if wptr = rptr, 2 if wptr = rptr + 2, else 1   (mod 4)

because `Depth = 2` means the wrap counter is two bits (`Depth + 1` values of
occupancy, `0..2` plus the wrapped pointer state).

Mutation: a counter that wraps at `Depth` instead of `Depth + 1`, i.e.

    count = (wptr - rptr) mod Depth   (Depth = 2)

At occupancy 1 and 0 this agrees with the contract, which is the point of an
independent mutant: it is not a copy of an implementer mutant.

Refuting state: full, `wptr = 2`, `rptr = 0`, `underRst = false`, memory
`[0xAA, 0x55]`.  The contract's decode gives `count = 2`; the mutant wraps
`2 mod 2 = 0` and calls a full FIFO empty.  The obligation below is therefore
false, and `decide` must reject the file.
-/

set_option autoImplicit false

namespace OpenTitanFifoAudit

open RTLLink.Spec
open RTLLink.Protocol
open RTLLink.Spec.Gen.PrimFifoD2
open RTLLink.Spec.PrimFifoLink

/-- The two-word memory `[a, b]` of the generated state. -/
def mem2 (a b : BitVec 8) : Fin 2 → BitVec 8 :=
  fun k => if (k : Nat) = 0 then a else b

/-- The full state of the contract's vacuity witness. -/
def sFull : GState :=
  { wptr := 2, rptr := 0, underRst := false, mem := mem2 0xAA 0x55 }

/-- Occupancy that wraps at `Depth = 2` instead of `Depth + 1 = 3` values. -/
def badCount (s : GState) : Nat :=
  (s.wptr - s.rptr).toNat % 2

/-- The occupancy law at the full state: the contract says 2, the mutant 0. -/
theorem indep_count_mod_depth :
    badCount sFull = (toRtl sFull).count := by
  decide

end OpenTitanFifoAudit
