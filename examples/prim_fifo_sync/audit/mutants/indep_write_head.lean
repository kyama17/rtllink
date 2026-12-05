import RTLLink.Spec.PrimFifoLink

/-!
# Independent mutant `indep_write_head` for `opentitan-fifo` -- must FAIL

Authored at Stage 4 from `contract.json` alone (the reviewer did not write the
proof).  The contract's `nl_spec` and law `P5` fix the storage write cone to

    if push then update mem (wptr % 2) inData else mem

i.e. the write goes to the **tail** word (`wptr % 2`), while the read is
`mem (rptr % 2)` (`P6`).

Mutation: the write is addressed with `rptr % 2` (the head) instead of
`wptr % 2` (the tail).  The pointer transitions, the full/empty decode and the
output cone are unchanged, so a test that only inspects `count` or the output
would not see it; this mutant is aimed at the memory component of the step.

Refuting state: occupancy 1, `wptr = 1`, `rptr = 0`, `underRst = false`, memory
`[0x11, 0x22]`, with a push of `0x3C` and no pop.  That state is inside
`primFifoInv`.  The contract writes `0x3C` into word 1 (the tail); the mutant
writes word 0 (the head) and leaves word 1 at `0x22`.  The obligation below is
therefore false, and `decide` must reject the file.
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

/-- Occupancy 1: one slot free, so a push is accepted. -/
def sOne : GState :=
  { wptr := 1, rptr := 0, underRst := false, mem := mem2 0x11 0x22 }

/-- A push-only input. -/
def iPush : FifoInput (BitVec 8) :=
  { inValid := true, inData := 0x3C, outReady := false }

/-- Word 1 of the memory. -/
def idx1 : Fin 2 := ⟨1, by decide⟩

/-- The generated step with the storage write addressed by the head. -/
def badStep (s : GState) (rst_n : Bool) (i : FifoInput (BitVec 8)) : GState :=
  if !rst_n then
    { wptr := 0, rptr := 0, underRst := true, mem := s.mem }
  else
    let push := i.inValid && (!(s.wptr == s.rptr + 2)) && (!s.underRst)
    let pop := i.outReady && (!(s.wptr == s.rptr)) && (!s.underRst)
    { wptr := if push then s.wptr + 1 else s.wptr
      rptr := if pop then s.rptr + 1 else s.rptr
      underRst := false
      mem := if push then
          Function.update s.mem ⟨s.rptr.toNat % 2, Nat.mod_lt _ (by decide)⟩ i.inData
        else s.mem }

/-- Word 1 after the push: the contract stores `0x3C`, the mutant keeps
`0x22` and writes the head word instead. -/
theorem indep_write_head :
    (badStep sOne true iPush).mem idx1 = (gStep sOne true iPush).mem idx1 := by
  decide

end OpenTitanFifoAudit
