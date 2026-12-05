import RTLLink.Spec.PrimFifoLink

/-!
# Mutant `mut_wrap` for `opentitan-fifo` -- must FAIL to compile

The contract (`acceptance.mutant_targets[2]`, `P3`) fixes the write pointer to
advance on push: `wptr' = if push then wptr + 1 else wptr`.  For `Depth = 2`
the netlist's `{~msb, 0}` set value is exactly the mod-4 carry, so `+ 1` in
`BitVec 2` is the whole pointer update.

Mutation: the write pointer is not advanced on push (`wptr' = wptr`).

Refuting witness: the empty state `wptr = rptr = 0` with `inValid = true`.
The correct `rtlFifoStep` accepts the beat and moves `count` to 1; the mutant
leaves `wptr = rptr` and the decoded `count` stays 0.  The obligation below is
the `count` component of `primFifo_one_step` at that state, so it is **false**
for the mutant and `decide` must reject it.  The start state has a non-zero
memory so the witness is not the all-zero collapse.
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

/-- The empty state with a non-zero memory. -/
def sEmpty : GState :=
  { wptr := 0, rptr := 0, underRst := false, mem := mem2 0x11 0x22 }

/-- A push-only input. -/
def iPush : FifoInput (BitVec 8) :=
  { inValid := true, inData := 0x3C, outReady := false }

/-- The generated step with the pointer update removed: `wptr` is preserved. -/
def badStep (s : GState) (rst_n : Bool) (i : FifoInput (BitVec 8)) : GState :=
  if !rst_n then
    { wptr := 0, rptr := 0, underRst := true, mem := s.mem }
  else
    let push := i.inValid && (!(s.wptr == s.rptr + 2)) && (!s.underRst)
    let pop := i.outReady && (!(s.wptr == s.rptr)) && (!s.underRst)
    { wptr := s.wptr
      rptr := if pop then s.rptr + 1 else s.rptr
      underRst := false
      mem := if push then
          Function.update s.mem ⟨s.wptr.toNat % 2, Nat.mod_lt _ (by decide)⟩ i.inData
        else s.mem }

/-- The `count` component of `primFifo_one_step` at the empty state with
`inValid = true`: the model accepts the beat (count 1), the mutant stays at 0. -/
theorem mut_wrap :
    (toRtl (badStep sEmpty true iPush)).count =
      (rtlFifoStep 1 (toRtl sEmpty) iPush).count := by
  decide

end OpenTitanFifoAudit
