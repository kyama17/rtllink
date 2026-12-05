import RTLLink.Spec.PrimFifoLink

/-!
# Mutant `mut_full` for `opentitan-fifo` -- must FAIL to compile

The contract (`acceptance.mutant_targets[1]`, `P3`) fixes
`full = wptr == rptr + 2` (the wrap-counter MSB flip for `Depth = 2`) and
`inReady = !full && !underRst`.

Mutation: `full` is decoded as `wptr == rptr` (i.e. "full" and "empty" are
confused); `inReady` then reads `!(wptr == rptr) && !underRst`.

Refuting witness: the empty state `wptr = rptr = 0` with `underRst = false`.
`rtlFifoOut 1 [] _` has `inReady = true` (an empty FIFO accepts a beat); the
mutant has `false`.  The obligation below is the `inReady` component of
`primFifo_out` at that state, so it is **false** for the mutant and `decide`
must reject it.  The output is Moore-shaped, so the refuting input is idle.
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

/-- The empty state. -/
def sEmpty : GState :=
  { wptr := 0, rptr := 0, underRst := false, mem := mem2 0x00 0x00 }

/-- An idle input. -/
def iIdle : FifoInput (BitVec 8) :=
  { inValid := false, inData := 0x00, outReady := false }

/-- The output cone with `full` confused with `empty`: only `inReady` changes. -/
def badOut (s : GState) : FifoOutput (BitVec 8) :=
  { outValid := (!(s.wptr == s.rptr)) && (!s.underRst)
    outData :=
      if (!(s.wptr == s.rptr)) && (!s.underRst) then
        some (s.mem ⟨s.rptr.toNat % 2, Nat.mod_lt _ (by decide)⟩)
      else none
    inReady := (!(s.wptr == s.rptr)) && (!s.underRst) }

/-- The `inReady` component of `primFifo_out` at the empty state: the model
says `true`, the mutant says `false`. -/
theorem mut_full :
    (badOut sEmpty).inReady = (rtlFifoOut 1 (toRtl sEmpty) iIdle).inReady := by
  decide

end OpenTitanFifoAudit
