import RTLLink.Spec.PrimFifoLink

/-!
# Mutant `mut_pass` for `opentitan-fifo` -- must FAIL to compile

The contract (`acceptance.mutant_targets[0]`) fixes the generated output to the
`Pass = 0` cone: `outValid = !empty && !underRst` and `outData = none` when
empty (`P7`).  The adapted source is elaborated with `Pass = 0`
(`PRIM_PARAMS`), which the emitter checks against the 49-cell census.

Mutation: the `Pass = 1` pass-through arm, i.e. the empty FIFO asserts
`outValid` whenever `inValid` is high and drives `inData` through:

    outValid = (!empty || inValid) && !underRst
    outData  = some inData   when empty and inValid

Refuting witness: the empty state `wptr = rptr = 0`, `underRst = false`,
`inValid = true`.  `rtlFifoOut 1 [] _` has `outValid = false` (`0 < count` is
false); the mutant has `true`.  The obligation below is the `outValid`
component of `primFifo_out` at that state, so it is **false** for the mutant
and `decide` must reject it.  The pointer transition is unchanged, so
`primFifo_one_step` alone would not see this bug.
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

/-- A push-only input; the `Pass = 1` output is Mealy in `inValid`. -/
def iPush : FifoInput (BitVec 8) :=
  { inValid := true, inData := 0x3C, outReady := false }

/-- The `Pass = 1` output cone: the valid gate adds `inValid`, and the empty
`outData` is the input word instead of `none`. -/
def badOut (s : GState) (i : FifoInput (BitVec 8)) : FifoOutput (BitVec 8) :=
  { outValid := ((!(s.wptr == s.rptr)) || i.inValid) && (!s.underRst)
    outData :=
      if ((!(s.wptr == s.rptr)) || i.inValid) && (!s.underRst) then
        some (if (s.wptr == s.rptr) && i.inValid then i.inData
              else s.mem ⟨s.rptr.toNat % 2, Nat.mod_lt _ (by decide)⟩)
      else none
    inReady := (!(s.wptr == s.rptr + 2)) && (!s.underRst) }

/-- The `outValid` component of `primFifo_out` at the empty state with
`inValid = true`: the `Pass = 0` model says `false`, the mutant says `true`. -/
theorem mut_pass :
    (badOut sEmpty iPush).outValid =
      (rtlFifoOut 1 (toRtl sEmpty) iPush).outValid := by
  decide

end OpenTitanFifoAudit
