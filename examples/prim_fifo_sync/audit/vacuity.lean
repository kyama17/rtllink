import RTLLink.Spec.PrimFifoLink

/-!
# Vacuity witness for `opentitan-fifo`

Concrete evaluations of the **generated** adapted OpenTitan `prim_fifo_sync`
model (`RTLLink/Spec/Gen/PrimFifoD2.lean`) and of the frozen headline
`RTLLink.Spec.primFifo_one_step`.  Every state below has a non-empty or
partially filled memory, so a model that collapsed the array, dropped the
write, or always read word 0 cannot pass.

Matches `contract.json` `acceptance.vacuity_content`, with one clarification
recorded here: item (3) of the contract asks for a *full-state* push and pop
with both handshakes.  In this block `wready_o = ~full_o & ~under_rst`, so a
full FIFO cannot accept a beat even while popping; the both-handshake witness
is therefore taken at occupancy 1 (neither empty nor full), where `push` and
`pop` are both asserted.  The full state itself is exercised in item (2).

1. **empty**: `wptr = 0`, `rptr = 0`, `mem = [0x00, 0x00]`;
   `primFifoInv` holds, `outValid = false`, `outData = none`,
   `inReady = true`.
2. **full**: `wptr = 2`, `rptr = 0`, `mem = [0xAA, 0x55]`;
   `primFifoInv` holds, `outValid = true`, `outData = some 0xAA`,
   `inReady = false`.
3. **both handshakes**, occupancy 1: `wptr = 1`, `rptr = 0`,
   `mem = [0x11, 0x22]`, `inValid = true`, `inData = 0x3C`,
   `outReady = true`: the emitted beat is `0x11`, the new tail cell is
   `0x3C`, both pointers advance and the occupancy stays 1.
4. **wrapping**: `wptr = 0`, `rptr = 3`, `mem = [0x11, 0x22]`:
   `head = 1`, `count = 1`; a pop emits `0x22` and wraps `rptr` to 0.
5. **non-invariant witnesses**: `underRst = true` at the empty pointers and
   `wptr = 3`, `rptr = 0` are both outside `primFifoInv`.  At the second one
   the one-step equality really fails (`count` 0 vs 2), so the invariant is
   not decorative.

`OutputZeroIfEmpty` is **not** a mutant: when the FIFO is empty `outData` is
`none` regardless of the raw `rdata_o`, so flipping the empty read value is
unobservable through `FifoOutput`.  The emitter still refuses a JSON whose
empty read is not zero (P6).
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

/-- Index `0` of the generated memory. -/
def idx0 : Fin 2 := ⟨0, by decide⟩

/-- Index `1` of the generated memory. -/
def idx1 : Fin 2 := ⟨1, by decide⟩

/-- (1) Empty state, zero memory. -/
def sEmpty : GState :=
  { wptr := 0, rptr := 0, underRst := false, mem := mem2 0x00 0x00 }

/-- (2) Full state, distinct words. -/
def sFull : GState :=
  { wptr := 2, rptr := 0, underRst := false, mem := mem2 0xAA 0x55 }

/-- (3) Occupancy 1: neither empty nor full, so both handshakes occur. -/
def sOne : GState :=
  { wptr := 1, rptr := 0, underRst := false, mem := mem2 0x11 0x22 }

/-- (4) Wrapping state: one entry at the high word. -/
def sWrap : GState :=
  { wptr := 0, rptr := 3, underRst := false, mem := mem2 0x11 0x22 }

/-- (5a) The `under_rst` witness. -/
def sUnder : GState :=
  { wptr := 0, rptr := 0, underRst := true, mem := mem2 0x00 0x00 }

/-- (5b) The `wptr = rptr + 3` witness. -/
def sBad : GState :=
  { wptr := 3, rptr := 0, underRst := false, mem := mem2 0x00 0x00 }

/-- An idle input. -/
def iIdle : FifoInput (BitVec 8) :=
  { inValid := false, inData := 0x00, outReady := false }

/-- A push-only input. -/
def iPush : FifoInput (BitVec 8) :=
  { inValid := true, inData := 0x3C, outReady := false }

/-- A pop-only input. -/
def iPop : FifoInput (BitVec 8) :=
  { inValid := false, inData := 0x00, outReady := true }

/-- A push-and-pop input. -/
def iBoth : FifoInput (BitVec 8) :=
  { inValid := true, inData := 0x3C, outReady := true }

/-! ## (1) Empty -/

example : primFifoInv sEmpty := by simp [primFifoInv, sEmpty]

example : (gOut sEmpty).outValid = false := by decide

example : (gOut sEmpty).outData = none := by decide

example : (gOut sEmpty).inReady = true := by decide

/-- The headline instantiates at the empty state. -/
example :
    toRtl (gStep sEmpty true iIdle) = rtlFifoStep 1 (toRtl sEmpty) iIdle :=
  primFifo_one_step sEmpty iIdle (by simp [primFifoInv, sEmpty])

/-! ## (2) Full -/

example : primFifoInv sFull := by simp [primFifoInv, sFull]

example : (toRtl sFull).count = 2 := by decide

example : (gOut sFull).outValid = true := by decide

example : (gOut sFull).outData = some (0xAA : BitVec 8) := by decide

example : (gOut sFull).inReady = false := by decide

/-- The headline instantiates at the full state. -/
example :
    toRtl (gStep sFull true iPop) = rtlFifoStep 1 (toRtl sFull) iPop :=
  primFifo_one_step sFull iPop (by simp [primFifoInv, sFull])

/-! ## (3) Both handshakes at occupancy 1 -/

example : primFifoInv sOne := by simp [primFifoInv, sOne]

/-- A push and a pop occur in the same cycle; the occupancy stays 1. -/
example : (toRtl (gStep sOne true iBoth)).count = 1 := by decide

example : (toRtl (gStep sOne true iBoth)).tail = 0 := by decide

example : (toRtl (gStep sOne true iBoth)).head = 1 := by decide

/-- The emitted beat is the old head word `0x11`. -/
example : (gOut sOne).outData = some (0x11 : BitVec 8) := by decide

/-- The new tail cell receives `inData = 0x3C`, and the other word is kept. -/
example : (gStep sOne true iBoth).mem idx1 = 0x3C := by decide

example : (gStep sOne true iBoth).mem idx0 = 0x11 := by decide

/-! ## (4) Wrapping -/

example : primFifoInv sWrap := by simp [primFifoInv, sWrap]

example : (toRtl sWrap).head = 1 := by decide

example : (toRtl sWrap).count = 1 := by decide

/-- The head word is the high word `0x22`, not `0x11`. -/
example : (gOut sWrap).outData = some (0x22 : BitVec 8) := by decide

/-- A pop at `rptr = 3` wraps the read pointer to 0 and empties the FIFO. -/
example : (gStep sWrap true iPop).rptr = 0 := by decide

example : (toRtl (gStep sWrap true iPop)).count = 0 := by decide

/-- A push at `wptr = 0` wraps the write pointer to 1. -/
example : (gStep sWrap true iPush).wptr = 1 := by decide

/-! ## (5) The invariant is needed -/

example : ¬ primFifoInv sUnder := by simp [primFifoInv, sUnder]

example : ¬ primFifoInv sBad := by simp [primFifoInv, sBad]

/-- At `wptr = 3`, `rptr = 0` the one-step equality is false: the netlist
pushes and decodes the new state as empty (count 0), while `fifoStep` from the
decoded count 1 reaches count 2. -/
example :
    (toRtl (gStep sBad true iPush)).count ≠
      (rtlFifoStep 1 (toRtl sBad) iPush).count := by decide

/-- At `underRst = true` the netlist blocks the write, while the abstract step
would push: the decoded count stays 0 versus 1. -/
example :
    (toRtl (gStep sUnder true iPush)).count ≠
      (rtlFifoStep 1 (toRtl sUnder) iPush).count := by decide

end OpenTitanFifoAudit
