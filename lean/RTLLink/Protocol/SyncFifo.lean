import RTLLink.Cells
import RTLLink.Protocol.ValidReady

namespace RTLLink.Protocol

open RTLLink.Core

/-!
# Parameterized synchronous FIFO

A synchronous first-in/first-out queue of arbitrary positive depth `N + 1` and
arbitrary payload type `α`.  The queue is represented by a `List α` whose head is
the oldest entry; the capacity is `fifoDepth N = N + 1`.

The interface follows the `valid/ready` handshake of `RTLLink.Protocol`:

* `outValid` is high iff the FIFO is non-empty,
* `outData` is the head of the queue,
* `inReady` is high iff there is still room (`occupancy < depth`),
* a beat is accepted iff `inValid && inReady`, and emitted iff `outReady && outValid`.

The main verified properties are:

* `fifo_inv_holds`          — the occupancy never exceeds the depth,
* `fifo_reset_safe`         — reset deasserts `valid` and asserts `ready`,
* `fifo_output_stable`      — AXI-style backpressure stability,
* `fifo_data_integrity`     — no loss, duplication or reordering,
* `fifo_bounded_occupancy`  — the explicit occupancy bound.
-/

/-- Synchronous FIFO depth for a parameter `N`. -/
def fifoDepth (N : Nat) : Nat := N + 1

/-- Input ports sampled at a clock edge. -/
structure FifoInput (α : Type) where
  inValid : Bool
  inData : α
  outReady : Bool
  deriving Repr

/-- Output ports driven from registered state. -/
structure FifoOutput (α : Type) where
  outValid : Bool
  outData : Option α
  inReady : Bool
  deriving Repr

variable {α : Type}

/-- Combinational `inReady`: high iff the FIFO is not full. -/
def fifoInReady (N : Nat) (s : List α) : Bool :=
  decide (s.length < fifoDepth N)

/-- Combinational `outValid`: high iff the FIFO is non-empty. -/
def fifoOutValid (s : List α) : Bool :=
  decide (0 < s.length)

/-- Whether an input beat is accepted on this edge. -/
def fifoPush (N : Nat) (s : List α) (inp : FifoInput α) : Bool :=
  inp.inValid && fifoInReady N s

/-- Whether the head is emitted on this edge. -/
def fifoPop (s : List α) (inp : FifoInput α) : Bool :=
  inp.outReady && fifoOutValid s

/-- Registered next state of the synchronous FIFO. -/
def fifoStep (N : Nat) (s : List α) (inp : FifoInput α) : List α :=
  (if fifoPop s inp then s.tail else s) ++
    (if fifoPush N s inp then [inp.inData] else [])

/-- State-to-output function of the FIFO. -/
def fifoOut (N : Nat) (s : List α) : FifoOutput α where
  outValid := fifoOutValid s
  outData := s.head?
  inReady := fifoInReady N s

/-- The parameterized synchronous FIFO packaged as a `SeqCircuit`. -/
def fifoCircuit (N : Nat) (α : Type) : SeqCircuit (List α) (FifoInput α) (FifoOutput α) where
  init := []
  next := fifoStep N
  out := fifoOut N

@[simp] theorem fifoCircuit_next (N : Nat) (α : Type) :
    (fifoCircuit N α).next = fifoStep N := rfl

/-- Capacity invariant: the queue never holds more than `N + 1` beats. -/
def FifoInv (N : Nat) (s : List α) : Prop :=
  s.length ≤ fifoDepth N

/-! ## Bounded occupancy -/

theorem fifoStep_length_le (N : Nat) (s : List α) (inp : FifoInput α)
    (h : s.length ≤ fifoDepth N) : (fifoStep N s inp).length ≤ fifoDepth N := by
  rcases s with _ | ⟨a, t⟩
  · -- empty queue: at most one beat can be pushed
    have h1 : (fifoStep N ([] : List α) inp).length ≤ 1 := by
      by_cases hpush : fifoPush N ([] : List α) inp = true
      · simp [fifoStep, fifoPop, fifoOutValid, hpush]
      · simp [fifoStep, hpush]
    have hdepth : 1 ≤ fifoDepth N := by unfold fifoDepth; omega
    omega
  · by_cases hpop : fifoPop (a :: t) inp = true
    · by_cases hpush : fifoPush N (a :: t) inp = true
      · have hlt' : inp.inValid = true ∧ (a :: t).length < fifoDepth N := by
          simpa [fifoPush, fifoInReady] using hpush
        have hlt : t.length + 1 < fifoDepth N := by simpa using hlt'.2
        simp [fifoStep, hpop, hpush]
        unfold fifoDepth at hlt ⊢
        omega
      · have hlen : t.length + 1 ≤ fifoDepth N := by simpa using h
        simp [fifoStep, hpop, hpush]
        unfold fifoDepth at hlen ⊢
        omega
    · by_cases hpush : fifoPush N (a :: t) inp = true
      · have hlt' : inp.inValid = true ∧ (a :: t).length < fifoDepth N := by
          simpa [fifoPush, fifoInReady] using hpush
        have hlt : t.length + 1 < fifoDepth N := by simpa using hlt'.2
        simp [fifoStep, hpop, hpush, List.length_cons]
        unfold fifoDepth at hlt ⊢
        omega
      · have hlen : t.length + 1 ≤ fifoDepth N := by simpa using h
        simp [fifoStep, hpop, hpush]
        unfold fifoDepth at hlen ⊢
        omega

theorem fifo_inv_init (N : Nat) : FifoInv N ([] : List α) := by
  unfold FifoInv fifoDepth
  simp

theorem fifo_inv_step (N : Nat) (s : List α) (inp : FifoInput α) :
    FifoInv N s → FifoInv N (fifoStep N s inp) := by
  intro h
  exact fifoStep_length_le N s inp h

/-- The capacity invariant holds at every cycle for every input stream. -/
theorem fifo_inv_holds (N : Nat) (inp : Nat → FifoInput α) (t : Nat) :
    FifoInv N ((fifoCircuit N α).run inp t) :=
  (fifoCircuit N α).invariant_holds (FifoInv N) (fifo_inv_init N) (fifo_inv_step N) inp t

/-! ## Reset safety -/

/-- After reset the FIFO is empty: `outValid = false` and `inReady = true`. -/
theorem fifo_reset_safe (N : Nat) (inp : Nat → FifoInput α) :
    ResetInactive (fun t => ((fifoCircuit N α).eval inp t).outValid) ∧
      ((fifoCircuit N α).eval inp 0).inReady = true := by
  constructor
  · simp [ResetInactive, SeqCircuit.eval, fifoCircuit, fifoOut, fifoOutValid]
  · simp [SeqCircuit.eval, fifoCircuit, fifoOut, fifoInReady, fifoDepth]

/-! ## Backpressure stability -/

/-- State-level stability: a non-empty output register cannot change while the
    downstream is not ready. -/
theorem fifoStep_output_stable (N : Nat) (s : List α) (inp : FifoInput α)
    (hval : fifoOutValid s = true) (hnr : inp.outReady = false) :
    fifoOutValid (fifoStep N s inp) = true ∧
      (fifoStep N s inp).head? = s.head? := by
  rcases s with _ | ⟨a, t⟩
  · simp [fifoOutValid] at hval
  · have hpop : fifoPop (a :: t) inp = false := by simp [fifoPop, hnr]
    by_cases hpush : fifoPush N (a :: t) inp = true
    · simp [fifoStep, hpop, hpush, fifoOutValid]
    · simp [fifoStep, hpop, hpush, fifoOutValid]

/-- AXI/valid-ready compliance: the output `valid`/`data` pair is stable under
    downstream backpressure. -/
theorem fifo_output_stable (N : Nat) (inp : Nat → FifoInput α) :
    StableUnderBackpressure
      (fun t => ((fifoCircuit N α).eval inp t).outValid)
      (fun t => (inp t).outReady)
      (fun t => ((fifoCircuit N α).eval inp t).outData) := by
  intro t hval hnr
  change fifoOutValid (fifoStep N ((fifoCircuit N α).run inp t) (inp t)) = true ∧
      (fifoStep N ((fifoCircuit N α).run inp t) (inp t)).head? =
        ((fifoCircuit N α).run inp t).head?
  exact fifoStep_output_stable N ((fifoCircuit N α).run inp t) (inp t) hval hnr

/-! ## Data integrity -/

/-- Item accepted on this clock edge (0 or 1 element). -/
def fifoInStep (N : Nat) (s : List α) (inp : FifoInput α) : List α :=
  if fifoPush N s inp then [inp.inData] else []

/-- Item emitted on this clock edge (0 or 1 element). -/
def fifoOutStep (s : List α) (inp : FifoInput α) : List α :=
  if fifoPop s inp then s.take 1 else []

/-- Single-cycle conservation law: the emitted beat followed by the new queue
    equals the old queue followed by the accepted beat. -/
theorem fifo_step_queue_eq (N : Nat) (s : List α) (inp : FifoInput α) :
    fifoOutStep s inp ++ fifoStep N s inp = s ++ fifoInStep N s inp := by
  rcases s with _ | ⟨a, t⟩
  · by_cases hpop : fifoPop ([] : List α) inp = true <;>
      simp [fifoOutStep, fifoStep, fifoInStep, hpop]
  · by_cases hpop : fifoPop (a :: t) inp = true
    · have htake : (a :: t).take 1 = [a] := rfl
      simp [fifoOutStep, fifoStep, fifoInStep, hpop, htake]
    · simp [fifoOutStep, fifoStep, fifoInStep, hpop]

/-- Cumulative list of accepted inputs before cycle `t`. -/
def fifoAcceptedTrace (N : Nat) (inp : Nat → FifoInput α) : Nat → List α
  | 0 => []
  | t + 1 =>
    fifoAcceptedTrace N inp t ++
      fifoInStep N ((fifoCircuit N α).run inp t) (inp t)

/-- Cumulative list of emitted outputs before cycle `t`. -/
def fifoEmittedTrace (N : Nat) (inp : Nat → FifoInput α) : Nat → List α
  | 0 => []
  | t + 1 =>
    fifoEmittedTrace N inp t ++
      fifoOutStep ((fifoCircuit N α).run inp t) (inp t)

/-- End-to-end data integrity: everything emitted so far followed by the current
    queue is exactly the sequence of accepted beats (no loss, no duplication,
    exact FIFO ordering). -/
theorem fifo_data_integrity (N : Nat) (inp : Nat → FifoInput α) (t : Nat) :
    fifoEmittedTrace N inp t ++ ((fifoCircuit N α).run inp t) =
      fifoAcceptedTrace N inp t := by
  induction t with
  | zero =>
    simp [fifoEmittedTrace, fifoAcceptedTrace, fifoCircuit]
  | succ t ih =>
    simp only [fifoEmittedTrace, fifoAcceptedTrace, SeqCircuit.run_succ, fifoCircuit_next]
    rw [List.append_assoc, fifo_step_queue_eq, ← List.append_assoc, ih]

/-- The FIFO occupancy is bounded by its depth at every cycle. -/
theorem fifo_bounded_occupancy (N : Nat) (inp : Nat → FifoInput α) (t : Nat) :
    ((fifoCircuit N α).run inp t).length ≤ fifoDepth N :=
  fifo_inv_holds N inp t

/-- Read-only view: `outValid` is high exactly when the queue is non-empty. -/
theorem fifo_outValid_iff (N : Nat) (s : List α) :
    (fifoOut N s).outValid = true ↔ 0 < s.length := by
  simp [fifoOut, fifoOutValid]

end RTLLink.Protocol
