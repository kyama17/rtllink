import RTLLink.Cells
import RTLLink.Protocol.ValidReady

namespace RTLLink.Protocol

open RTLLink.Core

/-- State of a 2-entry registered `valid/ready` skid buffer.
    `main` drives the downstream interface; `skid` absorbs one backpressured beat. -/
structure SkidState (α : Type) where
  main : Option α
  skid : Option α
  deriving Repr, DecidableEq

/-- Input ports sampled at a clock edge. -/
structure SkidInput (α : Type) where
  inValid : Bool
  inData : α
  outReady : Bool
  deriving Repr, DecidableEq

/-- Output ports driven combinationally from registered state (zero combinational feedthrough). -/
structure SkidOutput (α : Type) where
  outValid : Bool
  outData : Option α
  inReady : Bool
  deriving Repr, DecidableEq

namespace SkidState

/-- Reset state: both `main` and `skid` registers are empty. -/
def init {α : Type} : SkidState α :=
  { main := none, skid := none }

def outValid {α : Type} (s : SkidState α) : Bool :=
  s.main.isSome

def inReady {α : Type} (s : SkidState α) : Bool :=
  s.skid.isNone

/-- Logical FIFO contents from oldest (`main`) to newest (`skid`). -/
def queue {α : Type} (s : SkidState α) : List α :=
  s.main.toList ++ s.skid.toList

/-- Structural invariant: `skid` cannot be occupied while `main` is empty. -/
def inv {α : Type} (s : SkidState α) : Prop :=
  s.skid.isSome → s.main.isSome

def out {α : Type} (s : SkidState α) : SkidOutput α :=
  { outValid := s.outValid, outData := s.main, inReady := s.inReady }

end SkidState

/-- Next-state transition function for the registered skid buffer. -/
def skidStep {α : Type} (s : SkidState α) (inp : SkidInput α) : SkidState α :=
  match s.main, s.skid with
  | none, none =>
    if inp.inValid then { main := some inp.inData, skid := none }
    else { main := none, skid := none }
  | some m, none =>
    if inp.outReady then
      if inp.inValid then { main := some inp.inData, skid := none }
      else { main := none, skid := none }
    else
      if inp.inValid then { main := some m, skid := some inp.inData }
      else { main := some m, skid := none }
  | some m, some k =>
    if inp.outReady then { main := some k, skid := none }
    else { main := some m, skid := some k }
  | none, some k =>
    -- Unreachable under `SkidState.inv`; drain `skid` to `main` cleanly.
    { main := some k, skid := none }

/-- Skid buffer packaged as a `SeqCircuit`. -/
def skidCircuit (α : Type) : SeqCircuit (SkidState α) (SkidInput α) (SkidOutput α) where
  init := SkidState.init
  next := skidStep
  out := SkidState.out

/-- Input item accepted on this clock edge (if any), as a 0-or-1 element list. -/
def inStepList {α : Type} (s : SkidState α) (inp : SkidInput α) : List α :=
  if fire inp.inValid s.inReady then [inp.inData] else []

/-- Output item emitted on this clock edge (if any), as a 0-or-1 element list. -/
def outStepList {α : Type} (s : SkidState α) (inp : SkidInput α) : List α :=
  match s.main with
  | some m => if inp.outReady then [m] else []
  | none => []

/-- Cumulative list of all inputs accepted before cycle `t`. -/
def acceptedTrace {α : Type} (inp : Nat → SkidInput α) : Nat → List α
  | 0 => []
  | t + 1 => acceptedTrace inp t ++ inStepList ((skidCircuit α).run inp t) (inp t)

/-- Cumulative list of all outputs emitted before cycle `t`. -/
def emittedTrace {α : Type} (inp : Nat → SkidInput α) : Nat → List α
  | 0 => []
  | t + 1 => emittedTrace inp t ++ outStepList ((skidCircuit α).run inp t) (inp t)

theorem skid_inv_init {α : Type} : (SkidState.init (α := α)).inv := by
  intro h
  simp [SkidState.init] at h

theorem skid_inv_step {α : Type} (s : SkidState α) (inp : SkidInput α) :
    s.inv → (skidStep s inp).inv := by
  intro hinv
  rcases s with ⟨m, k⟩
  cases m with
  | none =>
    cases k with
    | none =>
      cases hvin : inp.inValid <;> simp [skidStep, SkidState.inv, hvin]
    | some k =>
      exfalso
      simp [SkidState.inv] at hinv
  | some m =>
    cases k with
    | none =>
      cases hrout : inp.outReady <;> cases hvin : inp.inValid <;>
        simp [skidStep, SkidState.inv, hrout, hvin]
    | some k =>
      cases hrout : inp.outReady <;> simp [skidStep, SkidState.inv, hrout]

/-- The structural invariant holds for all input streams and all cycles `t`. -/
theorem skid_inv_holds {α : Type} :
    ∀ inp t, ((skidCircuit α).run inp t).inv :=
  (skidCircuit α).invariant_holds SkidState.inv skid_inv_init skid_inv_step

/-- Reset safety: at cycle 0, `outValid` is false and `inReady` is true. -/
theorem skid_reset_safe {α : Type} (inp : Nat → SkidInput α) :
    ResetInactive (fun t => ((skidCircuit α).eval inp t).outValid) ∧
      ((skidCircuit α).eval inp 0).inReady = true := by
  simp [ResetInactive, SeqCircuit.eval, skidCircuit, SkidState.out,
    SkidState.init, SkidState.outValid, SkidState.inReady]

/-- State-level backpressure stability lemma for `skidStep`. -/
theorem skidStep_output_stable {α : Type} (s : SkidState α) (inp : SkidInput α)
    (hval : s.outValid = true) (hnr : inp.outReady = false) :
    (skidStep s inp).outValid = true ∧ (skidStep s inp).main = s.main := by
  rcases s with ⟨m, k⟩
  cases m with
  | none => simp [SkidState.outValid] at hval
  | some m =>
    cases k with
    | none =>
      cases hvin : inp.inValid <;>
        simp [skidStep, SkidState.outValid, hnr, hvin]
    | some k =>
      simp [skidStep, SkidState.outValid, hnr]

/-- AXI/valid-ready compliance: output `valid` and `data` are stable under backpressure. -/
theorem skid_output_stable {α : Type} (inp : Nat → SkidInput α) :
    StableUnderBackpressure
      (fun t => ((skidCircuit α).eval inp t).outValid)
      (fun t => (inp t).outReady)
      (fun t => ((skidCircuit α).eval inp t).outData) := by
  intro t hval hnr
  change ((skidStep ((skidCircuit α).run inp t) (inp t)).outValid = true ∧
      (skidStep ((skidCircuit α).run inp t) (inp t)).main =
        ((skidCircuit α).run inp t).main)
  exact skidStep_output_stable ((skidCircuit α).run inp t) (inp t) hval hnr

/-- Single-cycle conservation law relating emitted output, buffered queue, and accepted input. -/
theorem skid_step_queue_eq {α : Type} (s : SkidState α) (inp : SkidInput α)
    (hinv : s.inv) :
    outStepList s inp ++ (skidStep s inp).queue = s.queue ++ inStepList s inp := by
  rcases s with ⟨m, k⟩
  cases m with
  | none =>
    cases k with
    | none =>
      cases hvin : inp.inValid <;>
        simp [skidStep, outStepList, inStepList, SkidState.queue,
          SkidState.inReady, fire, hvin]
    | some k =>
      exfalso
      simp [SkidState.inv] at hinv
  | some m =>
    cases k with
    | none =>
      cases hrout : inp.outReady <;> cases hvin : inp.inValid <;>
        simp [skidStep, outStepList, inStepList, SkidState.queue,
          SkidState.inReady, fire, hrout, hvin]
    | some k =>
      cases hrout : inp.outReady <;>
        simp [skidStep, outStepList, inStepList, SkidState.queue,
          SkidState.inReady, fire, hrout]

/-- Complete end-to-end data integrity across arbitrary cycle count `t`:
    no data loss, no duplication, and exact FIFO ordering. -/
theorem skid_data_integrity {α : Type} (inp : Nat → SkidInput α) (t : Nat) :
    emittedTrace inp t ++ ((skidCircuit α).run inp t).queue = acceptedTrace inp t := by
  induction t with
  | zero =>
    simp [emittedTrace, acceptedTrace, skidCircuit, SkidState.init, SkidState.queue]
  | succ t ih =>
    simp only [emittedTrace, acceptedTrace, SeqCircuit.run_succ]
    have hinv : ((skidCircuit α).run inp t).inv := skid_inv_holds inp t
    have hstep := skid_step_queue_eq ((skidCircuit α).run inp t) (inp t) hinv
    change emittedTrace inp t ++ outStepList ((skidCircuit α).run inp t) (inp t) ++
        (skidStep ((skidCircuit α).run inp t) (inp t)).queue =
      acceptedTrace inp t ++ inStepList ((skidCircuit α).run inp t) (inp t)
    rw [List.append_assoc, hstep, ← List.append_assoc, ih]

/-- Buffer occupancy never exceeds 2 beats. -/
theorem skid_bounded_occupancy {α : Type} (inp : Nat → SkidInput α) (t : Nat) :
    ((skidCircuit α).run inp t).queue.length ≤ 2 := by
  rcases ((skidCircuit α).run inp t) with ⟨m, k⟩
  cases m <;> cases k <;> simp [SkidState.queue]

/-- State-level lemma: when `skid` is empty and `outReady` is high, `skid` stays empty. -/
theorem skidStep_skid_none {α : Type} (s : SkidState α) (inp : SkidInput α)
    (hskid : s.skid = none) (hr : inp.outReady = true) :
    (skidStep s inp).skid = none := by
  rcases s with ⟨m, k⟩
  simp at hskid
  subst hskid
  cases m with
  | none =>
    cases hvin : inp.inValid <;> simp [skidStep, hvin]
  | some m =>
    cases hvin : inp.inValid <;> simp [skidStep, hr, hvin]

/-- When downstream is always ready, upstream never experiences backpressure (`inReady = true`). -/
theorem skid_zero_bubble_streaming {α : Type} (inp : Nat → SkidInput α)
    (hReady : ∀ t, (inp t).outReady = true) :
    ∀ t, ((skidCircuit α).eval inp t).inReady = true := by
  intro t
  suffices hskid : ((skidCircuit α).run inp t).skid = none by
    change ((skidCircuit α).run inp t).skid.isNone = true
    rw [hskid]
    rfl
  induction t with
  | zero => rfl
  | succ t ih =>
    change (skidStep ((skidCircuit α).run inp t) (inp t)).skid = none
    exact skidStep_skid_none ((skidCircuit α).run inp t) (inp t) ih (hReady t)

end RTLLink.Protocol
