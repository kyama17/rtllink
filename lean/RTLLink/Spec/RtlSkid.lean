import RTLLink.Protocol.SkidBuffer

/-!
# RTL link pilot: `rtl/skid_buffer.sv` → `Protocol.SkidBuffer`

This module is the first instance of the RTL-link template described in
`docs/rtl_link_plan.md`: a shallow, one-clock semantics of the reference RTL,
an abstraction map `abs` into the abstract `SkidState`, a one-step simulation
theorem, the trace theorem obtained by induction, and the transfer of the
abstract invariant and output function to the RTL.

The RTL (`rtl/skid_buffer.sv`) has two valid/data register pairs, `main` and
`skid`, and the combinational outputs

* `out_valid = main_valid_q`, `out_data = main_data_q`, `in_ready = !skid_valid_q`.

The data registers are reset to zero; the abstract model stores `Option α`, so
the `abs` map discards the data register whenever the valid bit is low.  The
unreachable RTL state `main_valid = 0, skid_valid = 1` is handled by the RTL
`default` branch (move `skid` to `main`), which matches the corresponding
unreachable branch of `skidStep`, so the one-step theorem holds for *all* RTL
states, not only reachable ones.

Scope: one clock, two-state values, no X/Z, no delays.  The theorem is about the
shallow model of the RTL source, not about synthesis.
-/

set_option autoImplicit false

namespace RTLLink.Spec

open RTLLink.Protocol
open RTLLink.Core

variable {α : Type}

/-- Registers of `rtl/skid_buffer.sv`: two valid/data pairs. -/
structure RtlSkidState (α : Type) where
  mainValid : Bool
  mainData : α
  skidValid : Bool
  skidData : α
  deriving Repr

/-- Reset state: both valid bits low and data registers cleared. -/
def rtlSkidInit [Inhabited α] : RtlSkidState α where
  mainValid := false
  mainData := default
  skidValid := false
  skidData := default

/-- The clock-edge transition of `rtl/skid_buffer.sv` (reset deasserted). -/
def rtlSkidStep [Inhabited α] (s : RtlSkidState α) (i : SkidInput α) :
    RtlSkidState α :=
  if !s.mainValid && !s.skidValid then
    if i.inValid then { s with mainValid := true, mainData := i.inData } else s
  else if s.mainValid && !s.skidValid then
    if i.outReady then
      if i.inValid then { s with mainValid := true, mainData := i.inData }
      else { s with mainValid := false }
    else if i.inValid then
      { s with skidValid := true, skidData := i.inData }
    else s
  else if s.mainValid && s.skidValid then
    if i.outReady then
      { s with mainValid := true, mainData := s.skidData, skidValid := false }
    else s
  else
    -- Unreachable under the RTL invariant; the RTL `default` branch moves
    -- `skid` into `main` and clears `skid`.
    { s with mainValid := true, mainData := s.skidData, skidValid := false }

/-- Abstraction: valid bits determine the optional queue entries; the data
registers are ignored when the corresponding valid bit is low. -/
def rtlSkidAbs (s : RtlSkidState α) : SkidState α where
  main := if s.mainValid then some s.mainData else none
  skid := if s.skidValid then some s.skidData else none

/-- Combinational outputs of the RTL. -/
def rtlSkidOut (s : RtlSkidState α) : SkidOutput α where
  outValid := s.mainValid
  outData := if s.mainValid then some s.mainData else none
  inReady := !s.skidValid

/-- **One-step simulation.**  The RTL transition commutes with the abstraction
map, for every RTL state and every input. -/
theorem rtlSkid_one_step [Inhabited α] (s : RtlSkidState α) (i : SkidInput α) :
    rtlSkidAbs (rtlSkidStep s i) = skidStep (rtlSkidAbs s) i := by
  rcases s with ⟨mv, md, sv, sd⟩
  cases mv <;> cases sv <;> cases hv : i.inValid <;> cases hr : i.outReady <;>
    simp [rtlSkidStep, rtlSkidAbs, skidStep, hv, hr]

/-- The RTL outputs commute with the abstraction map. -/
theorem rtlSkid_out_eq (s : RtlSkidState α) :
    rtlSkidOut s = SkidState.out (rtlSkidAbs s) := by
  rcases s with ⟨mv, md, sv, sd⟩
  cases mv <;> cases sv <;> simp [rtlSkidOut, rtlSkidAbs, SkidState.out,
    SkidState.outValid, SkidState.inReady]

/-- Trace of the RTL under an input stream (reset already applied). -/
def rtlSkidRun [Inhabited α] (inp : Nat → SkidInput α) : Nat → RtlSkidState α
  | 0 => rtlSkidInit
  | t + 1 => rtlSkidStep (rtlSkidRun inp t) (inp t)

/-- Reset preserves the abstraction. -/
theorem rtlSkidAbs_init [Inhabited α] :
    rtlSkidAbs (rtlSkidInit (α := α)) = SkidState.init := by
  simp [rtlSkidInit, rtlSkidAbs, SkidState.init]

/-- **Trace equivalence.**  The abstract trajectory is the abstraction of the
RTL trajectory, for every cycle and every input stream. -/
theorem rtlSkid_trace [Inhabited α] (inp : Nat → SkidInput α) :
    ∀ t, rtlSkidAbs (rtlSkidRun inp t) = (skidCircuit α).run inp t := by
  intro t
  induction t with
  | zero => simpa [rtlSkidRun, skidCircuit] using rtlSkidAbs_init (α := α)
  | succ t ih =>
      simp [rtlSkidRun, SeqCircuit.run, skidCircuit, ih, rtlSkid_one_step]

/-- **Property transfer.**  The abstract structural invariant holds on the RTL
trajectory. -/
theorem rtlSkid_inv [Inhabited α] (inp : Nat → SkidInput α) (t : Nat) :
    (rtlSkidAbs (rtlSkidRun inp t)).inv := by
  rw [rtlSkid_trace]
  exact skid_inv_holds inp t

/-- **One-cycle latency (abstract).**  If the buffer is empty at cycle `t` and
the input is valid, the accepted beat is presented at cycle `t + 1`. -/
theorem skid_latency_one {α : Type} (inp : Nat → SkidInput α) (t : Nat)
    (hempty : (skidCircuit α).run inp t = SkidState.init)
    (hvalid : (inp t).inValid = true) :
    (skidCircuit α).eval inp (t + 1) =
      { outValid := true, outData := some (inp t).inData, inReady := true } := by
  have hstep : (skidCircuit α).run inp (t + 1) =
      { main := some (inp t).inData, skid := none } := by
    rw [SeqCircuit.run_succ, hempty]
    simp [skidCircuit, skidStep, SkidState.init, hvalid]
  rw [SeqCircuit.eval, hstep]
  simp [skidCircuit, SkidState.out, SkidState.outValid, SkidState.inReady]

/-- **Output transfer.**  The RTL output at cycle `t` equals the abstract
output of the abstract trajectory. -/
theorem rtlSkid_output [Inhabited α] (inp : Nat → SkidInput α) (t : Nat) :
    rtlSkidOut (rtlSkidRun inp t) =
      (skidCircuit α).eval inp t := by
  rw [SeqCircuit.eval, rtlSkid_out_eq, rtlSkid_trace]
  rfl

/-- **One-cycle latency (RTL).**  The RTL output at `t + 1` is the beat accepted
at `t`, whenever the abstract state at `t` is empty. -/
theorem rtlSkid_latency_one [Inhabited α] (inp : Nat → SkidInput α) (t : Nat)
    (hempty : rtlSkidAbs (rtlSkidRun inp t) = SkidState.init)
    (hvalid : (inp t).inValid = true) :
    rtlSkidOut (rtlSkidRun inp (t + 1)) =
      { outValid := true, outData := some (inp t).inData, inReady := true } := by
  rw [rtlSkid_output]
  apply skid_latency_one inp t _ hvalid
  rwa [rtlSkid_trace] at hempty


/-! ## M3: property transfer (stability, data integrity, occupancy) -/

/-- RTL-level accepted input on a cycle, read directly from the valid bits. -/
def rtlInStepList (s : RtlSkidState α) (i : SkidInput α) : List α :=
  if fire i.inValid (!s.skidValid) then [i.inData] else []

/-- RTL-level emitted output on a cycle, read directly from the main register. -/
def rtlOutStepList (s : RtlSkidState α) (i : SkidInput α) : List α :=
  if s.mainValid && i.outReady then [s.mainData] else []

theorem rtlInStepList_eq (s : RtlSkidState α) (i : SkidInput α) :
    rtlInStepList s i = inStepList (rtlSkidAbs s) i := by
  rcases s with ⟨mv, md, sv, sd⟩
  cases sv <;> simp [rtlInStepList, inStepList, rtlSkidAbs, SkidState.inReady, fire]

theorem rtlOutStepList_eq (s : RtlSkidState α) (i : SkidInput α) :
    rtlOutStepList s i = outStepList (rtlSkidAbs s) i := by
  rcases s with ⟨mv, md, sv, sd⟩
  cases mv <;> cases hr : i.outReady <;>
    simp [rtlOutStepList, outStepList, rtlSkidAbs, hr]

/-- Cumulative accepted inputs of the RTL. -/
def rtlAcceptedTrace [Inhabited α] (inp : Nat → SkidInput α) : Nat → List α
  | 0 => []
  | t + 1 => rtlAcceptedTrace inp t ++ rtlInStepList (rtlSkidRun inp t) (inp t)

/-- Cumulative emitted outputs of the RTL. -/
def rtlEmittedTrace [Inhabited α] (inp : Nat → SkidInput α) : Nat → List α
  | 0 => []
  | t + 1 => rtlEmittedTrace inp t ++ rtlOutStepList (rtlSkidRun inp t) (inp t)

theorem rtlAcceptedTrace_eq [Inhabited α] (inp : Nat → SkidInput α) :
    ∀ t, rtlAcceptedTrace inp t = acceptedTrace inp t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
      simp [rtlAcceptedTrace, acceptedTrace, ih, rtlInStepList_eq, rtlSkid_trace]

theorem rtlEmittedTrace_eq [Inhabited α] (inp : Nat → SkidInput α) :
    ∀ t, rtlEmittedTrace inp t = emittedTrace inp t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
      simp [rtlEmittedTrace, emittedTrace, ih, rtlOutStepList_eq, rtlSkid_trace]

/-- **Backpressure stability (RTL).**  The RTL output valid and data are stable
while the downstream is not ready. -/
theorem rtlSkid_output_stable [Inhabited α] (inp : Nat → SkidInput α) (t : Nat)
    (hval : (rtlSkidOut (rtlSkidRun inp t)).outValid = true)
    (hnr : (inp t).outReady = false) :
    (rtlSkidOut (rtlSkidRun inp (t + 1))).outValid = true ∧
      (rtlSkidOut (rtlSkidRun inp (t + 1))).outData =
        (rtlSkidOut (rtlSkidRun inp t)).outData := by
  have hval' : ((skidCircuit α).eval inp t).outValid = true := by
    rwa [rtlSkid_output inp t] at hval
  have h := skid_output_stable inp t hval' hnr
  rw [rtlSkid_output inp (t + 1), rtlSkid_output inp t]
  exact h

/-- **Data integrity (RTL).**  Emitted beats are a prefix of accepted beats, with
the buffered queue in between. -/
theorem rtlSkid_data_integrity [Inhabited α] (inp : Nat → SkidInput α) (t : Nat) :
    rtlEmittedTrace inp t ++ (rtlSkidAbs (rtlSkidRun inp t)).queue =
      rtlAcceptedTrace inp t := by
  rw [rtlEmittedTrace_eq, rtlAcceptedTrace_eq, rtlSkid_trace]
  exact skid_data_integrity inp t

/-- **Bounded occupancy (RTL).**  The abstract queue of the RTL trajectory never
holds more than two beats. -/
theorem rtlSkid_bounded_occupancy [Inhabited α] (inp : Nat → SkidInput α) (t : Nat) :
    (rtlSkidAbs (rtlSkidRun inp t)).queue.length ≤ 2 := by
  rw [rtlSkid_trace]
  exact skid_bounded_occupancy inp t

end RTLLink.Spec

