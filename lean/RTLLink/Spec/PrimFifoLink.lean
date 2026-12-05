import RTLLink.Spec.Gen.PrimFifoD2
import RTLLink.Spec.RtlSyncFifo
import Mathlib.Data.BitVec
import Mathlib.Tactic.FinCases

/-!
# External-RTL link: adapted OpenTitan `prim_fifo_sync` → `Protocol.SyncFifo`

Link half of task `opentitan-fifo` (issue #46).  The generated model lives in
`RTLLink/Spec/Gen/PrimFifoD2.lean`, emitted by
`scripts/yosys_to_lean.py --prim-fifo-d2` from the checked-in Yosys **0.71**
JSON (`research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json`, SHA-256
`7be1fd1f…`) of the **adapted** OpenTitan source at commit
`d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` (`Depth = 2`, `Width = 8`,
`Pass = 0`, `Secure = 0`, `NeverClears = 0`).  The adaptation is exactly the
checked-in storage-flattening patch and the `prim_util_pkg` `vbits` shim; see
`external/opentitan/`.

The theorems below prove in the kernel that, under the reachability invariant
`primFifoInv`, the decoded generated transition system is the independently
hand-written shallow model `Spec/RtlSyncFifo.lean` at `N = 1` and
`α = BitVec 8`:

* `primFifo_one_step` -- `toRtl (gStep s true i) = rtlFifoStep 1 (toRtl s) i`;
* `primFifo_abs_step` -- the same step commutes with the abstraction into
  `fifoStep`;
* `primFifo_reset` / `primFifo_warmup` / `primFifo_init` / `primFifo_out`;
* `primFifo_run` / `primFifo_trace` -- the trajectory from `gPost` abstracts to
  the `fifoCircuit 1 (BitVec 8)` trajectory;
* the `Protocol.SyncFifo` interface properties transfer.

`primFifoInv` is not the whole 32-state control space: `underRst = true` blocks
the netlist handshakes but not `fifoStep`, and `wptr = rptr + 3 (mod 4)` is a
representable but unreachable pointer pair where the decoded occupancy
disagrees.  The proof is an invariant-relative table (12 reachable pointer
pairs times 4 input bit pairs) with symbolic memory and payload; `decide` over
the 2^21 states is neither feasible nor correct (the statement is false on the
invalid pointer pairs).

Non-claims: the claim is about the **adapted** netlist, not a byte-identical
upstream compile; `Pass = 1`, `Secure = 1`, `NeverClears = 1`, `clr_i = 1`,
symbolic `Depth`/`Width`, the first `under_rst` cycle and the raw
`full_o`/`depth_o`/`err_o` outputs are out of scope; Yosys 0.71 and its JSON
serialisation are part of the trusted base; the emitter's recognition rules
(P1-P9) are trusted; there is no synthesis or timing claim; the memory is held
on reset by convention because the `$dff` storage carries no reset; and the
abstract FIFO theorems are not new.
-/

set_option autoImplicit false

namespace RTLLink.Spec.PrimFifoLink

open RTLLink.Protocol
open RTLLink.Spec.Gen.PrimFifoD2

/-- Generated clock-edge transition, with the explicit `rst_n` argument. -/
abbrev gStep (s : GState) (rst_n : Bool) (i : FifoInput (BitVec 8)) : GState :=
  Gen.PrimFifoD2.step s rst_n i

/-- Generated combinational output. -/
abbrev gOut (s : GState) : FifoOutput (BitVec 8) :=
  Gen.PrimFifoD2.out s

/-- Post-warm-up state: pointers cleared, `under_rst` deasserted, zero memory
(the `init` convention). -/
def gPost : GState :=
  { wptr := 0, rptr := 0, underRst := false, mem := fun _ => 0 }

/-- Trajectory from `gPost`, reset deasserted on every step. -/
def gRun (inp : Nat → FifoInput (BitVec 8)) : Nat → GState
  | 0 => gPost
  | t + 1 => gStep (gRun inp t) true (inp t)

/-- Decode into the hand model: the physical index is the low bit of the wrap
pointer and the occupancy is the frozen if-chain. -/
def toRtl (s : GState) : RtlFifoState (BitVec 8) 1 where
  head := s.rptr.toNat % 2
  tail := s.wptr.toNat % 2
  count := if s.wptr = s.rptr then 0
           else if s.wptr = s.rptr + 2 then 2
           else 1
  mem := s.mem

end RTLLink.Spec.PrimFifoLink

namespace RTLLink.Spec

open RTLLink.Protocol
open RTLLink.Spec.Gen.PrimFifoD2

-- The F3a FIFO link owns `toRtl`, `gStep`, `gOut` and `gRun` in
-- `RTLLink.Spec`; the local notations keep the contracted statement text
-- and point at the external-link helpers above.
local notation "toRtl" => RTLLink.Spec.PrimFifoLink.toRtl
local notation "gStep" => RTLLink.Spec.PrimFifoLink.gStep
local notation "gOut" => RTLLink.Spec.PrimFifoLink.gOut
local notation "gPost" => RTLLink.Spec.PrimFifoLink.gPost
local notation "gRun" => RTLLink.Spec.PrimFifoLink.gRun

/-- Reachability invariant: reset already deasserted and a real pointer pair
(`wptr = rptr`, `rptr + 1` or `rptr + 2` modulo 4). -/
def primFifoInv (s : GState) : Prop :=
  s.underRst = false ∧
    (s.wptr = s.rptr ∨ s.wptr = s.rptr + 1 ∨ s.wptr = s.rptr + 2)

/-! ## Translation equalities -/

/-- **Headline: one-step translation equality under the invariant.** -/
theorem primFifo_one_step (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    toRtl (gStep s true i) = rtlFifoStep 1 (toRtl s) i := by
  obtain ⟨hw, hr, hu, hm⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  obtain ⟨hunder, hcase⟩ := h
  obtain ⟨vw⟩ := hw
  obtain ⟨vr⟩ := hr
  fin_cases vw <;> fin_cases vr <;>
    simp_all [Gen.PrimFifoD2.step, RTLLink.Spec.PrimFifoLink.toRtl,
      rtlFifoStep, rtlFifoPush, rtlFifoPop, rtlFifoWrap, fifoDepth] <;>
    cases iv <;> cases ory <;> simp_all <;> rfl

/-- `primFifoInv` implies the four-clause `rtlFifoInv` of the hand model. -/
theorem Inv_toRtlInv (s : GState) (h : primFifoInv s) :
    rtlFifoInv 1 (toRtl s) := by
  obtain ⟨hunder, hcase⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlt := Nat.mod_lt s.rptr.toNat (by decide : 0 < 2)
    simp [RTLLink.Spec.PrimFifoLink.toRtl, fifoDepth]
    omega
  · have hlt := Nat.mod_lt s.wptr.toNat (by decide : 0 < 2)
    simp [RTLLink.Spec.PrimFifoLink.toRtl, fifoDepth]
    omega
  · simp only [RTLLink.Spec.PrimFifoLink.toRtl]
    split
    · simp [fifoDepth]
    · split <;> simp [fifoDepth]
  · simp only [RTLLink.Spec.PrimFifoLink.toRtl]
    rcases hcase with h | h | h
    · simp [h, fifoDepth]
    · simp [h, fifoDepth, Nat.add_mod]
    · simp [h, fifoDepth, Nat.add_mod]

/-- **Abstract one-step:** the decoded generated step is `fifoStep 1`. -/
theorem primFifo_abs_step (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    rtlFifoAbs 1 (toRtl (gStep s true i)) =
      fifoStep 1 (rtlFifoAbs 1 (toRtl s)) i := by
  rw [primFifo_one_step s i h]
  exact rtlFifo_one_step 1 (toRtl s) i (Inv_toRtlInv s h)

/-- The invariant holds at `gPost`. -/
theorem primFifoInv_post : primFifoInv gPost := by
  simp [primFifoInv, RTLLink.Spec.PrimFifoLink.gPost]

/-- The invariant is preserved by every reset-deasserted step. -/
theorem primFifoInv_step (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) : primFifoInv (gStep s true i) := by
  obtain ⟨hw, hr, hu, hm⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  obtain ⟨hunder, hcase⟩ := h
  obtain ⟨vw⟩ := hw
  obtain ⟨vr⟩ := hr
  fin_cases vw <;> fin_cases vr <;>
    simp_all [Gen.PrimFifoD2.step, primFifoInv] <;>
    cases iv <;> cases ory <;> simp_all

/-- The invariant holds along the generated trajectory. -/
theorem primFifoInv_run (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    primFifoInv (gRun inp t) := by
  induction t with
  | zero => exact primFifoInv_post
  | succ t ih => exact primFifoInv_step _ _ ih

/-- **Reset:** with `rst_n` low the generated step clears the control bits and
**holds** the memory (the `$dff` storage carries no reset). -/
theorem primFifo_reset (s : GState) (i : FifoInput (BitVec 8)) :
    gStep s false i = { wptr := 0, rptr := 0, underRst := true, mem := s.mem } :=
  rfl

/-- **Warm-up:** the first reset-deasserted clock clears `under_rst` and
performs no handshake. -/
theorem primFifo_warmup (s : GState) (i : FifoInput (BitVec 8)) :
    gStep { wptr := 0, rptr := 0, underRst := true, mem := s.mem } true i =
      { wptr := 0, rptr := 0, underRst := false, mem := s.mem } := by
  simp [Gen.PrimFifoD2.step]

/-- **Init:** the post-warm-up state decodes to the hand model's reset state. -/
theorem primFifo_init : toRtl gPost = rtlFifoInit (α := BitVec 8) 1 :=
  rfl

/-- **Output:** the generated combinational output is the hand model's. -/
theorem primFifo_out (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    gOut s = rtlFifoOut 1 (toRtl s) i := by
  obtain ⟨hw, hr, hu, hm⟩ := s
  obtain ⟨hunder, hcase⟩ := h
  obtain ⟨vw⟩ := hw
  obtain ⟨vr⟩ := hr
  fin_cases vw <;> fin_cases vr <;>
    simp_all [Gen.PrimFifoD2.out, RTLLink.Spec.PrimFifoLink.toRtl, rtlFifoOut, fifoDepth]

/-- **Trajectory:** the decoded generated run is the hand-model run. -/
theorem primFifo_run (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    toRtl (gRun inp t) = rtlFifoRun 1 inp t := by
  induction t with
  | zero => simp [RTLLink.Spec.PrimFifoLink.gRun, rtlFifoRun, rtlFifoCircuit, Rtl.run_zero, primFifo_init]
  | succ t ih =>
    show toRtl (gStep (gRun inp t) true (inp t)) = rtlFifoRun 1 inp (t + 1)
    rw [primFifo_one_step _ _ (primFifoInv_run inp t), ih]
    rfl

/-- **Trace:** the abstraction of the generated trajectory is the abstract
`fifoCircuit` trajectory.  Only the run from `gPost` is claimed. -/
theorem primFifo_trace (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    rtlFifoAbs 1 (toRtl (gRun inp t)) = (fifoCircuit 1 (BitVec 8)).run inp t := by
  rw [primFifo_run]
  exact rtlFifo_trace (α := BitVec 8) 1 inp t

/-! ## Transfer of the `Protocol.SyncFifo` interface theorems -/

/-- **Reachability invariant, generated side.** -/
theorem primFifo_inv (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    rtlFifoInv 1 (toRtl (gRun inp t)) := by
  rw [primFifo_run]
  exact rtlFifo_inv_holds 1 inp t

/-- **Output transfer.**  The generated output at cycle `t` is the abstract
output of the abstract trajectory. -/
theorem primFifo_output (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    gOut (gRun inp t) = (fifoCircuit 1 (BitVec 8)).eval inp t := by
  rw [primFifo_out (gRun inp t) (inp t) (primFifoInv_run inp t), primFifo_run]
  exact rtlFifo_obs_eq 1 inp t

/-- **Accepted-step list, generated side.** -/
theorem primFifo_inStep_eq (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    rtlFifoInStep 1 (toRtl (gRun inp t)) (inp t) =
      fifoInStep 1 (rtlFifoAbs 1 (toRtl (gRun inp t))) (inp t) :=
  rtlFifoInStep_eq 1 _ _

/-- **Emitted-step list, generated side.** -/
theorem primFifo_outStep_eq (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    rtlFifoOutStep 1 (toRtl (gRun inp t)) (inp t) =
      fifoOutStep (rtlFifoAbs 1 (toRtl (gRun inp t))) (inp t) :=
  rtlFifoOutStep_eq 1 _ _

/-- **Single-cycle conservation, generated side.** -/
theorem primFifo_step_queue_eq (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    rtlFifoOutStep 1 (toRtl s) i ++ rtlFifoAbs 1 (toRtl (gStep s true i)) =
      rtlFifoAbs 1 (toRtl s) ++ rtlFifoInStep 1 (toRtl s) i := by
  rw [primFifo_one_step s i h]
  exact rtlFifo_step_queue_eq 1 (toRtl s) i (Inv_toRtlInv s h)

/-- **Data integrity, generated side.**  Everything emitted so far followed by
the abstract queue is exactly the sequence of accepted beats. -/
theorem primFifo_data_integrity (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    rtlFifoEmittedTrace 1 inp t ++ rtlFifoAbs 1 (toRtl (gRun inp t)) =
      rtlFifoAcceptedTrace 1 inp t := by
  rw [primFifo_run]
  exact rtlFifo_data_integrity 1 inp t

/-- **Bounded occupancy, generated side.**  The abstract queue of the generated
trajectory never holds more than `DEPTH = 2` beats. -/
theorem primFifo_bounded_occupancy (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    (rtlFifoAbs 1 (toRtl (gRun inp t))).length ≤ fifoDepth 1 := by
  rw [primFifo_run]
  exact rtlFifo_bounded_occupancy 1 inp t

/-- **Backpressure stability, generated side.** -/
theorem primFifo_output_stable (inp : Nat → FifoInput (BitVec 8)) (t : Nat)
    (hval : (gOut (gRun inp t)).outValid = true)
    (hnr : (inp t).outReady = false) :
    (gOut (gRun inp (t + 1))).outValid = true ∧
      (gOut (gRun inp (t + 1))).outData = (gOut (gRun inp t)).outData := by
  have hinv := primFifoInv_run inp t
  have hval' : (rtlFifoOut 1 (toRtl (gRun inp t)) (inp t)).outValid = true := by
    rw [← primFifo_out (gRun inp t) (inp t) hinv]
    exact hval
  have h := rtlFifoStep_output_stable 1 (toRtl (gRun inp t)) (inp t)
    (Inv_toRtlInv _ hinv) hval' hnr
  have hout1 : gOut (gRun inp (t + 1)) =
      rtlFifoOut 1 (rtlFifoStep 1 (toRtl (gRun inp t)) (inp t)) (inp t) := by
    rw [show gRun inp (t + 1) = gStep (gRun inp t) true (inp t) from rfl]
    rw [primFifo_out _ _ (primFifoInv_step _ _ hinv),
      primFifo_one_step _ _ hinv]
  have hout0 : gOut (gRun inp t) =
      rtlFifoOut 1 (toRtl (gRun inp t)) (inp t) :=
    primFifo_out _ _ hinv
  rw [hout1, hout0]
  exact h

end RTLLink.Spec
