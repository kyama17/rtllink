import RTLLink.XFreeRefinement
import RTLLink.XOptimismCheck

/-!
# A stateful X-taint detector over the four-state skid input (issue #53)

Paper 8's two X modules (`XFreeRefinement`, `XOptimismCheck`) prove a
1-bit, data-only, **expression-layer** X-optimism checker: `taint_sound`
licenses an expression under an X-free environment, and `taint_conservative`
witnesses that the checker is incomplete.  Neither module carries a register
across cycles, models a reset-uninitialised boundary, or states an X-optimism
fact at a control mux.

This module adds a small **stateful detector** on top of the frozen value
layer.  A one-bit state `XState` holds a four-valued register `reg`, a local
reset-uninitialised flag `underRst` (vocabulary borrowed from OpenTitan's
`prim_fifo_sync`, *not* imported from `PrimFifoD2` / `YosysPrimFifo`), and an
optimism marker `muxX` recording an X/Z mux select.  `xStep` makes `.x`
absorbing, `xRun` lifts that to any number of cycles, `xReset` sets the
uninitialised register, and `xDet` maps uncertainty to the top element of the
existing four-point domain `Dom`.  The mux reuses the frozen `mux4` and
`muxA`: a concrete `mux4 .x .one .one = .one` is X-free even though the
detector conservatively reports `.top`.

Everything here is additive: no signature in the two imported modules is
weakened, no `Rtl`/`Yosys` module is imported, and there is no new Verilog
semantics (no Z strength, no multiple drivers, no delay, no scheduling).
Classification: `REFORMALIZATION` — a kernel-checked library artifact.
-/

set_option autoImplicit false

namespace RTLLink.Spec

open RTLLink.Protocol
open RTLLink.Core

/-! ## State and transition -/

/-- A one-bit four-valued state: a register bit, a local reset-uninitialized
flag, and a marker recording that the last mux select was X/Z. -/
structure XState where
  reg : FourState
  underRst : Bool
  muxX : Bool
  deriving DecidableEq, Repr

/-- One clock edge.  Once `reg` is `.x` it is held (sticky until an explicit
clear through a known input): the detector sees the history, not just the
sampled data.  A step also deasserts the local reset flag and clears the mux
marker. -/
def xStep (s : XState) (i : SkidInput4) : XState :=
  { reg := if s.reg = .x then .x else i.inData
    underRst := false
    muxX := false }

/-- The trajectory from a fully known initial state (`reg = .zero`, both flags
false).  Cycle `t + 1` steps `xRun inp t` with the input sampled at `t`. -/
def xRun (inp : Nat → SkidInput4) : Nat → XState
  | 0 => { reg := .zero, underRst := false, muxX := false }
  | n + 1 => xStep (xRun inp n) (inp n)

/-- Reset makes the register uninitialized (`.x`) and asserts the local reset
flag; the mux marker is cleared. -/
def xReset (s : XState) : XState :=
  { reg := .x
    underRst := true
    muxX := false }

/-! ## The detector -/

/-- The detector maps a state to the existing four-point domain `Dom`.  Any
uncertainty marker (`underRst` or `muxX`) maps to `.top`; a known register maps
to its exact constant; `.x`/`.z` map to `.top`.  It is deliberately
conservative, never optimistic. -/
def xDet (s : XState) : Dom :=
  if s.underRst || s.muxX then .top else
  match s.reg with
  | .zero => .cst false
  | .one => .cst true
  | .x | .z => .top

/-- A control mux selects the register with the frozen `mux4` table, joins the
two reset flags by `&&`, and marks the state optimistic exactly when the select
is `.x` or `.z`. -/
def xMux (c : FourState) (t f : XState) : XState :=
  { reg := mux4 c t.reg f.reg
    underRst := t.underRst && f.underRst
    muxX := c = .x || c = .z }

/-! ## Leaf lemma: one-step X hold -/

/-- **First lemma.**  A register holding `.x` stays `.x` across one step, for
every sampled input.  This is the stateful content that the expression-layer
checker does not have. -/
theorem xHold_step (s : XState) (i : SkidInput4) (h : s.reg = .x) :
    (xStep s i).reg = .x := by
  simp [xStep, h]

/-! ## Multi-cycle hold (sequential invariant) -/

/-- Lifting the one-step hold to the trajectory: if the register is `.x` at
cycle `t`, it is still `.x` at `t + 1`. -/
theorem xRun_hold (inp : Nat → SkidInput4) (t : Nat)
    (h : (xRun inp t).reg = .x) : (xRun inp (t + 1)).reg = .x := by
  simp [xRun, xStep, h]

/-- Any number of cycles later the register is still `.x`: induction on `k`
using `xRun_hold`.  This is the multi-cycle headline, not an expression-table
fact. -/
theorem xSticky_until_clear (inp : Nat → SkidInput4) (t k : Nat)
    (h : (xRun inp t).reg = .x) : (xRun inp (t + k)).reg = .x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have hs : (xRun inp ((t + k) + 1)).reg = .x := xRun_hold inp (t + k) ih
      change (xRun inp ((t + k) + 1)).reg = .x
      exact hs

/-! ## Reset-uninitialized boundary -/

/-- Reset writes `.x` into the register and asserts the local reset flag. -/
theorem xReset_reg_is_x (s : XState) :
    (xReset s).reg = .x ∧ (xReset s).underRst = true := by
  simp [xReset]

/-- The first step after reset deasserts the local reset flag. -/
theorem xStep_clear (s : XState) (i : SkidInput4) :
    (xStep (xReset s) i).underRst = false := by
  simp [xStep]

/-- The exact X-optimism boundary: while `underRst` is true the detector's
`.top` verdict is the justified conservative verdict, and one step deasserts
the flag, after which the existing `taint_sound` may be applied. -/
theorem xRst_x_optimism (s : XState) (i : SkidInput4) (h : s.underRst = true) :
    xDet s = .top ∧ (xStep s i).underRst = false := by
  constructor <;> simp [xDet, xStep, h]

/-! ## Detector soundness (finite four-valued check) -/

/-- At every concrete four-valued state the detector over-approximates the
register: `Dom.gamma (xDet s) s.reg` always holds. -/
theorem xDet_sound (s : XState) : Dom.gamma (xDet s) s.reg := by
  rcases s with ⟨reg, underRst, muxX⟩
  cases reg <;> cases underRst <;> cases muxX <;>
    simp [xDet, Dom.gamma, ofBool]

/-! ## Control-mux soundness and the false-positive witness -/

/-- State-level control-mux soundness: after an X/Z select the detector returns
`.top`; otherwise it is sound on the register selected by `mux4`.  This is a
finite case split over the four-valued select and branch registers and the two
reset flags (the mux marker is false for known selects, so `muxX` of the two
branches is irrelevant here). -/
theorem xMux_sound (c : FourState) (t f : XState) :
    Dom.gamma (xDet (xMux c t f)) (mux4 c t.reg f.reg) := by
  rcases t with ⟨tr, tu, tm⟩
  rcases f with ⟨fr, fu, fm⟩
  cases c <;> cases tr <;> cases fr <;> cases tu <;> cases fu <;>
    simp [xDet, xMux, Dom.gamma, ofBool, mux4]

/-- Bridge theorem reusing the existing `XOptimismCheck.muxA_sound`: no new
mux transfer function is introduced by this module. -/
theorem xMuxA_sound {c t f : FourState} {cA tA fA : Dom} {same : Bool}
    (hsame : same = true → t = f)
    (hc : Dom.gamma cA c) (ht : Dom.gamma tA t) (hf : Dom.gamma fA f) :
    Dom.gamma (muxA cA tA fA same) (mux4 c t f) := by
  exact muxA_sound hsame hc ht hf

/-- **Conservativeness / false-positive witness.**  With an X select over two
equal known branches the concrete mux value is X-free (`mux4 .x .one .one =
.one`, i.e. `mux4_same`), yet the detector conservatively reports `.top`
because the select was X.  This is the state-layer analogue of
`taint_conservative`; the expression-layer witness is untouched. -/
theorem xMux_false_positive :
    ∃ (c : FourState) (t f : XState),
      xDet (xMux c t f) = .top ∧ XFree (mux4 c t.reg f.reg) := by
  refine ⟨.x, ⟨.one, false, false⟩, ⟨.one, false, false⟩, ?_⟩
  constructor
  · simp [xMux, xDet]
  · simp [XFree, alpha, mux4]

end RTLLink.Spec
