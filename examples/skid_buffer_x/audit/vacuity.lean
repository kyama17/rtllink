import RTLLink.XVal

/-!
# Vacuity witnesses for `stateful-x-detector`

Every hypothesis of the new theorems is instantiated concretely, so none of
the ten statements is vacuous:

* `(reg = .x, underRst = false)` — an X register that the detector reports as
  `.top`, held across one step and across six later cycles;
* `(reg = .zero, underRst = true)` — the local reset flag gates the detector
  independently of the register value;
* `(reg = .one, underRst = false)` — a known bit detected exactly, with a
  non-trivial `Dom.gamma` instance;
* `mux4 .x .one .zero = .x` and `mux4 .x .one .one = .one` — the two branches
  of the LRM merge, the second of which is the X-free false-positive witness;
* a concrete reset/deassert pair.

This is a file of concrete instantiations, not a per-theorem non-vacuity proof.
-/

set_option autoImplicit false

namespace RTLLink.Spec

/-! ## Concrete four-valued states -/

/-- An X register with the reset flag deasserted. -/
abbrev xState : XState := { reg := .x, underRst := false, muxX := false }

/-- A known bit with the reset flag asserted. -/
abbrev rstState : XState := { reg := .zero, underRst := true, muxX := false }

/-- A known bit with no uncertainty marker. -/
abbrev oneState : XState := { reg := .one, underRst := false, muxX := false }

example : xState.reg = .x := rfl
example : rstState.reg = .zero := rfl
example : rstState.underRst = true := rfl
example : oneState.reg = .one := rfl

/-- The X register is reported as top, not as a constant. -/
example : xDet xState = .top := by simp [xDet]

/-- Under reset the detector is top even though the register is known zero. -/
example : xDet rstState = .top := by simp [xDet]

/-- A known bit is detected exactly. -/
example : xDet oneState = .cst true := by simp [xDet]

/-- Non-trivial soundness instance: gamma(cst true, one) holds. -/
example : Dom.gamma (xDet oneState) oneState.reg := xDet_sound oneState

/-- And gamma(top, x) holds. -/
example : Dom.gamma (xDet xState) xState.reg := xDet_sound xState

/-! ## One-step and multi-cycle hold -/

/-- The leaf hypothesis is satisfiable with a concrete sampled input. -/
example : (xStep xState ⟨.one, .zero, .one⟩).reg = .x :=
  xHold_step xState ⟨.one, .zero, .one⟩ rfl

/-- A stream that writes X on the first beat, then goes idle.  (The name
`xInp` is already used by `XFreeRefinement`, hence `xStateInp` here.) -/
def xStateInp : Nat → SkidInput4
  | 0 => ⟨.one, .x, .zero⟩
  | _ => ⟨.zero, .one, .zero⟩

/-- At cycle 1 the register really holds X (so `xRun_hold` is not vacuous). -/
example : (xRun xStateInp 1).reg = .x := rfl

/-- And one cycle later it still does. -/
example : (xRun xStateInp 2).reg = .x := xRun_hold xStateInp 1 rfl

/-- Seven cycles later (eight cycles total) it still does: the multi-cycle
invariant is instantiated, not merely stated. -/
example : (xRun xStateInp 8).reg = .x := xSticky_until_clear xStateInp 1 7 rfl

/-! ## Reset boundary -/

/-- Reset sets reg = .x and underRst = true on a concrete state. -/
example : (xReset oneState).reg = .x ∧ (xReset oneState).underRst = true :=
  xReset_reg_is_x oneState

/-- The first step after reset deasserts the flag. -/
example : (xStep (xReset oneState) ⟨.zero, .one, .zero⟩).underRst = false :=
  xStep_clear oneState ⟨.zero, .one, .zero⟩

/-- Under reset the top verdict is justified, and one step deasserts. -/
example : xDet (xReset oneState) = .top ∧
    (xStep (xReset oneState) ⟨.zero, .one, .zero⟩).underRst = false :=
  xRst_x_optimism (xReset oneState) ⟨.zero, .one, .zero⟩ rfl

/-! ## Control mux and the false-positive witness -/

/-- The two LRM merge rows used by the witness. -/
example : mux4 .x .one .zero = .x := by simp [mux4]
example : mux4 .x .one .one = .one := by simp [mux4]

/-- State-level mux soundness is non-vacuous on an X select. -/
example : Dom.gamma (xDet (xMux .x xState oneState)) (mux4 .x xState.reg oneState.reg) :=
  xMux_sound .x xState oneState

/-- The concrete false-positive witness: an X select over two equal known
branches is X-free, yet the detector says top. -/
example : xDet (xMux .x oneState oneState) = .top ∧
    XFree (mux4 .x oneState.reg oneState.reg) := by
  constructor
  · simp [xMux, xDet]
  · simp [XFree, alpha, mux4]

/-- The existential theorem really instantiates at these values. -/
example : ∃ (c : FourState) (t f : XState),
      xDet (xMux c t f) = .top ∧ XFree (mux4 c t.reg f.reg) :=
  xMux_false_positive

end RTLLink.Spec
