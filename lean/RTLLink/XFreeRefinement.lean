import RTLLink.Spec.RtlSkid

/-!
# Four-state → two-state refinement for the skid buffer (issue #14)

This module lifts the shallow two-state RTL model of `rtl/skid_buffer.sv`
(`RTLLink.Spec.RtlSkid`) to a one-bit four-state (`0`/`1`/`X`/`Z`) value
model, and proves that under a *scoped* X-free hypothesis the four-state
trajectory abstracts to the existing two-state trajectory.

The content is the scoped predicate `XFree`, the sequential invariant
`rtlSkid_xfree_step`, and the X-optimism necessity witness; the value tables
are the LRM one-bit tables with X-masking and are not claimed as novel.

Scope: one-bit values, no parser, no vectors, no tri-state resolution, no
synthesis semantics.  `Z` is treated as undriven and abstracted like `X`.
-/

set_option autoImplicit false

namespace RTLLink.Spec

open RTLLink.Protocol
open RTLLink.Core

/-! ## Four-state values and expression semantics -/

/-- A one-bit four-state value: `0`, `1`, unknown `X`, undriven `Z`. -/
inductive FourState where
  | zero
  | one
  | x
  | z
  deriving DecidableEq, Repr, Inhabited

/-- Abstraction of a four-state bit into the two-state world: `0 ↦ some false`,
`1 ↦ some true`, and `X`/`Z` are unknown. -/
def alpha : FourState → Option Bool
  | .zero => some false
  | .one => some true
  | .x => none
  | .z => none

/-- Simulation truth: only `.one` is true; `.x`/`.z` are falsey.  This is the
semantics of a procedural `if`, which is deliberately different from `mux4`. -/
def isTrue : FourState → Bool
  | .one => true
  | _ => false

/-- One-bit AND with X-masking: `0 & X = 0`, `1 & X = X`. -/
def and4 : FourState → FourState → FourState
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, b => b
  | a, .one => a
  | _, _ => .x

/-- One-bit OR with X-masking: `1 | X = 1`, `0 | X = X`. -/
def or4 : FourState → FourState → FourState
  | .one, _ => .one
  | _, .one => .one
  | .zero, b => b
  | a, .zero => a
  | _, _ => .x

/-- One-bit NOT: `X`/`Z` stay unknown. -/
def not4 : FourState → FourState
  | .zero => .one
  | .one => .zero
  | _ => .x

/-- Expression-level `?:`: merge equal branches, yield `X` otherwise.  This is
the LRM merge semantics, not the procedural-`if` semantics above. -/
def mux4 : FourState → FourState → FourState → FourState
  | .zero, _, f => f
  | .one, t, _ => t
  | _, t, f => if t = f then t else .x

/-- A five-constructor one-bit expression language. -/
inductive Expr where
  | lit : FourState → Expr
  | var : Nat → Expr
  | and : Expr → Expr → Expr
  | or : Expr → Expr → Expr
  | not : Expr → Expr
  | mux : Expr → Expr → Expr → Expr

/-- Four-state expression evaluation. -/
def eval4 : Expr → (Nat → FourState) → FourState
  | .lit v, _ => v
  | .var n, ρ => ρ n
  | .and a b, ρ => and4 (eval4 a ρ) (eval4 b ρ)
  | .or a b, ρ => or4 (eval4 a ρ) (eval4 b ρ)
  | .not a, ρ => not4 (eval4 a ρ)
  | .mux c t f, ρ => mux4 (eval4 c ρ) (eval4 t ρ) (eval4 f ρ)

/-- Masking-aware two-state AND on `Option Bool`. -/
def and2 : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, b => b
  | a, some true => a
  | _, _ => none

/-- Masking-aware two-state OR on `Option Bool`. -/
def or2 : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, b => b
  | a, some false => a
  | _, _ => none

/-- Two-state NOT on `Option Bool`. -/
def not2 : Option Bool → Option Bool
  | some b => some (!b)
  | none => none

/-- Two-state `?:` matching the four-state merge. -/
def mux2 : Option Bool → Option Bool → Option Bool → Option Bool
  | some false, _, f => f
  | some true, t, _ => t
  | none, t, f => if t = f then t else none

/-- Two-state expression evaluation into the masking-aware `Option Bool`
semantics. -/
def eval2 : Expr → (Nat → Option Bool) → Option Bool
  | .lit v, _ => alpha v
  | .var n, ρ => ρ n
  | .and a b, ρ => and2 (eval2 a ρ) (eval2 b ρ)
  | .or a b, ρ => or2 (eval2 a ρ) (eval2 b ρ)
  | .not a, ρ => not2 (eval2 a ρ)
  | .mux c t f, ρ => mux2 (eval2 c ρ) (eval2 t ρ) (eval2 f ρ)

/-! ## Value-layer lemmas -/

/-- `alpha` is injective on known bits: only `0` and `1` have an image. -/
theorem alpha_eq_some_iff {v : FourState} {b : Bool} :
    alpha v = some b ↔ (v = .zero ∧ b = false) ∨ (v = .one ∧ b = true) := by
  cases v <;> cases b <;> simp [alpha]

/-- A known four-state bit is the two-state bit coerced back to four states. -/
theorem eq_of_alpha_eq_some {v : FourState} {b : Bool} (h : alpha v = some b) :
    v = if b then .one else .zero := by
  cases v <;> cases b <;> simp_all [alpha]

/-- **Expression homomorphism.**  `alpha` commutes with evaluation, for every
expression and environment.  This holds unconditionally because the two-state
operators are masking-aware. -/
theorem alpha_eval4 (e : Expr) (ρ : Nat → FourState) :
    alpha (eval4 e ρ) = eval2 e (fun n => alpha (ρ n)) := by
  induction e generalizing ρ with
  | lit v => cases v <;> rfl
  | var n => rfl
  | and a b iha ihb =>
      simp only [eval4, eval2]
      rw [← iha, ← ihb]
      cases eval4 a ρ <;> cases eval4 b ρ <;> rfl
  | or a b iha ihb =>
      simp only [eval4, eval2]
      rw [← iha, ← ihb]
      cases eval4 a ρ <;> cases eval4 b ρ <;> rfl
  | not a ih =>
      simp only [eval4, eval2]
      rw [← ih]
      cases eval4 a ρ <;> rfl
  | mux c t f ihc iht ihf =>
      simp only [eval4, eval2]
      rw [← ihc, ← iht, ← ihf]
      cases eval4 c ρ <;> cases eval4 t ρ <;> cases eval4 f ρ <;>
        simp [mux4, mux2, alpha]

/-! ## Four-state RTL skid model -/

/-- Inputs sampled at a clock edge, in the four-state world. -/
structure SkidInput4 where
  inValid : FourState
  inData : FourState
  outReady : FourState
  deriving Repr, DecidableEq

/-- A four-state value is X-free when it has a two-state image. -/
def XFree (v : FourState) : Prop := ∃ b, alpha v = some b

/-- Scoped X-free condition on a sampled input: both control signals known,
and the data known whenever `inValid` is asserted.  Data under `inValid = 0`
may be `X`. -/
def xfreeInput (i : SkidInput4) : Prop :=
  XFree i.inValid ∧ XFree i.outReady ∧ (i.inValid = .one → XFree i.inData)

/-- The two-state image of a four-state input, defined only when the control
signals are known and the data is known whenever `inValid` is high. -/
def SkidInput4.to2 (i : SkidInput4) : Option (SkidInput Bool) :=
  match alpha i.inValid, alpha i.outReady with
  | some iv, some or =>
      if iv then
        (alpha i.inData).map fun d =>
          { inValid := true, inData := d, outReady := or }
      else
        some { inValid := false, inData := false, outReady := or }
  | _, _ => none

/-- Registers of the four-state skid-buffer model. -/
structure RtlSkidState4 where
  mainValid : FourState
  mainData : FourState
  skidValid : FourState
  skidData : FourState
  deriving Repr, DecidableEq

/-- Four-state reset state: valid bits low, data cleared. -/
def rtlSkidInit4 : RtlSkidState4 where
  mainValid := .zero
  mainData := .zero
  skidValid := .zero
  skidData := .zero

/-- Four-state lifting of `rtlSkidStep`.  Procedural `if` follows simulation
semantics: only `.one` is true, so `X`/`Z` take the else branch.  Assignments
copy the four-state value, so `X` propagates through data. -/
def rtlSkidStep4 (s : RtlSkidState4) (i : SkidInput4) : RtlSkidState4 :=
  if isTrue (and4 (not4 s.mainValid) (not4 s.skidValid)) then
    if isTrue i.inValid then
      { s with mainValid := .one, mainData := i.inData }
    else s
  else if isTrue (and4 s.mainValid (not4 s.skidValid)) then
    if isTrue i.outReady then
      if isTrue i.inValid then
        { s with mainValid := .one, mainData := i.inData }
      else { s with mainValid := .zero }
    else if isTrue i.inValid then
      { s with skidValid := .one, skidData := i.inData }
    else s
  else if isTrue (and4 s.mainValid s.skidValid) then
    if isTrue i.outReady then
      { s with mainValid := .one, mainData := s.skidData, skidValid := .zero }
    else s
  else
    { s with mainValid := .one, mainData := s.skidData, skidValid := .zero }

/-- Four-state RTL trajectory (reset already applied). -/
def rtlSkidRun4 (inp : Nat → SkidInput4) : Nat → RtlSkidState4
  | 0 => rtlSkidInit4
  | t + 1 => rtlSkidStep4 (rtlSkidRun4 inp t) (inp t)

/-- The two-state abstraction of a four-state RTL state.  `none` if a valid bit
is unknown, or if a register with `valid = 1` holds an unknown value.  Data in
a `valid = 0` register need not be known (scoped XFree); it is mapped by
`(alpha ·).getD false`.  This preserves the stale data that `rtlSkidStep`
keeps in an invalidated register, which is required for the trace equality to
hold at the level of full RTL states. -/
def rtlSkidAbs4 (s : RtlSkidState4) : Option (RtlSkidState Bool) :=
  match alpha s.mainValid, alpha s.skidValid with
  | some mv, some sv =>
      match (if mv then alpha s.mainData else some ((alpha s.mainData).getD false)),
            (if sv then alpha s.skidData else some ((alpha s.skidData).getD false)) with
      | some md, some sd =>
          some { mainValid := mv, mainData := md, skidValid := sv, skidData := sd }
      | _, _ => none
  | _, _ => none

/-- Four-state combinational outputs. -/
structure SkidOutput4 where
  outValid : FourState
  outData : FourState
  inReady : FourState
  deriving Repr, DecidableEq

/-- Combinational outputs of the four-state RTL. -/
def rtlSkidOut4 (s : RtlSkidState4) : SkidOutput4 where
  outValid := s.mainValid
  outData := s.mainData
  inReady := not4 s.skidValid

/-! ## Inversion lemmas -/

/-- Decompose `rtlSkidAbs4 s = some s2` into the known valid bits and the
scoped data guard (`valid = 1` data must be known).  When a valid bit is low,
the corresponding abstract data field is `false`. -/
theorem rtlSkidAbs4_eq_some {s : RtlSkidState4} {s2 : RtlSkidState Bool}
    (h : rtlSkidAbs4 s = some s2) :
    alpha s.mainValid = some s2.mainValid ∧
    alpha s.skidValid = some s2.skidValid ∧
    (s2.mainValid = true → alpha s.mainData = some s2.mainData) ∧
    (s2.skidValid = true → alpha s.skidData = some s2.skidData) ∧
    (s2.mainValid = false → s2.mainData = (alpha s.mainData).getD false) ∧
    (s2.skidValid = false → s2.skidData = (alpha s.skidData).getD false) := by
  rcases s with ⟨mv, md, sv, sd⟩
  rcases s2 with ⟨m2v, m2d, s2v, s2d⟩
  cases mv <;> cases sv <;> cases md <;> cases sd <;>
    simp_all [rtlSkidAbs4, alpha]

/-- Decompose `i.to2 = some i2` into the known valid/ready bits and the data
guard. -/
theorem SkidInput4.to2_eq_some {i : SkidInput4} {i2 : SkidInput Bool}
    (h : i.to2 = some i2) :
    alpha i.inValid = some i2.inValid ∧
    alpha i.outReady = some i2.outReady ∧
    (i2.inValid = true → alpha i.inData = some i2.inData) := by
  rcases i with ⟨iv, id, or⟩
  rcases i2 with ⟨iv2, id2, or2⟩
  cases iv <;> cases id <;> cases or <;>
    simp_all [SkidInput4.to2, alpha]

/-- Reset abstracts to the two-state reset. -/
theorem rtlSkidAbs4_init :
    rtlSkidAbs4 rtlSkidInit4 = some (rtlSkidInit (α := Bool)) := by
  rfl

/-! ## Sequential refinement -/

/-- **One-step abstraction.**  The four-state transition commutes with the
abstraction map, under the scoped X-free hypotheses encoded by
`rtlSkidAbs4 s = some s2` and `i.to2 = some i2`. -/
theorem rtlSkid_xfree_step (s : RtlSkidState4) (i : SkidInput4)
    (s2 : RtlSkidState Bool) (i2 : SkidInput Bool)
    (hs : rtlSkidAbs4 s = some s2) (hi : i.to2 = some i2) :
    rtlSkidAbs4 (rtlSkidStep4 s i) = some (rtlSkidStep s2 i2) := by
  obtain ⟨hmv, hsv, hmd, hsd, hmd0, hsd0⟩ := rtlSkidAbs4_eq_some hs
  obtain ⟨hiv, hor, hid⟩ := SkidInput4.to2_eq_some hi
  rcases s with ⟨mv, md, sv, sd⟩
  rcases i with ⟨iv, id, or⟩
  rcases s2 with ⟨m2v, m2d, s2v, s2d⟩
  rcases i2 with ⟨iv2, id2, or2⟩
  have hmv' : alpha mv = some m2v := hmv
  have hsv' : alpha sv = some s2v := hsv
  have hmd' : m2v = true → alpha md = some m2d := hmd
  have hsd' : s2v = true → alpha sd = some s2d := hsd
  have hmd0' : m2v = false → m2d = (alpha md).getD false := hmd0
  have hsd0' : s2v = false → s2d = (alpha sd).getD false := hsd0
  have hiv' : alpha iv = some iv2 := hiv
  have hor' : alpha or = some or2 := hor
  have hid' : iv2 = true → alpha id = some id2 := hid
  rw [eq_of_alpha_eq_some hmv', eq_of_alpha_eq_some hsv',
    eq_of_alpha_eq_some hiv', eq_of_alpha_eq_some hor']
  cases m2v <;> cases s2v <;> cases iv2 <;> cases or2 <;>
    (try rw [eq_of_alpha_eq_some (hmd' rfl)]) <;> (try rw [hmd0' rfl]) <;>
    (try rw [eq_of_alpha_eq_some (hsd' rfl)]) <;> (try rw [hsd0' rfl]) <;>
    (try rw [eq_of_alpha_eq_some (hid' rfl)]) <;>
    (try cases m2d) <;> (try cases s2d) <;> (try cases id2) <;>
    simp [rtlSkidStep4, rtlSkidStep, rtlSkidAbs4, isTrue, alpha, and4, not4]

/-- **Trace refinement.**  Under the scoped X-free hypothesis on every sampled
input, the abstraction of the four-state trajectory is the two-state
trajectory. -/
theorem rtlSkid_xfree_trace (inp : Nat → SkidInput4) (inp2 : Nat → SkidInput Bool)
    (hinp : ∀ t, (inp t).to2 = some (inp2 t)) :
    ∀ t, rtlSkidAbs4 (rtlSkidRun4 inp t) = some (rtlSkidRun inp2 t) := by
  intro t
  induction t with
  | zero => simpa [rtlSkidRun4, rtlSkidRun] using rtlSkidAbs4_init
  | succ t ih =>
      simp only [rtlSkidRun4, rtlSkidRun]
      exact rtlSkid_xfree_step _ _ _ _ ih (hinp t)

/-! ## X-optimism witness -/

/-- The witness stream: one beat with `inValid = 1` and `inData = X`, then
idle. -/
def xInp : Nat → SkidInput4
  | 0 => { inValid := .one, inData := .x, outReady := .zero }
  | _ => { inValid := .zero, inData := .zero, outReady := .zero }

/-- Total collapse of a four-state bit to `Bool`, sending `X`/`Z` to `k`. -/
def collapse (k : Bool) : FourState → Bool
  | .one => true
  | .zero => false
  | .x => k
  | .z => k

/-- Apply a total collapse to all three fields of an input. -/
def collapseInput (k : Bool) (i : SkidInput4) : SkidInput Bool where
  inValid := collapse k i.inValid
  inData := collapse k i.inData
  outReady := collapse k i.outReady

/-- **Necessity of X-free.**  There is a concrete stream whose first input is
not X-free, such that the four-state observation is unknown, while the two
total collapses `X ↦ 0` and `X ↦ 1` emit different bits at the same cycle.
So no single two-state trace agrees with both. -/
theorem rtlSkid_xfree_necessary :
    ∃ (inp : Nat → SkidInput4) (t : Nat),
      ¬ xfreeInput (inp 0) ∧
      rtlSkidAbs4 (rtlSkidRun4 inp t) = none ∧
      alpha (rtlSkidOut4 (rtlSkidRun4 inp t)).outData = none ∧
      (∀ k : Bool,
        (rtlSkidOut (rtlSkidRun (fun s => collapseInput k (inp s)) t)).outData = some k) := by
  refine ⟨xInp, 1, ?_, ?_, ?_, ?_⟩
  · simp [xfreeInput, XFree, xInp, alpha]
  · rfl
  · rfl
  · intro k
    cases k <;> rfl

end RTLLink.Spec
