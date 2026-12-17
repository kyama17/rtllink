import Std

/-!
# Reusable induction and parameter-generalization templates (issue #165 item 2)

This module separates two kinds of obligations that are usually interleaved in
a concrete RTL proof:

1. **one-step / one-transaction obligations** (`Transition`, `System`,
   `InvariantTemplate`, `Refinement`), and
2. **size / count dependent generalizations** (`Count`: bounded increment,
   occupancy step, and comparison-wrap arithmetic).

The templates turn a checked one-step obligation into a theorem over an
arbitrary input stream (`Nat → I`) or an arbitrary finite input list
(`List I`).  They are deliberately independent of any concrete netlist, any
`Depth`/`Width` parameter, and any fancier library: the file imports only
`Std` and typechecks with a bare `lean`.

Non-claims:
* These are proof-pattern lemmas, not a proof about any particular RTL block.
* Applying them to an emitted model does not automatically parameterize the
  existing concrete `Depth = 2` / `Width = 8` proofs, nor prove other
  parameters, reset/flush modes, timing or X/Z semantics.
* The `Count` lemmas are Nat-level arithmetic facts; connecting them to
  hardware bit widths (`$clog2`, `BitVec` wrap) remains a separate obligation.
* No `sorry`, `native_decide`, `bv_decide`, or hand-written axiom is used.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace RTLLink.Spec.InductionTemplate

/-! ## 1. One-step transition and invariant induction -/

/-- A deterministic state/input transition system (outputs omitted). -/
structure Transition (S I : Type) where
  /-- Initial state. -/
  init : S
  /-- One-step (one-cycle / one-transaction) transition. -/
  step : S → I → S

namespace Transition

/-- State trajectory under an infinite input stream. -/
def run {S I : Type} (T : Transition S I) (inp : Nat → I) : Nat → S
  | 0 => T.init
  | n + 1 => T.step (T.run inp n) (inp n)

@[simp] theorem run_zero {S I : Type} (T : Transition S I) (inp : Nat → I) :
    T.run inp 0 = T.init := rfl

@[simp] theorem run_succ {S I : Type} (T : Transition S I) (inp : Nat → I)
    (n : Nat) : T.run inp (n + 1) = T.step (T.run inp n) (inp n) := rfl

/-- State after applying a finite input list from left to right. -/
def runList {S I : Type} (T : Transition S I) (xs : List I) : S :=
  xs.foldl (fun s i => T.step s i) T.init

@[simp] theorem runList_nil {S I : Type} (T : Transition S I) :
    T.runList [] = T.init := rfl

@[simp] theorem runList_cons {S I : Type} (T : Transition S I) (i : I)
    (xs : List I) :
    T.runList (i :: xs) =
      xs.foldl (fun s j => T.step s j) (T.step T.init i) := rfl

/-- Processing a concatenation is processing the prefix followed by the
suffix from the resulting state. -/
theorem foldl_append {S I : Type} (T : Transition S I) (s : S)
    (xs ys : List I) :
    (xs ++ ys).foldl (fun st i => T.step st i) s =
      ys.foldl (fun st i => T.step st i)
        (xs.foldl (fun st i => T.step st i) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp [List.foldl_cons, ih]

theorem runList_append {S I : Type} (T : Transition S I) (xs ys : List I) :
    T.runList (xs ++ ys) =
      ys.foldl (fun s i => T.step s i) (T.runList xs) :=
  foldl_append T T.init xs ys

/-- Generalized fold invariant: if the one-step transition preserves `Inv`,
every finite continuation preserves `Inv`. -/
theorem foldl_invariant {S I : Type} (T : Transition S I) (Inv : S → Prop)
    (hstep : ∀ s i, Inv s → Inv (T.step s i)) (xs : List I) :
    ∀ s : S, Inv s → Inv (xs.foldl (fun st i => T.step st i) s) := by
  induction xs with
  | nil => intro s hs; exact hs
  | cons i xs ih =>
    intro s hs
    exact ih (T.step s i) (hstep s i hs)

end Transition

/-- **One-step to arbitrary-length induction** (infinite stream).  Given the
initial-state obligation and the one-step preservation obligation, the
invariant holds after every finite number of cycles for every input stream. -/
theorem invariant_induction {S I : Type} (T : Transition S I) (Inv : S → Prop)
    (hinit : Inv T.init)
    (hstep : ∀ s i, Inv s → Inv (T.step s i))
    (inp : Nat → I) : ∀ n : Nat, Inv (T.run inp n)
  | 0 => hinit
  | n + 1 => hstep _ _ (invariant_induction T Inv hinit hstep inp n)

/-- **One-step to arbitrary finite trace induction** (input list). -/
theorem invariant_induction_list {S I : Type} (T : Transition S I)
    (Inv : S → Prop) (hinit : Inv T.init)
    (hstep : ∀ s i, Inv s → Inv (T.step s i)) (xs : List I) :
    Inv (T.runList xs) :=
  T.foldl_invariant Inv hstep xs T.init hinit

/-- The same one-step -> arbitrary-run pattern packaged as an obligation
record, so a concrete block can state its two proof holes separately. -/
structure InvariantTemplate {S I : Type} (T : Transition S I)
    (Inv : S → Prop) : Prop where
  init : Inv T.init
  step : ∀ s i, Inv s → Inv (T.step s i)

namespace InvariantTemplate

/-- Derive the infinite-stream trajectory invariant. -/
theorem holds {S I : Type} {T : Transition S I} {Inv : S → Prop}
    (h : InvariantTemplate T Inv) (inp : Nat → I) :
    ∀ n : Nat, Inv (T.run inp n) :=
  invariant_induction T Inv h.init h.step inp

/-- Derive the finite-list trajectory invariant. -/
theorem holdsList {S I : Type} {T : Transition S I} {Inv : S → Prop}
    (h : InvariantTemplate T Inv) (xs : List I) :
    Inv (T.runList xs) :=
  invariant_induction_list T Inv h.init h.step xs

end InvariantTemplate

/-! ## 2. One-step refinement -> arbitrary trace / output equality -/

/-- A deterministic Mealy system with an explicit combinational output. -/
structure System (S I O : Type) where
  /-- Initial state. -/
  init : S
  /-- One-step transition. -/
  step : S → I → S
  /-- Combinational output sampled with the current state and input. -/
  out : S → I → O

namespace System

/-- State trajectory under an infinite input stream. -/
def run {S I O : Type} (T : System S I O) (inp : Nat → I) : Nat → S
  | 0 => T.init
  | n + 1 => T.step (T.run inp n) (inp n)

@[simp] theorem run_zero {S I O : Type} (T : System S I O) (inp : Nat → I) :
    T.run inp 0 = T.init := rfl

@[simp] theorem run_succ {S I O : Type} (T : System S I O) (inp : Nat → I)
    (n : Nat) : T.run inp (n + 1) = T.step (T.run inp n) (inp n) := rfl

/-- State after a finite input list. -/
def runList {S I O : Type} (T : System S I O) (xs : List I) : S :=
  xs.foldl (fun s i => T.step s i) T.init

/-- Output at cycle `n`. -/
def eval {S I O : Type} (T : System S I O) (inp : Nat → I) (n : Nat) : O :=
  T.out (T.run inp n) (inp n)

/-- Output at the final state of a finite input list (last input is used for
the combinational output; empty list produces `default` only if requested).
For an empty list this function requires an input `O` value; we therefore
provide output evaluation only for non-empty lists via `evalList`. -/
def evalList {S I O : Type} (T : System S I O) (xs : List I) (last : I) : O :=
  T.out (T.runList xs) last

/-- The underlying transition system. -/
def toTransition {S I O : Type} (T : System S I O) : Transition S I where
  init := T.init
  step := T.step

@[simp] theorem toTransition_run {S I O : Type} (T : System S I O)
    (inp : Nat → I) (n : Nat) :
    T.toTransition.run inp n = T.run inp n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show T.step (T.toTransition.run inp n) (inp n) =
      T.step (T.run inp n) (inp n)
    rw [ih]

@[simp] theorem toTransition_runList {S I O : Type} (T : System S I O)
    (xs : List I) : T.toTransition.runList xs = T.runList xs := rfl

end System

/-- A one-step simulation relation between two systems.  The three fields are
kept separate so the state relation, input mapping and output equality can be
proved and reviewed independently. -/
structure Refinement {SA IA OA SB IB OB : Type}
    (A : System SA IA OA) (B : System SB IB OB)
    (R : SA → SB → Prop) (inMap : IA → IB) (outMap : OA → OB) : Prop where
  /-- Initial states are related. -/
  init : R A.init B.init
  /-- Every one-step transition preserves the relation. -/
  step : ∀ a b ia, R a b → R (A.step a ia) (B.step b (inMap ia))
  /-- Combinational outputs agree under the relation and input mapping. -/
  out : ∀ a b ia, R a b →
    outMap (A.out a ia) = B.out b (inMap ia)

namespace Refinement

/-- One-step refinement implies the relation holds on every cycle of every
infinite input stream. -/
theorem run {SA IA OA SB IB OB : Type}
    {A : System SA IA OA} {B : System SB IB OB}
    {R : SA → SB → Prop} {inMap : IA → IB} {outMap : OA → OB}
    (h : Refinement A B R inMap outMap) (inp : Nat → IA) :
    ∀ n : Nat, R (A.run inp n) (B.run (fun t => inMap (inp t)) n)
  | 0 => h.init
  | n + 1 => h.step _ _ _ (Refinement.run h inp n)

/-- One-step refinement implies the relation holds after every finite input
list (with the mapped list on the right). -/
theorem runList {SA IA OA SB IB OB : Type}
    {A : System SA IA OA} {B : System SB IB OB}
    {R : SA → SB → Prop} {inMap : IA → IB} {outMap : OA → OB}
    (h : Refinement A B R inMap outMap) (xs : List IA) :
    R (A.runList xs) (B.runList (xs.map inMap)) := by
  induction xs with
  | nil => exact h.init
  | cons x xs ih =>
    -- Fold from the related post-step states.  We need a generalized fold
    -- lemma because `runList` starts from `init`.
    have hfold : ∀ (ys : List IA) (a : SA) (b : SB),
        R a b →
        R (ys.foldl (fun s i => A.step s i) a)
          ((ys.map inMap).foldl (fun s i => B.step s i) b) := by
      intro ys
      induction ys with
      | nil => intro a b hab; exact hab
      | cons y ys ih =>
        intro a b hab
        simpa [List.map_cons, List.foldl_cons] using
          ih (A.step a y) (B.step b (inMap y)) (h.step a b y hab)
    exact hfold (x :: xs) A.init B.init h.init

/-- One-step refinement implies mapped output agreement at every cycle. -/
theorem eval_eq {SA IA OA SB IB OB : Type}
    {A : System SA IA OA} {B : System SB IB OB}
    {R : SA → SB → Prop} {inMap : IA → IB} {outMap : OA → OB}
    (h : Refinement A B R inMap outMap) (inp : Nat → IA) (n : Nat) :
    outMap (A.eval inp n) = B.eval (fun t => inMap (inp t)) n :=
  h.out _ _ (inp n) (h.run inp n)

/-- Output agreement at the end of any finite input list, given a final input
`last` for the combinational output. -/
theorem evalList_eq {SA IA OA SB IB OB : Type}
    {A : System SA IA OA} {B : System SB IB OB}
    {R : SA → SB → Prop} {inMap : IA → IB} {outMap : OA → OB}
    (h : Refinement A B R inMap outMap) (xs : List IA) (last : IA) :
    outMap (A.evalList xs last) =
      B.evalList (xs.map inMap) (inMap last) :=
  h.out _ _ last (h.runList xs)

end Refinement

/-! ## 3. Size / count dependent arithmetic (separate from one-step proofs) -/

namespace Count

/-- Saturating increment of a bounded count. -/
def boundedInc (cap k : Nat) : Nat :=
  if k < cap then k + 1 else k

/-- The local one-step fact: incrementing a count `≤ cap` stays `≤ cap`. -/
theorem boundedInc_le (cap k : Nat) (hk : k ≤ cap) :
    boundedInc cap k ≤ cap := by
  unfold boundedInc
  split <;> omega

/-- Closed form of the local increment under the bound. -/
theorem boundedInc_eq_min (cap k : Nat) (hk : k ≤ cap) :
    boundedInc cap k = min cap (k + 1) := by
  unfold boundedInc
  split
  · have h : k + 1 ≤ cap := by omega
    rw [Nat.min_eq_right h]
  · have h : cap ≤ k + 1 := by omega
    rw [Nat.min_eq_left h]
    omega

/-- Iterated saturating increment: the parameter-generalization layer. -/
def iterateBoundedInc (cap : Nat) : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => boundedInc cap (iterateBoundedInc cap n k)

/-- Iterated saturating increment stays below the capacity. -/
theorem iterateBoundedInc_le (cap n k : Nat) (hk : k ≤ cap) :
    iterateBoundedInc cap n k ≤ cap := by
  induction n generalizing k with
  | zero => exact hk
  | succ n ih => exact boundedInc_le cap _ (ih k hk)

/-- Closed form by Nat induction: `min cap (k + n)` under `k ≤ cap`. -/
theorem iterateBoundedInc_eq_min (cap n k : Nat) (hk : k ≤ cap) :
    iterateBoundedInc cap n k = min cap (k + n) := by
  induction n generalizing k with
  | zero =>
    simp only [iterateBoundedInc, Nat.add_zero]
    exact (Nat.min_eq_right hk).symm
  | succ n ih =>
    simp only [iterateBoundedInc]
    rw [boundedInc_eq_min cap _ (iterateBoundedInc_le cap n k hk)]
    rw [ih k hk]
    have hadd : k + (n + 1) = k + n + 1 := by omega
    rw [hadd]
    by_cases h : k + n < cap
    · have hmin : min cap (k + n) = k + n :=
        Nat.min_eq_right (by omega : k + n ≤ cap)
      rw [hmin]
    · have hmin : min cap (k + n) = cap :=
        Nat.min_eq_left (by omega : cap ≤ k + n)
      rw [hmin]
      rw [Nat.min_eq_left (by omega : cap ≤ cap + 1)]
      rw [Nat.min_eq_left (by omega : cap ≤ k + n + 1)]

/-- From an empty count, `cap` or more pushes saturate at `cap`. -/
theorem iterateBoundedInc_from_zero (cap n : Nat) (hn : cap ≤ n) :
    iterateBoundedInc cap n 0 = cap := by
  rw [iterateBoundedInc_eq_min cap n 0 (Nat.zero_le cap)]
  simp only [Nat.zero_add]
  rw [Nat.min_eq_left hn]

/-- Occupancy-style next count: simultaneous push and pop keep the count,
push saturates at `cap`, pop saturates at zero. -/
def countStep (cap k : Nat) (inc dec : Bool) : Nat :=
  if inc then
    if dec then k else boundedInc cap k
  else
    if dec then (if 0 < k then k - 1 else 0) else k

/-- The local one-step bound for the occupancy step. -/
theorem countStep_le (cap k : Nat) (hk : k ≤ cap) (inc dec : Bool) :
    countStep cap k inc dec ≤ cap := by
  cases inc <;> cases dec <;> simp [countStep]
  · exact hk
  · split <;> omega
  · exact boundedInc_le cap k hk
  · exact hk

/-- Comparison wrap used by FIFO pointer logic: `p + 1` unless `p` is the
last slot `N - 1`, in which case wrap to 0. -/
def wrapNext (N p : Nat) : Nat :=
  if p + 1 < N then p + 1 else 0

/-- The local one-step range fact for wrap. -/
theorem wrapNext_lt (N p : Nat) (hN : 0 < N) (hp : p < N) :
    wrapNext N p < N := by
  unfold wrapNext
  split <;> omega

/-- The local comparison wrap equals `(p + 1) % N` in range. -/
theorem wrapNext_eq_mod (N p : Nat) (hN : 0 < N) (hp : p < N) :
    wrapNext N p = (p + 1) % N := by
  unfold wrapNext
  split
  · rename_i h
    exact (Nat.mod_eq_of_lt h).symm
  · rename_i h
    have heq : p + 1 = N := by omega
    rw [heq, Nat.mod_self]

/-- Iterated comparison wrap. -/
def iterateWrap (N : Nat) : Nat → Nat → Nat
  | 0, p => p
  | n + 1, p => wrapNext N (iterateWrap N n p)

/-- Iterated wrap stays in range `[0, N)`. -/
theorem iterateWrap_lt (N n p : Nat) (hN : 0 < N) (hp : p < N) :
    iterateWrap N n p < N := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    simp only [iterateWrap]
    exact wrapNext_lt N _ hN (ih p hp)

/-- Iterated wrap is addition modulo `N` (Nat induction + mod arithmetic). -/
theorem iterateWrap_eq_mod (N n p : Nat) (hN : 0 < N) (hp : p < N) :
    iterateWrap N n p = (p + n) % N := by
  induction n generalizing p with
  | zero => simp [iterateWrap, Nat.mod_eq_of_lt hp]
  | succ n ih =>
    simp only [iterateWrap]
    rw [ih p hp]
    rw [wrapNext_eq_mod N ((p + n) % N) hN (Nat.mod_lt _ hN)]
    -- `((p + n) % N + 1) % N = (p + (n + 1)) % N`
    rw [Nat.mod_add_mod (p + n) N 1]
    have hadd : p + n + 1 = p + (n + 1) := by omega
    rw [hadd]

end Count

/-! ## 4. Small non-trivial concrete example -/

/-- A saturating counter over a symbolic capacity, as a `System`. -/
def saturatingCounter (cap : Nat) :
    System Nat Bool Nat where
  init := 0
  step := fun k push => if push then Count.boundedInc cap k else k
  out := fun k _ => k

/-- One-step obligation for the saturating counter, kept separate. -/
theorem saturatingCounter_step_bound (cap : Nat) (k : Nat) (push : Bool)
    (hk : k ≤ cap) : (saturatingCounter cap).step k push ≤ cap := by
  cases push <;> simp only [saturatingCounter]
  · exact hk
  · exact Count.boundedInc_le cap k hk

/-- Template application: the bound holds for every input stream and cycle. -/
theorem saturatingCounter_invariant (cap : Nat) (inp : Nat → Bool) :
    ∀ n : Nat, (saturatingCounter cap).run inp n ≤ cap := by
  intro n
  have h := invariant_induction (saturatingCounter cap).toTransition
    (fun k => k ≤ cap) (Nat.zero_le cap)
    (fun k push hk => saturatingCounter_step_bound cap k push hk) inp n
  simpa using h

/-- Repeated pushes match the parameter-generalization layer. -/
theorem saturatingCounter_all_push (cap n : Nat) :
    (saturatingCounter cap).run (fun _ => true) n =
      Count.iterateBoundedInc cap n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (saturatingCounter cap).step
        ((saturatingCounter cap).run (fun _ => true) n) true =
      Count.iterateBoundedInc cap (n + 1) 0
    rw [ih]
    rfl

/-- Repeated pushes from zero saturate at `cap`. -/
theorem saturatingCounter_all_push_saturates (cap n : Nat) (hn : cap ≤ n) :
    (saturatingCounter cap).run (fun _ => true) n = cap := by
  rw [saturatingCounter_all_push]
  exact Count.iterateBoundedInc_from_zero cap n hn

/-! ## Axiom footprint (measured with the pinned Lean toolchain) -/
-- All template theorems below are `#print axioms`-checked, and CI greps for
-- them.  No `sorry`, `native_decide`, `bv_decide`, or hand-written axiom.

end RTLLink.Spec.InductionTemplate

#print axioms RTLLink.Spec.InductionTemplate.Transition.run_zero
#print axioms RTLLink.Spec.InductionTemplate.Transition.run_succ
#print axioms RTLLink.Spec.InductionTemplate.Transition.runList_nil
#print axioms RTLLink.Spec.InductionTemplate.Transition.runList_cons
#print axioms RTLLink.Spec.InductionTemplate.Transition.foldl_append
#print axioms RTLLink.Spec.InductionTemplate.Transition.runList_append
#print axioms RTLLink.Spec.InductionTemplate.Transition.foldl_invariant
#print axioms RTLLink.Spec.InductionTemplate.invariant_induction
#print axioms RTLLink.Spec.InductionTemplate.invariant_induction_list
#print axioms RTLLink.Spec.InductionTemplate.InvariantTemplate.holds
#print axioms RTLLink.Spec.InductionTemplate.InvariantTemplate.holdsList
#print axioms RTLLink.Spec.InductionTemplate.System.run_zero
#print axioms RTLLink.Spec.InductionTemplate.System.run_succ
#print axioms RTLLink.Spec.InductionTemplate.System.toTransition_run
#print axioms RTLLink.Spec.InductionTemplate.System.toTransition_runList
#print axioms RTLLink.Spec.InductionTemplate.Refinement.run
#print axioms RTLLink.Spec.InductionTemplate.Refinement.runList
#print axioms RTLLink.Spec.InductionTemplate.Refinement.eval_eq
#print axioms RTLLink.Spec.InductionTemplate.Refinement.evalList_eq
#print axioms RTLLink.Spec.InductionTemplate.Count.boundedInc_le
#print axioms RTLLink.Spec.InductionTemplate.Count.boundedInc_eq_min
#print axioms RTLLink.Spec.InductionTemplate.Count.iterateBoundedInc_le
#print axioms RTLLink.Spec.InductionTemplate.Count.iterateBoundedInc_eq_min
#print axioms RTLLink.Spec.InductionTemplate.Count.iterateBoundedInc_from_zero
#print axioms RTLLink.Spec.InductionTemplate.Count.countStep_le
#print axioms RTLLink.Spec.InductionTemplate.Count.wrapNext_lt
#print axioms RTLLink.Spec.InductionTemplate.Count.wrapNext_eq_mod
#print axioms RTLLink.Spec.InductionTemplate.Count.iterateWrap_lt
#print axioms RTLLink.Spec.InductionTemplate.Count.iterateWrap_eq_mod
#print axioms RTLLink.Spec.InductionTemplate.saturatingCounter_step_bound
#print axioms RTLLink.Spec.InductionTemplate.saturatingCounter_invariant
#print axioms RTLLink.Spec.InductionTemplate.saturatingCounter_all_push
#print axioms RTLLink.Spec.InductionTemplate.saturatingCounter_all_push_saturates
