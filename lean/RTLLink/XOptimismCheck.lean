import RTLLink.XFreeRefinement

/-!
# A syntactic X-optimism checker for the four-state expression layer (issue #40)

On top of the frozen four-state expression semantics of
`RTLLink.XFreeRefinement`, this module defines a four-point abstract
domain

`Dom = {cst false, cst true, taint, top}`

with concretisation `gamma`, masking-aware transfer functions, and the
syntactic checker `taint e = absE e (fun _ => .taint)`.  The main theorem is

`taint_sound : taint e != .top -> forall rho, (forall n, XFree (rho n)) ->
               XFree (eval4 e rho)`

The environment hypothesis is mandatory: `taint (.var 0) = .taint` is accepted
but `eval4 (.var 0) rho` is `X` when `rho 0 = .x`.

The checker is deliberately *incomplete*: `taint (a | (x & a)) = .top` although
the expression is X-free for every Boolean `a` (`taint_conservative`).  A
`decide` classification of all expressions with at most five nodes splits the
3,558 expressions into 1,716 accepted and safe, 32 conservative, 0 unsound and
1,810 rejected and semantically unsafe.

Scope: expression layer only, one-bit values, no parser, no vectors, no
IEEE-conformant semantics, no X-optimism removal.  The soundness argument is
standard abstract interpretation; the content is the domain, the syntactic
merge rule, the witness and the finite classification.
-/

set_option autoImplicit false

namespace RTLLink.Spec

/-! ## The four-point domain -/

/-- The abstract domain: a known constant, a known bit of unknown value
(`taint`), or any four-state value (`top`, including `X`/`Z`). -/
inductive Dom where
  | cst : Bool → Dom
  | taint : Dom
  | top : Dom
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Injection of a Boolean into the four-state world. -/
def ofBool : Bool → FourState
  | true => .one
  | false => .zero

namespace Dom

/-- Concretisation.  `cst b` is the singleton `{ofBool b}`, `taint` is the
Boolean set `{0,1}`, and `top` is the full four-state set. -/
def gamma : Dom → FourState → Prop
  | .cst b, v => v = ofBool b
  | .taint, v => v = .zero ∨ v = .one
  | .top, _ => True

/-- Least upper bound in the four-point lattice. -/
def join : Dom → Dom → Dom
  | .top, _ => .top
  | _, .top => .top
  | .cst b, .cst b' => if b = b' then .cst b else .taint
  | .cst _, .taint => .taint
  | .taint, .cst _ => .taint
  | .taint, .taint => .taint

/-- A non-`top` domain element always denotes known bits. -/
theorem sound {d : Dom} {v : FourState} (h : gamma d v) (hne : d ≠ .top) :
    XFree v := by
  cases d with
  | cst b =>
      rw [gamma] at h
      subst h
      cases b
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  | taint =>
      rcases h with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  | top => exact absurd rfl hne

theorem join_left {d d' : Dom} {v : FourState} (h : gamma d v) :
    gamma (join d d') v := by
  cases d with
  | top => exact trivial
  | taint =>
      rcases h with rfl | rfl
      · cases d' <;> simp [join, gamma]
      · cases d' <;> simp [join, gamma]
  | cst b =>
      rcases h with rfl
      cases b
      · cases d' with
        | cst b' => cases b' <;> simp [join, gamma, ofBool]
        | taint => simp [join, gamma, ofBool]
        | top => simp [join, gamma, ofBool]
      · cases d' with
        | cst b' => cases b' <;> simp [join, gamma, ofBool]
        | taint => simp [join, gamma, ofBool]
        | top => simp [join, gamma, ofBool]

theorem join_right {d d' : Dom} {v : FourState} (h : gamma d' v) :
    gamma (join d d') v := by
  cases d with
  | top => exact trivial
  | taint =>
      cases d' with
      | top => exact trivial
      | taint => simpa [join] using h
      | cst b =>
          rcases h with rfl
          cases b <;> simp [join, gamma, ofBool]
  | cst b =>
      cases d' with
      | top => exact trivial
      | taint =>
          rcases h with rfl | rfl <;> cases b <;> simp [join, gamma]
      | cst b' =>
          rcases h with rfl
          cases b' <;> cases b <;> simp [join, gamma, ofBool]

end Dom

/-! ## Transfer functions

The `and`/`or` tables are the masking-aware set images (`0 & X = 0`,
`1 | X = 1`).  `muxA` carries a *syntactic* branch-equality flag: when the
condition may be `X`/`Z`, the LRM merge returns a branch only when the two
branch expressions are syntactically equal.  Equality of abstract values is
not enough, because two `taint` values may denote different bits. -/

/-- Masking-aware AND on the four-point domain. -/
def andA : Dom → Dom → Dom
  | .cst false, _ => .cst false
  | _, .cst false => .cst false
  | .cst true, d => d
  | d, .cst true => d
  | .taint, .taint => .taint
  | _, _ => .top

/-- Masking-aware OR on the four-point domain. -/
def orA : Dom → Dom → Dom
  | .cst true, _ => .cst true
  | _, .cst true => .cst true
  | .cst false, d => d
  | d, .cst false => d
  | .taint, .taint => .taint
  | _, _ => .top

/-- NOT on the four-point domain. -/
def notA : Dom → Dom
  | .cst b => .cst (!b)
  | .taint => .taint
  | .top => .top

/-- Merge of two branch values when the condition may be `X`/`Z` and the
branches are *not* syntactically equal: a constant only when both branches are
the same constant, otherwise `top`. -/
def muxTop : Dom → Dom → Dom
  | .cst b, .cst b' => if b = b' then .cst b else .top
  | _, _ => .top

/-- The `mux` transfer.  `same` is the syntactic equality flag of the two
branch expressions (`Expr.eq`), not equality of abstract values. -/
def muxA : Dom → Dom → Dom → Bool → Dom
  | .cst false, _, f, _ => f
  | .cst true, t, _, _ => t
  | .taint, t, f, _ => Dom.join t f
  | .top, t, _, true => t
  | .top, t, f, false => muxTop t f
/-! ## Transfer soundness -/

theorem andA_sound {aA bA : Dom} {a b : FourState}
    (ha : Dom.gamma aA a) (hb : Dom.gamma bA b) :
    Dom.gamma (andA aA bA) (and4 a b) := by
  cases aA with
  | cst ba =>
      cases ba
      · -- `a = 0`
        rcases ha with rfl
        cases bA <;> simp [andA, and4, Dom.gamma, ofBool]
      · -- `a = 1`
        rcases ha with rfl
        cases bA with
        | cst bb => rcases hb with rfl; cases bb <;> simp [andA, and4, Dom.gamma, ofBool]
        | taint => rcases hb with rfl | rfl <;> simp [andA, and4, Dom.gamma, ofBool]
        | top => exact trivial
  | taint =>
      cases bA with
      | cst bb =>
          cases bb
          · rcases hb with rfl
            rcases ha with rfl | rfl <;> simp [andA, and4, Dom.gamma, ofBool]
          · rcases hb with rfl
            rcases ha with rfl | rfl <;> simp [andA, and4, Dom.gamma, ofBool]
      | taint =>
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            simp [andA, and4, Dom.gamma]
      | top => exact trivial
  | top =>
      cases bA with
      | cst bb => rcases hb with rfl; cases a <;> cases bb <;> simp [andA, and4, Dom.gamma, ofBool]
      | taint => exact trivial
      | top => exact trivial

theorem orA_sound {aA bA : Dom} {a b : FourState}
    (ha : Dom.gamma aA a) (hb : Dom.gamma bA b) :
    Dom.gamma (orA aA bA) (or4 a b) := by
  cases aA with
  | cst ba =>
      cases ba
      · -- `a = 0`
        rcases ha with rfl
        cases bA with
        | cst bb => rcases hb with rfl; cases bb <;> simp [orA, or4, Dom.gamma, ofBool]
        | taint => rcases hb with rfl | rfl <;> simp [orA, or4, Dom.gamma, ofBool]
        | top => exact trivial
      · -- `a = 1`
        rcases ha with rfl
        cases bA <;> simp [orA, or4, Dom.gamma, ofBool]
  | taint =>
      cases bA with
      | cst bb =>
          cases bb
          · rcases hb with rfl
            rcases ha with rfl | rfl <;> simp [orA, or4, Dom.gamma, ofBool]
          · rcases hb with rfl
            rcases ha with rfl | rfl <;> simp [orA, or4, Dom.gamma, ofBool]
      | taint =>
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            simp [orA, or4, Dom.gamma]
      | top => exact trivial
  | top =>
      cases bA with
      | cst bb => rcases hb with rfl; cases a <;> cases bb <;> simp [orA, or4, Dom.gamma, ofBool]
      | taint => exact trivial
      | top => exact trivial

theorem notA_sound {aA : Dom} {a : FourState} (ha : Dom.gamma aA a) :
    Dom.gamma (notA aA) (not4 a) := by
  cases aA with
  | cst b =>
      rcases ha with rfl
      cases b <;> simp [notA, not4, Dom.gamma, ofBool]
  | taint =>
      rcases ha with rfl | rfl <;> simp [notA, not4, Dom.gamma]
  | top => exact trivial

/-- `muxTop` is a sound over-approximation of its left branch. -/
theorem muxTop_left {tA fA : Dom} {t : FourState} (ht : Dom.gamma tA t) :
    Dom.gamma (muxTop tA fA) t := by
  cases tA with
  | cst b =>
      cases fA with
      | cst b' =>
          by_cases h : b = b'
          · subst h
            simpa [muxTop, Dom.gamma] using ht
          · simp [muxTop, h, Dom.gamma]
      | taint => simp [muxTop, Dom.gamma]
      | top => simp [muxTop, Dom.gamma]
  | taint => cases fA <;> simp [muxTop, Dom.gamma]
  | top => cases fA <;> simp [muxTop, Dom.gamma]

/-- `muxTop` is a sound over-approximation of its right branch. -/
theorem muxTop_right {tA fA : Dom} {f : FourState} (hf : Dom.gamma fA f) :
    Dom.gamma (muxTop tA fA) f := by
  cases tA with
  | cst b =>
      cases fA with
      | cst b' =>
          by_cases h : b = b'
          · subst h
            simpa [muxTop, Dom.gamma] using hf
          · simp [muxTop, h, Dom.gamma]
      | taint => simp [muxTop, Dom.gamma]
      | top => simp [muxTop, Dom.gamma]
  | taint => cases fA <;> simp [muxTop, Dom.gamma]
  | top => cases fA <;> simp [muxTop, Dom.gamma]

/-- `muxTop` is sound for a common branch value. -/
theorem muxTop_same {tA fA : Dom} {v : FourState}
    (ht : Dom.gamma tA v) (hf : Dom.gamma fA v) :
    Dom.gamma (muxTop tA fA) v := by
  cases tA with
  | cst b =>
      cases fA with
      | cst b' =>
          by_cases h : b = b'
          · subst h
            simpa [muxTop, Dom.gamma] using ht
          · simp [muxTop, h, Dom.gamma]
      | taint => simp [muxTop, Dom.gamma]
      | top => simp [muxTop, Dom.gamma]
  | taint => cases fA <;> simp [muxTop, Dom.gamma]
  | top => cases fA <;> simp [muxTop, Dom.gamma]

/-- If the two concrete branch values differ, `muxTop` cannot be a constant. -/
theorem muxTop_eq_top {tA fA : Dom} {t f : FourState}
    (ht : Dom.gamma tA t) (hf : Dom.gamma fA f) (h : t ≠ f) :
    muxTop tA fA = .top := by
  cases tA with
  | cst b =>
      cases fA with
      | cst b' =>
          by_cases hb : b = b'
          · exfalso
            apply h
            rw [Dom.gamma] at ht hf
            rw [ht, hf, hb]
          · simp [muxTop, hb]
      | taint => simp [muxTop]
      | top => simp [muxTop]
  | taint => cases fA <;> simp [muxTop]
  | top => cases fA <;> simp [muxTop]

/-- Merging equal branches is the identity. -/
theorem mux4_same (c t : FourState) : mux4 c t t = t := by
  cases c <;> simp [mux4]

theorem muxA_sound {cA tA fA : Dom} {c t f : FourState} {same : Bool}
    (hsame : same = true → t = f)
    (hc : Dom.gamma cA c) (ht : Dom.gamma tA t) (hf : Dom.gamma fA f) :
    Dom.gamma (muxA cA tA fA same) (mux4 c t f) := by
  cases cA with
  | cst b =>
      cases b
      · -- condition `0`
        rcases hc with rfl
        simpa [muxA, mux4, ofBool] using hf
      · -- condition `1`
        rcases hc with rfl
        simpa [muxA, mux4, ofBool] using ht
  | taint =>
      rcases hc with rfl | rfl
      · simpa [muxA, mux4, ofBool] using Dom.join_right (d := tA) hf
      · simpa [muxA, mux4, ofBool] using Dom.join_left (d' := fA) ht
  | top =>
      cases same with
      | true =>
          have htf : t = f := hsame rfl
          subst htf
          rw [mux4_same]
          simpa [muxA] using ht
      | false =>
          by_cases htf : t = f
          · subst htf
            rw [mux4_same]
            simpa [muxA] using muxTop_same ht hf
          · have htop : muxTop tA fA = .top := muxTop_eq_top ht hf htf
            have hm : muxA .top tA fA false = .top := by simp [muxA, htop]
            rw [hm]
            cases c <;> simp [Dom.gamma]

/-! ## Syntactic equality of expressions

The frozen `Expr` has no `DecidableEq`; adding an instance downstream would
change the frozen type's instance surface.  We therefore define a small
syntactic equality and prove it correct.  It is the only syntactic operation
used by the checker. -/

namespace Expr

/-- Structural equality of expressions. -/
def eq : Expr → Expr → Bool
  | .lit a, .lit b => a = b
  | .var m, .var n => m = n
  | .and a b, .and c d => eq a c && eq b d
  | .or a b, .or c d => eq a c && eq b d
  | .not a, .not b => eq a b
  | .mux a b c, .mux d e f => eq a d && eq b e && eq c f
  | _, _ => false

theorem eq_iff (a : Expr) : ∀ b, eq a b = true ↔ a = b := by
  induction a with
  | lit v =>
      intro b
      cases b <;> simp [eq]
  | var n =>
      intro b
      cases b <;> simp [eq]
  | and a1 a2 ih1 ih2 =>
      intro b
      cases b <;> simp [eq, ih1, ih2]
  | or a1 a2 ih1 ih2 =>
      intro b
      cases b <;> simp [eq, ih1, ih2]
  | not a ih =>
      intro b
      cases b <;> simp [eq, ih]
  | mux c t f ihc iht ihf =>
      intro b
      cases b <;> simp [eq, ihc, iht, ihf, and_assoc]

end Expr

/-! ## Abstract evaluation and soundness -/

/-- Abstract evaluation of an expression over an abstract environment. -/
def absE : Expr → (Nat → Dom) → Dom
  | .lit .zero, _ => .cst false
  | .lit .one, _ => .cst true
  | .lit _, _ => .top
  | .var n, ρA => ρA n
  | .and a b, ρA => andA (absE a ρA) (absE b ρA)
  | .or a b, ρA => orA (absE a ρA) (absE b ρA)
  | .not a, ρA => notA (absE a ρA)
  | .mux c t f, ρA =>
      muxA (absE c ρA) (absE t ρA) (absE f ρA) (Expr.eq t f)

/-- The X-optimism checker: every variable is assumed Boolean (`taint`). -/
def taint (e : Expr) : Dom := absE e (fun _ => .taint)

/-- Abstract evaluation is sound for every concretely X-free environment. -/
theorem absE_sound (e : Expr) (ρ : Nat → FourState) (ρA : Nat → Dom)
    (hρ : ∀ n, Dom.gamma (ρA n) (ρ n)) :
    Dom.gamma (absE e ρA) (eval4 e ρ) := by
  induction e generalizing ρA with
  | lit v =>
      cases v <;> simp [absE, eval4, Dom.gamma, ofBool]
  | var n => exact hρ n
  | and a b iha ihb => exact andA_sound (iha ρA hρ) (ihb ρA hρ)
  | or a b iha ihb => exact orA_sound (iha ρA hρ) (ihb ρA hρ)
  | not a ih => exact notA_sound (ih ρA hρ)
  | mux c t f ihc iht ihf =>
      exact muxA_sound (same := Expr.eq t f)
        (fun h => by rw [(Expr.eq_iff t f).mp h]) (ihc ρA hρ) (iht ρA hρ) (ihf ρA hρ)

/-- **Soundness of the checker.**  If the checker does not return `top`, then
the expression evaluates to an X-free value under every X-free environment.
The environment hypothesis is mandatory: `taint (.var 0) = .taint` is accepted,
but the result is `X` when `ρ 0 = .x`. -/
theorem taint_sound (e : Expr) (ρ : Nat → FourState)
    (hρ : ∀ n, XFree (ρ n)) (h : taint e ≠ Dom.top) :
    XFree (eval4 e ρ) := by
  refine Dom.sound (d := taint e) ?_ h
  refine absE_sound e ρ (fun _ => .taint) ?_
  intro n
  rcases hρ n with ⟨b, hb⟩
  rw [eq_of_alpha_eq_some hb]
  cases b <;> simp [Dom.gamma]

/-! ## The conservativeness witness -/

/-- The correlation witness `a | (x & a)`.  It is X-free for every Boolean
`a`, but the checker loses the correlation between the two occurrences of `a`.
-/
def corrWitness : Expr :=
  .or (.var 0) (.and (.lit .x) (.var 0))

/-- The checker rejects the witness although the expression is X-free for every
Boolean value of `var 0`. -/
theorem taint_conservative :
    taint corrWitness = .top ∧
    ∀ a : Bool, XFree (eval4 corrWitness
      (fun n => if n = 0 then ofBool a else .zero)) := by
  constructor
  · decide
  · intro a
    cases a
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-! ## Finite classification

`allExprs` enumerates every expression with at most five nodes over the four
literals and two variables.  The enumerator is structural (no well-founded
recursion), so the kernel can reduce it for `decide`. -/

/-- The six leaves: four literals and two variables. -/
def leaves : List Expr :=
  [.lit .zero, .lit .one, .lit .x, .lit .z, .var 0, .var 1]

/-- Expressions of exactly size `s`, given the lists of smaller sizes.  `prev`
holds the lists of sizes `1, …, s-1`; the operator children of a size-`s`
expression sum to `s - 1`. -/
def exprsOfSizeList (prev : List (List Expr)) : Nat → List Expr
  | 0 => []
  | 1 => leaves
  | s + 2 =>
      let get := fun k => prev.getD (k - 1) []
      (get (s + 1)).map .not ++
      (List.range s).flatMap (fun i =>
        (get (i + 1)).flatMap (fun a =>
          (get (s - i)).flatMap (fun b => [.and a b, .or a b]))) ++
      (List.range (s - 1)).flatMap (fun i =>
        (List.range (s - 1 - i)).flatMap (fun j =>
          (get (i + 1)).flatMap (fun c =>
            (get (j + 1)).flatMap (fun t =>
              (get (s - 1 - i - j)).map (fun f => .mux c t f)))))

/-- The lists of expressions of sizes `1, …, n`. -/
def exprsUpTo : Nat → List (List Expr)
  | 0 => []
  | n + 1 =>
      let prev := exprsUpTo n
      prev ++ [exprsOfSizeList prev (n + 1)]

/-- All expressions with at most five nodes. -/
def allExprs : List Expr := (exprsUpTo 5).flatten

/-- The Boolean environment used by the semantic oracle: `var 0`/`var 1` take
the given Booleans, all other variables are `0`. -/
def env2 (b0 b1 : Bool) : Nat → FourState
  | 0 => ofBool b0
  | 1 => ofBool b1
  | _ => .zero

/-- Boolean X-freedom test. -/
def xfreeB : FourState → Bool
  | .zero => true
  | .one => true
  | _ => false

/-- Semantic safety oracle: the expression is X-free under all four Boolean
assignments of its two variables. -/
def oracleSafe (e : Expr) : Bool :=
  [true, false].all (fun b0 =>
    [true, false].all (fun b1 => xfreeB (eval4 e (env2 b0 b1))))

/-- Boolean acceptance test. -/
def acceptedB (e : Expr) : Bool := taint e != .top

def acceptedExprs : List Expr := allExprs.filter acceptedB

def rejectedExprs : List Expr := allExprs.filter (fun e => !acceptedB e)

def conservativeExprs : List Expr :=
  allExprs.filter (fun e => !acceptedB e && oracleSafe e)

def unsoundExprs : List Expr :=
  allExprs.filter (fun e => acceptedB e && !oracleSafe e)

/-- Rejected expressions that are also semantically unsafe (both reject). -/
def rejectedUnsafeExprs : List Expr :=
  allExprs.filter (fun e => !acceptedB e && !oracleSafe e)

/-! ## The classification table

These are kernel `decide` proofs (no `native_decide`, hence no
`Lean.ofReduceBool` axiom).  The kernel reduction of the 3,558-element
enumerator needs a larger recursion depth than the default. -/

set_option maxRecDepth 1000000 in
theorem allExprs_length : allExprs.length = 3558 := by decide

set_option maxRecDepth 1000000 in
theorem acceptedExprs_length : acceptedExprs.length = 1716 := by decide

set_option maxRecDepth 1000000 in
theorem conservativeExprs_length : conservativeExprs.length = 32 := by decide

set_option maxRecDepth 1000000 in
theorem unsoundExprs_length : unsoundExprs.length = 0 := by decide

set_option maxRecDepth 1000000 in
theorem rejectedExprs_length : rejectedExprs.length = 1842 := by decide

set_option maxRecDepth 1000000 in
theorem rejectedUnsafeExprs_length : rejectedUnsafeExprs.length = 1810 := by
  decide

/-- The classification table: 3,558 expressions with at most five nodes split
into 1,716 accepted and safe, 32 conservative, 0 unsound and 1,810 both
rejected. -/
theorem classification_counts :
    allExprs.length = 3558 ∧
    acceptedExprs.length = 1716 ∧
    conservativeExprs.length = 32 ∧
    unsoundExprs.length = 0 ∧
    rejectedExprs.length = 1842 ∧
    rejectedUnsafeExprs.length = 1810 :=
  ⟨allExprs_length, acceptedExprs_length, conservativeExprs_length,
    unsoundExprs_length, rejectedExprs_length, rejectedUnsafeExprs_length⟩

end RTLLink.Spec
