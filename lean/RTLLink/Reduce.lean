import Mathlib
import Lean.Elab.Tactic
import RTLLink.Tactics

-- `decide +revert` enumerates the finite N=8 state/input space (131072
-- points); the default recursion depth is too small for that kernel reduction.
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-
TCB-free MetaM model reduction (issue #52, task `model-reduce-bench`).

The design is a *design reference only*: the algorithm is published in
ASIClib (commit `09e586d`, Apache-2.0).  No ASIClib code, import or Apache
text is vendored here; this is an independent RTLLink implementation.

Trust argument
--------------
`model_reduce` is an ordinary elaborator-time tactic.  It computes a smaller
term `t` and hands it to `MVarId.replaceTargetDefEq`, which builds a fresh
synthetic mvar for `t` and assigns the original goal an expected-type hint of
the old target.  The **kernel** rechecks that the old and new types are
definitionally equal; if the reduction were unsound, elaboration would fail.
The tactic therefore adds nothing to the trusted computing base: no axiom,
no proof holes, no `native_decide`, no `unsafe` cast, no bypass of the
kernel's definitional-equality checker.  `t` is a definitional unfolding of
the goal, never a weakened statement.

The three terminal stages of `cone_eq` are `with_reducible rfl`, then the
task-local primitive simplifier (the `hw_simp` attribute registered in
`RTLLink/Tactics.lean`), then kernel `decide +revert`.  Core
`bv_decide` was tried first and measured: in this toolchain it emits an
extra `_native.bv_decide.ax_1_5` axiom, which fires F3, so the contract's
fallback to `simp`/`decide` is taken.  `Nat.fold` is unfolded only if the goal
contains a `$pmux` marker; no image in scope has one, so that stage is inert
here.  `cells_simp` (ASIClib-specific) is unavailable and is not reproduced;
this gap is part of the documented contribution boundary.
-/

set_option autoImplicit false

namespace RTLLink.Core.ModelReduce

open Lean
open Lean.Meta
open Lean.Elab
open Lean.Elab.Tactic

/-- Goal-local memo table: reduced subexpressions are shared across the whole
`model_reduce` invocation and discarded when the tactic returns. -/
abbrev Memo := IO.Ref (Std.HashMap Expr Expr)

/-- Projection-first delayed head reduction.

* `Expr.proj` (and the elaborated projection-function application) is the
  only place where a structure is unfolded: the object is reduced to a
  constructor *at the projection head* and the requested field is taken.
  Nodes outside that dependency cone are untouched.
* A chain of nested `let`s is collected into an array and substituted once
  with `Expr.instantiateRev`; no repeated `instantiate1` (which would be
  quadratic in the length of the chain).
* Results are cached in the goal-local `IO.Ref (Std.HashMap Expr Expr)`. -/
partial def reduceExpr (memo : Memo) (stack : Array Name) (e : Expr) : MetaM Expr := do
  if let some v := (← memo.get).get? e then
    return v
  let result ←
    match e with
    | .mdata _ body => reduceExpr memo stack body
    | .letE _ _ value body _ =>
        -- Linear let telescoping: collect the chain, substituting earlier
        -- values into each later value, then substitute the whole chain once.
        let rec collect (cur : Expr) (vals : Array Expr) : MetaM (Array Expr × Expr) := do
          match cur with
          | .letE _ _ v b _ =>
              let v' := v.instantiateRev vals
              collect b (vals.push v')
          | _ => return (vals, cur)
        let (vals, final) ← collect e #[]
        reduceExpr memo stack (final.instantiateRev vals)
    | .proj ty i s => do
        let s' ← reduceExpr memo stack s
        let obj ← withTransparency TransparencyMode.default (whnf s')
        match (← constructorApp'? obj) with
        | some (v, args) =>
            let field := v.numParams + i
            if h : field < args.size then
              reduceExpr memo stack (args[field]'h)
            else
              return Expr.proj ty i s'
        | none => return Expr.proj ty i s'
    | .app f a => do
        let f' ← reduceExpr memo stack f
        let a' ← reduceExpr memo stack a
        let app := Expr.app f' a'
        -- Projection function application: unfold the object only here.
        match f' with
        | .const nm _ =>
            if let some info ← getProjectionFnInfo? nm then
              let obj ← withTransparency TransparencyMode.default (whnf a')
              match (← constructorApp'? obj) with
              | some (v, args) =>
                  let field := v.numParams + info.i
                  if h : field < args.size then
                    return ← reduceExpr memo stack (args[field]'h)
                  else
                    return app
              | none => return app
            -- Nodes outside the projection/let cone are left untouched: the
            -- generated model declarations are unfolded by `cone_eq`'s
            -- task-local `hw_simp` simplifier instead (see the link module).
            return app
        | _ => return app
    | .lam n ty body bi => do
        let ty' ← reduceExpr memo stack ty
        let body' ← reduceExpr memo stack body
        return Expr.lam n ty' body' bi
    | .forallE n ty body bi => do
        let ty' ← reduceExpr memo stack ty
        let body' ← reduceExpr memo stack body
        return Expr.forallE n ty' body' bi
    | _ => return e
  memo.modify (fun m => m.insert e result)
  return result

/-- `model_reduce`: replace the goal by its definitionally-equal reduced
form.  The kernel rechecks the replacement (`replaceTargetDefEq`); this
tactic is not in the TCB. -/
elab "model_reduce" : tactic => do
  withMainContext do
    let g ← getMainGoal
    let memo : Memo ← IO.mkRef {}
    let old ← g.getType
    let reduced ← reduceExpr memo #[] old
    let newGoal ← g.replaceTargetDefEq reduced
    replaceMainGoal [newGoal]

/-- Does the expression mention a `$pmux` cell marker?  In scope no image
does, so the `Nat.fold` terminal stage is inert; this check keeps the design
reference honest for future images that do contain `$pmux`. -/
private def hasPmux (e : Expr) : Bool :=
  let rec go (x : Expr) : Bool :=
    match x with
    | .const n _ => n.toString.contains "pmux"
    | .app f a => go f || go a
    | .lam _ t b _ => go t || go b
    | .forallE _ t b _ => go t || go b
    | .letE _ t v b _ => go t || go v || go b
    | .mdata _ b => go b
    | .proj _ _ b => go b
    | _ => false
  go e

/-- Try a terminal tactic, restoring the tactic state on failure. -/
private def tryTerminal (script : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  match (← observing? script) with
  | some _ => return true
  | none => restoreState s; return false

/-- `cone_eq`, three-stage terminal:

1. `with_reducible rfl`;
2. task-local primitive simplification (`hw_simp` is a registered simp
   attribute, in addition to the core `[simp]` set);
3. kernel `decide +revert` (F3 fallback: `bv_decide` adds an extra axiom
   in this toolchain, so it is not used in production proofs);
4. `Nat.fold` unfolding, only when a `$pmux` marker is present.

No `native_decide`, no proof hole, no axiom; an extra axiom fires F3 and kills
the affected proof at the audit gate, not here. -/
elab "cone_eq" : tactic => do
  withMainContext do
    let g ← getMainGoal
    let target ← g.getType
    -- Stage 1: definitional equality at reducible transparency.
    if ← tryTerminal (evalTactic (← `(tactic| with_reducible rfl; done))) then
      return
    -- Stage 2: task-local primitive simplification.  It need not close the
    -- goal; the following stages run on the simplified target.
    evalTactic (← `(tactic| simp [hw_simp, *]))
    if (← getGoals).isEmpty then
      return
    -- Residual implication whose premise contradicts a local hypothesis
    -- (e.g. `req = 0` under `hreq : req != 0`) closes here, before any
    -- enumeration of a function-typed variable.
    if ← tryTerminal (evalTactic (← `(tactic| intro h; contradiction; done))) then
      return
    -- Stage 3: kernel `decide +revert` (the F3 fallback).
    if ← tryTerminal (evalTactic (← `(tactic| decide +revert; done))) then
      return
    -- Stage 4: `Nat.fold` unfolding, only for a `$pmux` image (inert here).
    if hasPmux target then
      evalTactic (← `(tactic| simp [hw_simp, Nat.fold]))
      if ← tryTerminal (evalTactic (← `(tactic| intro h; contradiction; done))) then
        return
      if ← tryTerminal (evalTactic (← `(tactic| decide +revert; done))) then
        return
    throwError "cone_eq: no terminal stage closed the goal"

end RTLLink.Core.ModelReduce
