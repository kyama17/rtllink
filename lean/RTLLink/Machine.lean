/-!
# Shallow one-clock RTL transition systems

This is the V1 template of the RTL-link plan (`docs/rtl_link_plan.md` §3): a
shallow, one-clock semantics of a synchronous RTL block, with

* `init` — the post-reset state,
* `step` — the register update at a clock edge,
* `out` — the combinational output, **Mealy-shaped** (`σ → ι → ο`); the Moore
  special case is `fun s _ => o s`,
* `inv` — the reachability invariant that the RTL link needs.

`run` is the state trajectory and `obs` the observation trajectory.  The
generic invariant induction `Rtl.inv_holds` is the only proof principle in this
file.

Scope: one clock, 2-state values, no X/Z, no delays, no hierarchy.  Nothing here
claims anything about synthesis; the instance modules relate a hand-written
transcription of the reference RTL source to an abstract circuit.
-/

set_option autoImplicit false

namespace RTLLink.Spec

universe u

/-- A shallow one-clock RTL transition system with a Mealy output and a
reachability invariant. -/
structure Rtl (σ : Type u) (ι : Type u) (ο : Type u) where
  /-- Post-reset state. -/
  init : σ
  /-- Register update at a clock edge. -/
  step : σ → ι → σ
  /-- Combinational output.  Mealy: it may depend on the current input. -/
  out : σ → ι → ο
  /-- Reachability invariant. -/
  inv : σ → Prop

namespace Rtl

variable {σ ι ο : Type u}

/-- State trajectory: `run R inp t` is the state after `t` clock edges. -/
def run (R : Rtl σ ι ο) (inp : Nat → ι) : Nat → σ
  | 0 => R.init
  | t + 1 => R.step (R.run inp t) (inp t)

@[simp] theorem run_zero (R : Rtl σ ι ο) (inp : Nat → ι) : R.run inp 0 = R.init := rfl

@[simp] theorem run_succ (R : Rtl σ ι ο) (inp : Nat → ι) (t : Nat) :
    R.run inp (t + 1) = R.step (R.run inp t) (inp t) := rfl

/-- Observation trajectory.  The output may depend on the current input
(Mealy); a Moore circuit ignores it. -/
def obs (R : Rtl σ ι ο) (inp : Nat → ι) (t : Nat) : ο :=
  R.out (R.run inp t) (inp t)

/-- Temporal induction principle for the reachability invariant. -/
theorem inv_holds (R : Rtl σ ι ο) (hinit : R.inv R.init)
    (hstep : ∀ s i, R.inv s → R.inv (R.step s i)) (inp : Nat → ι) :
    ∀ t, R.inv (R.run inp t)
  | 0 => hinit
  | t + 1 => hstep _ _ (inv_holds R hinit hstep inp t)

end Rtl

end RTLLink.Spec
