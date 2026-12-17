import RTLLink.Spec.InductionTemplate
import RTLLink.Spec.Gen.Issue101CounterEquiv

/-!
# Additive applications of the induction templates (issue #165 item 2)

The concrete two-image `issue101_counter` proof (`Issue101CounterEquiv`) is
untouched and its SHA-256 pin in `examples/issue101_counter/evidence/lean/`
stays valid.  This module only *imports* its checked
`init`/`step`/`out` equalities and packages them as a one-step `Refinement`
between two `System`s, then uses `InductionTemplate.Refinement.run` /
`runList` / `eval_eq` to derive arbitrary-length stream and finite-list trace
statements.

This is a re-derivation of existing mathematical content through the
reusable pattern, not a new equivalence claim and not a parameter
generalization of the concrete 4-bit model.  No new axiom, `sorry`,
`native_decide`, or `bv_decide` is used.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace RTLLink.Spec.InductionApplications

open RTLLink.Spec.Gen
open RTLLink.Spec.InductionTemplate
open RTLLink.Spec.Gen.Issue101CounterEquiv

/-- Image A (yosys `read_verilog`) of the unmodified counter as a `System`. -/
def counterYosys : System Counter.GState Counter.Input Counter.Output where
  init := Counter.init
  step := Counter.step
  out := Counter.out

/-- Image B (yosys-slang `read_slang`) of the unmodified counter as a `System`. -/
def counterSlang :
    System CounterSlang.GState CounterSlang.Input CounterSlang.Output where
  init := CounterSlang.init
  step := CounterSlang.step
  out := CounterSlang.out

/-- The one-step state relation is the field-wise bridge equality from the
existing proof. -/
def counterRel (a : Counter.GState) (b : CounterSlang.GState) : Prop :=
  toSlangState a = b

/-- Input mapping between the two emitted models. -/
def counterInMap : Counter.Input → CounterSlang.Input :=
  toSlangInput

/-- Output mapping between the two emitted models. -/
def counterOutMap : Counter.Output → CounterSlang.Output :=
  fun o => { q := o.q }

/-- **One-step obligation only**: init, step and out are proved separately
from the existing `Issue101CounterEquiv` lemmas.  No induction over time is
performed here. -/
theorem counter_refinement :
    Refinement counterYosys counterSlang counterRel
      counterInMap counterOutMap := by
  refine ⟨?_, ?_, ?_⟩
  · exact issue101_counter_init_eq
  · intro a b ia hab
    rw [← hab]
    exact issue101_counter_step_eq a ia
  · intro a b ia hab
    rw [← hab]
    have h := issue101_counter_out_eq a ia
    change ({ q := (Counter.out a ia).q } : CounterSlang.Output) =
      CounterSlang.out (toSlangState a) (toSlangInput ia)
    rw [h]

/-- Template result: arbitrary-cycle state refinement for every input stream. -/
theorem counter_run_refinement (inp : Nat → Counter.Input) (n : Nat) :
    counterRel (counterYosys.run inp n)
      (counterSlang.run (fun t => counterInMap (inp t)) n) :=
  counter_refinement.run inp n

/-- The same statement with the relation unfolded to equality. -/
theorem counter_trace_refinement (inp : Nat → Counter.Input) (n : Nat) :
    toSlangState (counterYosys.run inp n) =
      counterSlang.run (fun t => counterInMap (inp t)) n :=
  counter_run_refinement inp n

/-- Template result: arbitrary finite input-list refinement. -/
theorem counter_finite_trace_refinement (xs : List Counter.Input) :
    toSlangState (counterYosys.runList xs) =
      counterSlang.runList (xs.map counterInMap) :=
  counter_refinement.runList xs

/-- Template result: mapped output equality at every cycle. -/
theorem counter_eval_eq (inp : Nat → Counter.Input) (n : Nat) :
    counterOutMap (counterYosys.eval inp n) =
      counterSlang.eval (fun t => counterInMap (inp t)) n :=
  counter_refinement.eval_eq inp n

end RTLLink.Spec.InductionApplications

#print axioms RTLLink.Spec.InductionApplications.counter_refinement
#print axioms RTLLink.Spec.InductionApplications.counter_run_refinement
#print axioms RTLLink.Spec.InductionApplications.counter_trace_refinement
#print axioms RTLLink.Spec.InductionApplications.counter_finite_trace_refinement
#print axioms RTLLink.Spec.InductionApplications.counter_eval_eq
