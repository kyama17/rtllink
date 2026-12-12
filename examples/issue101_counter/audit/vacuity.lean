import RTLLink.Spec.Gen.Issue101CounterEquiv

/-!
  Non-vacuity witnesses for the issue #101 independent-image equivalence.
  The headline must be instantiated at concrete states where both the reset
  and the increment branch actually fire; a proof that only holds when the
  counter never changes would be vacuous.
-/

set_option autoImplicit false

namespace Issue101CounterAudit

open RTLLink.Spec.Gen

def sInc : Counter.GState := ⟨0⟩
def iInc : Counter.Input := { clk := 0, en := 1, rst_n := 1 }
def sReset : Counter.GState := ⟨5⟩
def iReset : Counter.Input := { clk := 0, en := 1, rst_n := 0 }

/-- The increment branch is live: q goes from 0 to 1. -/
example : (Counter.step sInc iInc).r_q = 1 := by decide

/-- The reset branch is live: q goes from 5 to 0 even with en asserted. -/
example : (Counter.step sReset iReset).r_q = 0 := by decide

/-- The headline instantiates at the non-trivial increment witness. -/
example : issue101_counter_step_eq sInc iInc :=
  issue101_counter_step_eq sInc iInc

/-- The headline instantiates at the non-trivial reset witness. -/
example : issue101_counter_step_eq sReset iReset :=
  issue101_counter_step_eq sReset iReset

end Issue101CounterAudit
