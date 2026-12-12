import RTLLink.Spec.Gen.Issue101CounterEquiv

/-!
  Independent mutant (must FAIL typecheck), authored from the contract's
  nl_spec alone: a counter that ignores its synchronous reset and increments
  whenever en=1.  The pinned images clear q to 0 when rst_n=0, so the witness
  q=5, en=1, rst_n=0 kills it.
-/

set_option autoImplicit false

namespace Issue101CounterAudit

open RTLLink.Spec.Gen

def s : Counter.GState := ⟨5⟩
def i : Counter.Input := { clk := 0, en := 1, rst_n := 0 }

theorem indep_reset_ignored : (Counter.step s i).r_q = (6 : BitVec 4) := by
  decide

end Issue101CounterAudit
