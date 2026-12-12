import RTLLink.Spec.Gen.Issue101CounterEquiv

/-!
  Implementer mutant (must FAIL typecheck): the counter holds q when en=1
  and rst_n=1.  The pinned images increment instead, so the concrete witness
  q=0, en=1, rst_n=1 kills it.
-/

set_option autoImplicit false

namespace Issue101CounterAudit

open RTLLink.Spec.Gen

def s : Counter.GState := ⟨0⟩
def i : Counter.Input := { clk := 0, en := 1, rst_n := 1 }

theorem mut_no_increment : (Counter.step s i).r_q = (0 : BitVec 4) := by
  decide

end Issue101CounterAudit
