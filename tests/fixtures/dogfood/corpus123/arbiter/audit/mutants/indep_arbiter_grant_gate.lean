/-! Independent reviewer mutant (issue #123 corpus): the arbiter grant gate
is inverted, so a request is granted exactly when grant_valid is low.  The
witness below proves the bad gate is satisfiable, which is what makes it a
killable mutant obligation. -/
set_option autoImplicit false

namespace RTLLink.Audit.IndepMutant

def bad_arbiter_grant_gate (req : Bool) (ready : Bool) : Prop :=
  req = true ∧ ready = true

theorem indep_arbiter_grant_gate_witness
    (req : Bool) (ready : Bool)
    (hreq : req = true) (hready : ready = false) :
    bad_arbiter_grant_gate req ready := by
  simp [bad_arbiter_grant_gate, hreq, hready]

end RTLLink.Audit.IndepMutant
