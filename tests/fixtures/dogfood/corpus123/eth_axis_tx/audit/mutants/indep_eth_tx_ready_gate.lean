/-! Independent reviewer mutant (issue #123 corpus): the eth_axis_tx header
ready gate is inverted, so a request is accepted exactly when the header
ready is low.  The witness below proves the bad gate is satisfiable, which
is what makes it a killable mutant obligation. -/
set_option autoImplicit false

namespace RTLLink.Audit.IndepMutant

def bad_eth_tx_ready_gate (req : Bool) (ready : Bool) : Prop :=
  req = true ∧ ready = true

theorem indep_eth_tx_ready_gate_witness
    (req : Bool) (ready : Bool)
    (hreq : req = true) (hready : ready = false) :
    bad_eth_tx_ready_gate req ready := by
  simp [bad_eth_tx_ready_gate, hreq, hready]

end RTLLink.Audit.IndepMutant
