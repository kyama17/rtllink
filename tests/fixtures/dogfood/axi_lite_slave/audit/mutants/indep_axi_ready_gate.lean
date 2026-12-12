/-! Independent reviewer mutant (issue #102): the ready gate is inverted.
    `req_i` asserted with `ready_i` deasserted must make this obligation fail. -/
set_option autoImplicit false

namespace RTLLink.Audit.IndepMutant

def bad_axi_ready_gate (req : Bool) (ready : Bool) : Prop :=
  req = true ∧ ready = true

theorem indep_axi_ready_gate_witness
    (req : Bool) (ready : Bool)
    (hreq : req = true) (hready : ready = false) :
    bad_axi_ready_gate req ready := by
  simp [bad_axi_ready_gate, hreq, hready]

end RTLLink.Audit.IndepMutant
