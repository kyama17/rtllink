/-! Independent reviewer mutant (issue #102): the SPI ready gate is inverted. -/
set_option autoImplicit false

namespace RTLLink.Audit.IndepMutant

def bad_spi_ready_gate (req : Bool) (ready : Bool) : Prop :=
  req = true ∧ ready = true

theorem indep_spi_ready_gate_witness
    (req : Bool) (ready : Bool)
    (hreq : req = true) (hready : ready = false) :
    bad_spi_ready_gate req ready := by
  simp [bad_spi_ready_gate, hreq, hready]

end RTLLink.Audit.IndepMutant
