/-! Independent reviewer mutant (issue #102): the SRAM read latch is dropped
    while the request is accepted. -/
set_option autoImplicit false

namespace RTLLink.Audit.IndepMutant

def bad_sram_latch (req : Bool) (ready : Bool) : Prop :=
  req = true ∧ ready = true

theorem indep_sram_read_latch_witness
    (req : Bool) (ready : Bool)
    (hreq : req = true) (hready : ready = false) :
    bad_sram_latch req ready := by
  simp [bad_sram_latch, hreq, hready]

end RTLLink.Audit.IndepMutant
