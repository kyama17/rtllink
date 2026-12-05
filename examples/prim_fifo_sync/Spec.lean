import RTLLink.Spec.PrimFifoLink

/-!
# User specification: adapted OpenTitan `prim_fifo_sync`

`Depth = 2`, `Width = 8`, `Pass = 0`, `Secure = 0`, `NeverClears = 0`,
`clr_i = 0`.  The claim is invariant-relative: after reset deassertion and
warm-up, the generated netlist model (``RTLLink.Spec.Gen.PrimFifoD2``) decodes
to the hand-written FIFO model and abstracts to the list-based
``RTLLink.Protocol.fifoCircuit``.  All proof obligations live in the library;
this file pins the user-facing names so a design change cannot silently
retarget the claim.
-/

set_option autoImplicit false

namespace RTLLink.Example.PrimFifoSync

/-- Ports sampled at a clock edge. -/
abbrev Input := RTLLink.Protocol.FifoInput (BitVec 8)

/-- Ports driven from the registered state. -/
abbrev Output := RTLLink.Protocol.FifoOutput (BitVec 8)

/-- Generated state of this instance. -/
abbrev State := RTLLink.Spec.Gen.PrimFifoD2.GState

end RTLLink.Example.PrimFifoSync
