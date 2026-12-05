import RTLLink.Spec.ArbiterLiveness

/-!
# User specification: adapted OpenTitan `prim_arbiter_ppc`

`N = 4`, `EnDataPort = 0`.  The generated netlist model
(`RTLLink.Spec.Gen.PrimArbiterPpcN4`) is decoded into the hand-written
round-robin arbiter and transfers the liveness / grant-shape claims in
`RTLLink.Spec.ArbiterLiveness`.  This file pins the user-facing names.
-/

set_option autoImplicit false

namespace RTLLink.Example.PrimArbiterPpc

/-- Ports sampled at a clock edge. -/
abbrev Input := RTLLink.Protocol.ArbInput

/-- Ports driven from the registered state. -/
abbrev Output := RTLLink.Protocol.ArbOutput

/-- Generated state of this instance. -/
abbrev State := RTLLink.Spec.Gen.PrimArbiterPpcN4.GState

end RTLLink.Example.PrimArbiterPpc
