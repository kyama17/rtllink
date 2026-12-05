import RTLLink.Spec.CdcFifoAsync

/-!
# User specification: adapted OpenTitan `prim_fifo_async`

`Depth = 4`, `Width = 8`, two clocks.  The generated model
(`RTLLink.Spec.Gen.PrimFifoAsyncD4W8`) is connected to the nondeterministic
two-stage synchroniser semantics in `RTLLink.Spec.PrimFifoAsyncModel` and the
Gray-code CDC lemmas in `RTLLink.Spec.CdcFifoAsync`.  This file pins the
user-facing names.
-/

set_option autoImplicit false

namespace RTLLink.Example.PrimFifoAsync

/-- Generated state (write pointer, read pointer and sync flops). -/
abbrev State := RTLLink.Spec.Gen.PrimFifoAsyncD4W8.GState

/-- Payload word. -/
abbrev Data := BitVec 8

end RTLLink.Example.PrimFifoAsync
