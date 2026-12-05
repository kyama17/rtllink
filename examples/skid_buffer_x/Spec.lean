import RTLLink.XVal

/-!
# User specification: Stateful X detector for the skid buffer

Four-valued one-bit state `XState = { reg, underRst, muxX }`, the sticky X hold
`xStep` / `xRun`, the conservative detector `xDet` with domain `Dom`, and the
control-mux transfer `xMux`.  The concrete X-optimism false-positive witness
(X select over two equal known branches) is recorded by `rtllink xcheck` and
rendered as a VCD waveform.
-/

set_option autoImplicit false

namespace RTLLink.Example.SkidBufferX

/-- Four-valued register state of the detector. -/
abbrev State := RTLLink.Spec.XState

/-- Abstract verdict domain. -/
abbrev Verdict := RTLLink.Spec.Dom

end RTLLink.Example.SkidBufferX
