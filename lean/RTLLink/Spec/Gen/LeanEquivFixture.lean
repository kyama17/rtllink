/-!
  Fixture proof for issue #62 (Phase C): `GenA.step ~ GenB.step` at the
  observed step/out boundary.

  **This is a fixture, not a second-independent-image equivalence claim.**
  The repository has no second Yosys JSON image with the same RTL and the same
  parameters as a pinned example (`prim_arbiter_wide`'s two images differ in
  N / EnDataPort / DW).  Both models below are therefore emitted from the same
  pinned JSON by the same emitter: `stepA` is the current generated model and
  `stepB` stands in for a second emission of that model.  The theorem is
  kernel-typechecked, but it does not exercise an independent generation path,
  patch, shim or Yosys version.

  A real `GenB` needs a re-pin of a genuinely independent same-config image and
  a replacement theorem file; until then every manifest carrying this module
  records `proof_kind = "fixture"` and docs/SIGNOFF.md states the limitation.
-/

set_option autoImplicit false

namespace RTLLink.Spec.Gen.LeanEquivFixture

/-- Fixture state: one observable storage bit. -/
abbrev State := Bool

/-- Fixture input: one primary input bit. -/
abbrev Input := Bool

/-- Model A, as emitted from the pinned image. -/
def stepA (s : State) (i : Input) : State := Bool.xor s i

/-- Model B, emitted again from the same image (fixture stand-in for GenB). -/
def stepB (s : State) (i : Input) : State := Bool.xor s i

/-- The observation of a state at the output boundary. -/
def out (s : State) : Bool := s

/-- Kernel-typechecked equivalence of the two fixture models at step/out. -/
theorem genA_step_eq_genB_step :
    ∀ s i, out (stepA s i) = out (stepB s i) := by
  intro s i
  rfl

end RTLLink.Spec.Gen.LeanEquivFixture
