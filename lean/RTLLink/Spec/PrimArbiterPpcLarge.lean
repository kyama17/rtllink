import RTLLink.Spec.PrimArbiterPpcEdp1Link
import RTLLink.Spec.PrimArbiterPpcN8MaskLink
import RTLLink.Spec.PrimArbiterPpcN8GntLink
import RTLLink.Spec.PrimArbiterPpcN8IdxGntLink
import RTLLink.Spec.PrimArbiterPpcN8BackpressureLink

/-
Frozen facade module for the larger-parameter `prim_arbiter_ppc` links
(issue #52, task `model-reduce-bench`).  The nine regression theorems live in
the submodule files (same namespace `RTLLink.Spec`), split so that each
kernel `decide +revert` proof is elaborated in its own process (the host has
7.6 GiB RAM and a single combined module was OOM-killed).

Scope: concrete one-step laws at N=4/EDP=1/DW=8 and N=8/EDP=0/DW=32;
generated modules are byte-reproducible from the pinned Yosys 0.71 JSONs; the
baseline N=4/EDP=0 path and its seven theorems are unchanged.  The kernel is
the only acceptance gate; `#print axioms` footprints are in
`scripts/check_axioms.lean`, and the documented STUCK finding for the frozen
full-word EDP=1 datapath law is in `research/tasks/model-reduce-bench/notes.md`.
-/
