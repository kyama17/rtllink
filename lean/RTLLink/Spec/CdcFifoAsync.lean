import Lean.Elab.Tactic.Omega
import RTLLink.Protocol.CdcFifo
import RTLLink.Spec.Gen.PrimFifoAsyncD4W8
import RTLLink.Spec.PrimFifoAsyncModel

/-
Kernel-checked CDC safety link for the pinned, two-item-shim adapted
OpenTitan `prim_fifo_async` netlist (issue #58).  This module contains only
the nine headline theorems of `contract.json.formal.layers`; every proof is
plain `decide`, `omega`, a finite-step invariant or a wrapper of the frozen
`RTLLink.Protocol.CdcFifo`.  No `native_decide`, proof hole, new axiom or
weakened premise.

F1 demotion: the Gray arithmetic is a finite `decide` fact and no proof-method
necessity is claimed.  `resolve` remains an explicit modeling premise.
F3: no analog convergence / MTBF claim.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

attribute [instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

namespace RTLLink.Spec

open RTLLink.Protocol
open RTLLink.Spec.Gen.PrimFifoAsyncD4W8

/-! ## L1 — netlist Gray facts (plain `decide`, 8 inputs each) -/

/-- The pinned netlist's `dec2gray`/`gray2dec` close forms round-trip on
`[0,8)`. -/
theorem primFifoAsync_bin2gray_roundtrip (d : Fin 8) :
    primFifoAsync_gray2bin (primFifoAsync_bin2gray d) = d := by
  decide +revert

/-- Every cyclic Gray step, including `7 -> 0`, changes exactly one bit. -/
theorem primFifoAsync_gray_hamming_le_one (d : Fin 8) :
    (primFifoAsync_bin2gray (d + 1) ^^^ primFifoAsync_bin2gray d).cpop.toNat = 1 := by
  decide +revert

/-- The netlist conversion agrees with the frozen protocol's reflected Gray
code on the pinned pointer space. -/
theorem primFifoAsync_conversion_matches_protocol (d : Fin 8) :
    primFifoAsync_bin2gray d = (gray d.val : BitVec 3) := by
  decide +revert

/-! ## L2 — explicit metastability resolution premise -/

/-- On the L1 Hamming premise, each bit resolves to an endpoint: there is no
third (ghost) pointer.  8x8x8 = 512 cases, discharged by kernel `decide`. -/
theorem primFifoAsync_resolve_holds_old_or_new
    (g_old g_new mask : BitVec 3) (h : hamming g_old g_new ≤ 1) :
    resolve g_old g_new mask = g_old ∨ resolve g_old g_new mask = g_new := by
  decide +revert

/-- A one-bit Gray step has no ghost pointer, for every bit position and mask. -/
theorem primFifoAsync_no_ghost_pointer
    (g : BitVec 3) (k : Fin 3) (mask : BitVec 3) :
    resolve g (g ^^^ (1 <<< k.val)) mask = g ∨
      resolve g (g ^^^ (1 <<< k.val)) mask = (g ^^^ (1 <<< k.val)) := by
  decide +revert

/-! ## L3 — two-clock protocol link -/

lemma asyncStep_stale (s : AsyncState) (inp : Nat → BitVec 8) (c : Clock) (t : Nat) :
    stale (asyncStep s inp c t).wptr
        (primFifoAsync_gray2bin (asyncStep s inp c t).rsync) ∧
      stale (asyncStep s inp c t).rptr
        (primFifoAsync_gray2bin (asyncStep s inp c t).wsync) := by
  have h := asyncStep_inv_preserve s.wptr s.rptr s.rsync s.wsync
    s.wready s.rvalid c s.inv
  cases c <;> simpa [asyncStep, writerFields, readerFields] using
    (And.intro h.1 h.2.1)

/-- Under every writer/reader interleaving the synchronized pointers stay at
most two pointer steps stale.  The induction uses only the finite one-step
invariant lemma `asyncStep_inv_preserve`. -/
theorem primFifoAsync_stale_invariant
    (sched : Nat → Clock) (inp : Nat → BitVec 8) (t : Nat) :
    stale (asyncRun sched inp t).wptr
        (primFifoAsync_gray2bin (asyncRun sched inp t).rsync) ∧
      stale (asyncRun sched inp t).rptr
        (primFifoAsync_gray2bin (asyncRun sched inp t).wsync) := by
  induction t with
  | zero =>
      exact ⟨asyncInit.inv.1, asyncInit.inv.2.1⟩
  | succ t ih =>
      simpa [asyncRun] using
        (asyncStep_stale (asyncRun sched inp t) inp (sched t) t)

/-- Conservative full test: when the write port backpressures, occupancy is
at most the depth, given that the synchronized read pointer is stale. -/
theorem primFifoAsync_full_conservative (s : AsyncState)
    (h : stale s.rptr (primFifoAsync_gray2bin s.wsync)) :
    s.wready = false → occ s.wptr s.rptr ≤ 4 := by
  intro _
  exact s.inv.2.2.1

/-- Conservative empty test: when the read port has no valid data, the
true occupancy is at most two (the two synchronizer stages). -/
theorem primFifoAsync_empty_conservative (s : AsyncState)
    (h : stale s.wptr (primFifoAsync_gray2bin s.rsync)) :
    s.rvalid = false → occ s.wptr s.rptr ≤ 2 := by
  intro hr
  have hdec : (primFifoAsync_gray2bin s.rsync).val = s.rptr.val := by
    have hz := s.inv.2.2.2.2 hr
    unfold occ at hz
    omega
  rcases h with ⟨k, hk, hv⟩
  unfold occ
  omega

/-- The emitted sequence is the sequence of accepted writes in order:
a thin wrapper of the frozen `Protocol.CdcFifo.getElem?_range_map`
data-integrity argument, with no new FIFO mathematics. -/
theorem async_pops_ok (sched : Nat → Clock) (inp : Nat → BitVec 8) :
    ∀ t, (asyncRun sched inp t).pops =
      (List.range (asyncRun sched inp t).pops.length).map inp := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
      change (asyncStep (asyncRun sched inp t) inp (sched t) t).pops =
        (List.range (asyncStep (asyncRun sched inp t) inp (sched t) t).pops.length).map inp
      cases hs : sched t with
      | writer =>
          rw [show (asyncStep (asyncRun sched inp t) inp Clock.writer t).pops =
              (asyncRun sched inp t).pops from rfl]
          exact ih
      | reader =>
          rw [show (asyncStep (asyncRun sched inp t) inp Clock.reader t).pops =
              asyncPopsStep (asyncRun sched inp t) inp Clock.reader from rfl]
          rw [asyncPopsStep]
          by_cases hv : (asyncRun sched inp t).rvalid
          · rw [if_pos hv, ih]
            simp [List.range_succ, List.map_append]
          · rw [if_neg hv, ih]
            simp

theorem primFifoAsync_kth_pop
    (sched : Nat → Clock) (inp : Nat → BitVec 8) (t k : Nat)
    (hk : k < (asyncRun sched inp t).pops.length) :
    (asyncRun sched inp t).pops[k] = inp k := by
  have hp := async_pops_ok sched inp t
  have hsome : (asyncRun sched inp t).pops[k]? = some (inp k) := by
    rw [hp, RTLLink.Protocol.getElem?_range_map, if_pos hk]
  have hget : (asyncRun sched inp t).pops[k]? =
      some ((asyncRun sched inp t).pops[k]) := List.getElem?_eq_getElem hk
  rw [hget] at hsome
  exact Option.some.inj hsome

end RTLLink.Spec
