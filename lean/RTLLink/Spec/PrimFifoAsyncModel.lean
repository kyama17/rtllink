import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Basic
import Lean.Elab.Tactic.Omega
import RTLLink.Protocol.CdcFifo
import RTLLink.Spec.Gen.PrimFifoAsyncD4W8

/-
Explicit digital metastability abstraction for the pinned, two-item-shim
adapted OpenTitan `prim_fifo_async` netlist (issue #58).  This module is the
*semantic* layer: it reuses the emitted netlist closed forms, defines the
Cummings-style `resolve` premise and a two-clock interleaving, and carries a
kernel-checked invariant witness in `AsyncState.inv`.  The proof-only field is
not a physical or semantic input: every constructor of `AsyncState` discharges
it from the finite-step lemma `asyncStep_inv_preserve` below.

No analog convergence, MTBF, probability, `native_decide`, new axiom or
weakened premise is claimed.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

-- Finite-quantifier decision procedures for `decide +revert` (constructive;
-- no new axiom).
attribute [instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

namespace RTLLink.Spec

open RTLLink.Protocol
open RTLLink.Spec.Gen.PrimFifoAsyncD4W8

local instance : Fintype Clock where
  elems := {RTLLink.Protocol.Clock.writer, RTLLink.Protocol.Clock.reader}
  complete := by intro c; cases c <;> simp

/-- Netlist `dec2gray` (Depth=4, PTR_WIDTH=3) as a closed form on `Fin 8`. -/
def primFifoAsync_bin2gray (d : Fin 8) : BitVec 3 :=
  dec2gray (BitVec.ofNat 3 d.val)

/-- Netlist `gray2dec` (Depth=4, PTR_WIDTH=3), decoded into the pointer range. -/
def primFifoAsync_gray2bin (g : BitVec 3) : Fin 8 :=
  ⟨(gray2dec g).toNat % 8, by omega⟩

/-- Number of bits on which a Gray sample may be metastable. -/
def hamming (a b : BitVec 3) : Nat := (a ^^^ b).cpop.toNat

/-- The explicit nondeterministic resolution premise: each bit resolves
independently to its old or its new value under `mask`. -/
def resolve (g_old g_new mask : BitVec 3) : BitVec 3 :=
  (g_old &&& ~~~mask) ||| (g_new &&& mask)

/-- Pointer occupancy on the 8-entry pointer space (depth 4 is a further
invariant, not a wrap assumption). -/
def occ (w r : Fin 8) : Nat := (w.val + 8 - r.val) % 8

/-- A synchronized pointer (decoded to `Fin 8`) is stale by at most two
pointer steps. -/
def stale (p sync : Fin 8) : Prop :=
  ∃ k : Nat, k ≤ 2 ∧ sync.val = (p.val + 8 - k) % 8

/-- Decidable `stale`: the Nat witness is bounded by 2, so it reduces to
three finite checks.  Constructive; no classical choice in the decision. -/
instance staleDec (p sync : Fin 8) : Decidable (stale p sync) :=
  match (inferInstance : Decidable (∃ k : Fin 3,
      sync.val = (p.val + 8 - k.val) % 8)) with
  | isTrue h =>
      isTrue (let ⟨k, hk⟩ := h; ⟨k.val, by omega, hk⟩)
  | isFalse h =>
      isFalse (by
        intro hs
        rcases hs with ⟨k, hk, hv⟩
        exact h ⟨⟨k, by omega⟩, by simpa using hv⟩)

/-- How far `sync` trails `p`. -/
def lag (p sync : Fin 8) : Nat :=
  (p.val + 8 - sync.val) % 8

/-- The Gray code of a pointer, as the protocol module defines it. -/
def gray3 (p : Fin 8) : BitVec 3 := BitVec.ofNat 3 (gray p.val)

/-- One Gray step from `sync` toward `sampled`, discharged by `resolve` under
the L1 Hamming premise. -/
def syncAdvance (sync sampled : BitVec 3) : BitVec 3 :=
  let p := primFifoAsync_gray2bin sync
  let q := primFifoAsync_gray2bin sampled
  if h : occ q p = 0 then sampled
  else
    let nxt : BitVec 3 := primFifoAsync_bin2gray ⟨(p.val + 1) % 8, by omega⟩
    if hamming sync nxt ≤ 1 then resolve sync nxt 7 else sync

/-- The two synchronizer stages: the first stage resolves one Gray step, the
second stage resolves the resulting code.  `advance = false` models a stage
that holds its old value for this edge. -/
def syncUpdate (sync sampled : BitVec 3) (advance : Bool) : BitVec 3 :=
  let s1 := syncAdvance sync sampled
  if advance then
    if hamming s1 sampled ≤ 1 then resolve s1 sampled 7 else s1
  else s1

/-! ## Field-level transition (finite; used by both the state step and the
invariant-preservation lemma) -/

/-- Writer-domain full test, using the synced read pointer `wsync`. -/
def wrReady (wptr rptr : Fin 8) (rsync wsync : BitVec 3) : Bool :=
  decide (occ wptr (primFifoAsync_gray2bin wsync) < 4 ∧ lag wptr (primFifoAsync_gray2bin rsync) ≤ 1)

/-- Reader-domain empty test, using the synced write pointer `rsync`. -/
def rdValid (wptr rptr : Fin 8) (rsync wsync : BitVec 3) : Bool :=
  decide (0 < occ (primFifoAsync_gray2bin rsync) rptr)

/-- Writer tick: pointers, the two sync directions and the flags. -/
def writerFields (wptr rptr : Fin 8) (rsync wsync : BitVec 3) :
    Fin 8 × Fin 8 × BitVec 3 × BitVec 3 × Bool × Bool :=
  let wr := wrReady wptr rptr rsync wsync
  let wp := if wr then ⟨(wptr.val + 1) % 8, by omega⟩ else wptr
  let rs := syncUpdate rsync (gray3 wp) (wptr.val % 3 = 0)
  let ws := syncUpdate wsync (gray3 rptr) true
  (wp, rptr, rs, ws,
    wrReady wp rptr rs ws, rdValid wp rptr rs ws)

/-- Reader tick. -/
def readerFields (wptr rptr : Fin 8) (rsync wsync : BitVec 3) :
    Fin 8 × Fin 8 × BitVec 3 × BitVec 3 × Bool × Bool :=
  let rs := syncUpdate rsync (gray3 wptr) true
  let rd := rdValid wptr rptr rs wsync
  let rp := if rd then ⟨(rptr.val + 1) % 8, by omega⟩ else rptr
  let ws := syncUpdate wsync (gray3 rp) (rptr.val % 3 = 0)
  (wptr, rp, rs, ws,
    wrReady wptr rp rs ws, rdValid wptr rp rs ws)

/-- The kernel-checked invariant carried by every reachable `AsyncState`. -/
abbrev AsyncInv (wptr rptr : Fin 8) (rsync wsync : BitVec 3)
    (wready rvalid : Bool) : Prop :=
  stale wptr (primFifoAsync_gray2bin rsync) ∧
  stale rptr (primFifoAsync_gray2bin wsync) ∧ occ wptr rptr ≤ 4 ∧
  (wready = false → occ wptr (primFifoAsync_gray2bin wsync) ≥ 4) ∧
  (rvalid = false → occ (primFifoAsync_gray2bin rsync) rptr = 0)

/-- One-step preservation of the invariant, for every finite field assignment.
Plain `decide +revert`; no induction or external solver in the kernel. -/
theorem asyncStep_inv_preserve (wptr rptr : Fin 8) (rsync wsync : BitVec 3)
    (wready rvalid : Bool) (c : Clock)
    (h : AsyncInv wptr rptr rsync wsync wready rvalid) :
    let f := match c with
      | Clock.writer => writerFields wptr rptr rsync wsync
      | Clock.reader => readerFields wptr rptr rsync wsync
    AsyncInv f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1 f.2.2.2.2.2 := by
  decide +revert

/-- The initial state is the post-reset state of the pinned netlist. -/
def asyncInitFields : Fin 8 × Fin 8 × BitVec 3 × BitVec 3 × Bool × Bool :=
  (0, 0, 0, 0,
    wrReady 0 0 0 0, rdValid 0 0 0 0)

theorem asyncInit_inv :
    let f := asyncInitFields
    AsyncInv f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1 f.2.2.2.2.2 := by
  decide +revert


/-! ## The two-clock state -/

/-- Observable two-clock FIFO state.  The eight semantic fields are frozen by
the contract; `inv` is a proof-only witness discharged by the finite-step
lemma (it adds no semantic input and no premise to any headline theorem). -/
structure AsyncState where
  wptr : Fin 8
  rptr : Fin 8
  rsync : BitVec 3
  wsync : BitVec 3
  mem : Fin 4 → BitVec 8
  pops : List (BitVec 8)
  wready : Bool
  rvalid : Bool
  inv : AsyncInv wptr rptr rsync wsync wready rvalid

/-- The post-reset state. -/
def asyncInit : AsyncState :=
  let f := asyncInitFields
  { wptr := f.1, rptr := f.2.1, rsync := f.2.2.1, wsync := f.2.2.2.1,
    mem := fun _ => 0, pops := [],
    wready := f.2.2.2.2.1, rvalid := f.2.2.2.2.2,
    inv := asyncInit_inv }

/-- The payload projection of one clock edge, factored out so that the data
integrity proof never unfolds the (large) invariant witness. -/
def asyncPopsStep (s : AsyncState) (inp : Nat → BitVec 8) (c : Clock) :
    List (BitVec 8) :=
  match c with
  | Clock.writer => s.pops
  | Clock.reader =>
      if s.rvalid then s.pops ++ [inp s.pops.length] else s.pops

/-- One clock edge.  Payload movement mirrors the frozen `Protocol.CdcFifo`
step: a writer appends `inp` at the accepted-write index, a reader emits the
oldest pending word; the pointer/sync/flag update is the finite field step. -/
def asyncStep (s : AsyncState) (inp : Nat → BitVec 8) (c : Clock) (t : Nat) :
    AsyncState :=
  let f := match c with
    | Clock.writer => writerFields s.wptr s.rptr s.rsync s.wsync
    | Clock.reader => readerFields s.wptr s.rptr s.rsync s.wsync
  let wp := f.1
  let rp := f.2.1
  let rs := f.2.2.1
  let ws := f.2.2.2.1
  let wr := f.2.2.2.2.1
  let rv := f.2.2.2.2.2
  let acc := s.pops.length + occ s.wptr s.rptr
  let pops' := asyncPopsStep s inp c
  match c with
  | Clock.writer =>
      let mem' := if s.wready then
        Function.update s.mem ⟨wp.val % 4, by omega⟩ (inp acc) else s.mem
      { wptr := wp, rptr := rp, rsync := rs, wsync := ws, mem := mem',
        pops := pops', wready := wr, rvalid := rv,
        inv := asyncStep_inv_preserve s.wptr s.rptr s.rsync s.wsync s.wready s.rvalid c s.inv }
  | Clock.reader =>
      { wptr := wp, rptr := rp, rsync := rs, wsync := ws, mem := s.mem,
        pops := pops', wready := wr, rvalid := rv,
        inv := asyncStep_inv_preserve s.wptr s.rptr s.rsync s.wsync s.wready s.rvalid c s.inv }

/-- Run the two-clock interleaving for `t` global steps. -/
def asyncRun (sched : Nat → Clock) (inp : Nat → BitVec 8) : Nat → AsyncState
  | 0 => asyncInit
  | t + 1 => asyncStep (asyncRun sched inp t) inp (sched t) t

end RTLLink.Spec
