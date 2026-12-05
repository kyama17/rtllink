import RTLLink.Protocol.SyncFifo
import RTLLink.Machine
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq

/-!
# RTL link: `rtl/sync_fifo.sv` → `Protocol.SyncFifo`

Shallow, one-clock semantics of the reference RTL `rtl/sync_fifo.sv` and its
link to the abstract list-based FIFO `Protocol.SyncFifo` (`fifoCircuit`).

The RTL has `DEPTH` entries, `PTR_W = max 1 ($clog2 DEPTH)`-bit pointers
`head_q`, `tail_q`, a `COUNT_W = $clog2 (DEPTH + 1)`-bit `count_q` and a memory
array `mem : DEPTH × DATA_W`.  The Lean model is parameterized by `N` with
`D = fifoDepth N = N + 1` (Lean `N` is RTL `DEPTH - 1`) and state
`(head, tail, count, mem : Fin D → α)`.  The transition is the nonblocking
`always_ff` body with `rst_n` deasserted: the memory write, both pointer wraps
and the count update read the **old** state.

The pointer wrap in the RTL is by comparison with `DEPTH - 1`, not by
truncation of `ptr + 1` to `PTR_W` bits, so no power-of-two assumption on
`DEPTH` is made.  The comparison wrap is proved equal to `(p + 1) % D`
(`rtlFifo_wrap_eq`) and the only width facts used are the two `$clog2` bounds
`rtlFifo_ptrW_spec` and `rtlFifo_countW_spec`.

The abstraction `rtlFifoAbs` maps an RTL state to the queue
`[mem head, mem (head+1), ..., mem (head+count-1)]` (indices reduced mod `D`).
Under the reachability invariant

`head < D ∧ tail < D ∧ count ≤ D ∧ tail = (head + count) % D`

the one-step transition commutes with `rtlFifoAbs` into `fifoStep`
(`rtlFifo_one_step`), hence the RTL trajectory abstracts to the `fifoCircuit`
trajectory at every cycle (`rtlFifo_trace`), and the abstract interface
theorems transport (`rtlFifo_*` transfer section).

Scope / TCB: one clock, 2-state values, reset already deasserted, no X/Z, no
delays, no synthesis claim.  The SystemVerilog → Lean correspondence is a manual
transcription plus Icarus co-simulation, not a proof.  There is no `$clog2`
semantics claim beyond the two width lemmas, no reset sequence, no FWFT/bypass
and no latency/timing claim.
-/

set_option autoImplicit false

namespace RTLLink.Spec

open RTLLink.Protocol
open RTLLink.Core

variable {α : Type}

/-- Depth of the FIFO in the Lean model: RTL `DEPTH`. -/
theorem fifoDepth_pos (N : Nat) : 0 < fifoDepth N := by
  unfold fifoDepth
  omega

/-! ## Definitions -/

/-- Registers of `rtl/sync_fifo.sv`: two pointers, an occupancy counter and the
memory array.  `mem` is indexed by `Fin (fifoDepth N)`, i.e. `mem[0:DEPTH-1]`. -/
structure RtlFifoState (α : Type) (N : Nat) where
  /-- `head_q`: index of the oldest entry. -/
  head : Nat
  /-- `tail_q`: index of the next free slot. -/
  tail : Nat
  /-- `count_q`: occupancy. -/
  count : Nat
  /-- `mem[0:DEPTH-1]`. -/
  mem : Fin (fifoDepth N) → α

/-- The comparison wrap of the RTL:
`(p == DEPTH-1) ? 0 : p+1`. -/
def rtlFifoWrap (N : Nat) (p : Nat) : Nat :=
  if p = fifoDepth N - 1 then 0 else p + 1

/-- `push = in_valid & in_ready` with `in_ready = (count_q < DEPTH)`. -/
def rtlFifoPush (N : Nat) (s : RtlFifoState α N) (i : FifoInput α) : Bool :=
  i.inValid && decide (s.count < fifoDepth N)

/-- `pop = out_ready & out_valid` with `out_valid = (count_q != 0)`. -/
def rtlFifoPop (N : Nat) (s : RtlFifoState α N) (i : FifoInput α) : Bool :=
  i.outReady && decide (0 < s.count)

/-- The clock-edge transition of `rtl/sync_fifo.sv` with `rst_n` deasserted.
The memory write, both pointer wraps and the count update read the **old**
state (nonblocking assignment).

The memory write is indexed by `tail % D`.  Under the invariant `tail < D` this
is exactly the RTL `mem[tail_q]`; outside the invariant `tail_q` cannot occur in
the RTL and the value is a don't-care. -/
def rtlFifoStep (N : Nat) (s : RtlFifoState α N) (i : FifoInput α) :
    RtlFifoState α N :=
  let push := rtlFifoPush N s i
  let pop := rtlFifoPop N s i
  { head := if pop then rtlFifoWrap N s.head else s.head
    tail := if push then rtlFifoWrap N s.tail else s.tail
    count := if push then (if pop then s.count else s.count + 1)
             else (if pop then s.count - 1 else s.count)
    mem := if push then
        Function.update s.mem ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩ i.inData
      else s.mem }

/-- The `k`-th abstract cell of a state, reduced into `[0:D)`. -/
def rtlFifoCell (N : Nat) (s : RtlFifoState α N) (k : Nat) : α :=
  s.mem ⟨(s.head + k) % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩

/-- Abstraction: the queue `[mem head, mem (head+1), ..., mem (head+count-1)]`
with indices reduced mod `D`.  Total; empty when `count = 0`. -/
def rtlFifoAbs (N : Nat) (s : RtlFifoState α N) : List α :=
  List.ofFn (fun k : Fin s.count => rtlFifoCell N s k.val)

/-- Reachability invariant: pointers in range, occupancy bounded, and the tail
pointer is the head advanced by the occupancy (modulo `D`). -/
def rtlFifoInv (N : Nat) (s : RtlFifoState α N) : Prop :=
  s.head < fifoDepth N ∧ s.tail < fifoDepth N ∧ s.count ≤ fifoDepth N ∧
    s.tail = (s.head + s.count) % fifoDepth N

/-- Combinational outputs.  The instance is Moore-shaped (the input is ignored);
`outData` is `none` exactly when `count = 0`. -/
def rtlFifoOut (N : Nat) (s : RtlFifoState α N) (_i : FifoInput α) : FifoOutput α where
  outValid := decide (0 < s.count)
  outData :=
    if 0 < s.count then
      some (s.mem ⟨s.head % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩)
    else none
  inReady := decide (s.count < fifoDepth N)

/-- Post-reset state: pointers and counter cleared, memory arbitrary. -/
def rtlFifoInit [Inhabited α] (N : Nat) : RtlFifoState α N where
  head := 0
  tail := 0
  count := 0
  mem := fun _ => default

/-- The RTL packaged as a `Rtl` transition system. -/
def rtlFifoCircuit [Inhabited α] (N : Nat) :
    Rtl (RtlFifoState α N) (FifoInput α) (FifoOutput α) where
  init := rtlFifoInit N
  step := rtlFifoStep N
  out := rtlFifoOut N
  inv := rtlFifoInv N

/-- RTL trajectory under an input stream. -/
def rtlFifoRun [Inhabited α] (N : Nat) (inp : Nat → FifoInput α) :
    Nat → RtlFifoState α N :=
  (rtlFifoCircuit N).run inp

/-! ## L0: arithmetic and width -/

/-- The comparison wrap is `(p + 1) % D`. -/
theorem rtlFifo_wrap_eq (D p : Nat) (hD : 0 < D) (hp : p < D) :
    (if p = D - 1 then 0 else p + 1) = (p + 1) % D := by
  by_cases h : p = D - 1
  · rw [if_pos h, h]
    have hD' : D - 1 + 1 = D := by omega
    rw [hD', Nat.mod_self]
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega)]

/-- The comparison wrap stays in range. -/
theorem rtlFifo_wrap_lt (D p : Nat) (hD : 0 < D) (hp : p < D) :
    (if p = D - 1 then 0 else p + 1) < D := by
  by_cases h : p = D - 1
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

/-- `PTR_W = max 1 ($clog2 DEPTH)` is wide enough for `DEPTH - 1`. -/
theorem rtlFifo_ptrW_spec (D : Nat) (hD : 0 < D) :
    D - 1 < 2 ^ max 1 (Nat.clog 2 D) := by
  have h1 : D ≤ 2 ^ Nat.clog 2 D := Nat.le_pow_clog (b := 2) (by omega) D
  have h2 : 2 ^ Nat.clog 2 D ≤ 2 ^ max 1 (Nat.clog 2 D) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  omega

/-- `COUNT_W = $clog2 (DEPTH + 1)` can represent every occupancy up to
`DEPTH`. -/
theorem rtlFifo_countW_spec (D : Nat) :
    D < 2 ^ Nat.clog 2 (D + 1) := by
  have h : D + 1 ≤ 2 ^ Nat.clog 2 (D + 1) :=
    Nat.le_pow_clog (b := 2) (by omega) (D + 1)
  omega

/-! ## L1: initialization -/

theorem rtlFifo_inv_init [Inhabited α] (N : Nat) :
    rtlFifoInv N (rtlFifoInit (α := α) N) := by
  simp [rtlFifoInv, rtlFifoInit, fifoDepth]

theorem rtlFifoAbs_init [Inhabited α] (N : Nat) :
    rtlFifoAbs N (rtlFifoInit (α := α) N) = ([] : List α) := by
  simp [rtlFifoAbs, rtlFifoInit]

/-! ## L2: the list layer -/

theorem rtlFifoAbs_length (N : Nat) (s : RtlFifoState α N) :
    (rtlFifoAbs N s).length = s.count := by
  simp [rtlFifoAbs]

theorem rtlFifoAbs_get (N : Nat) (s : RtlFifoState α N) (k : Nat)
    (hk : k < (rtlFifoAbs N s).length) :
    (rtlFifoAbs N s)[k] = rtlFifoCell N s k := by
  simp [rtlFifoAbs, rtlFifoCell]

/-- Instance form of `rtlFifo_wrap_eq`. -/
theorem rtlFifoWrap_eq_of_lt (N p : Nat) (hp : p < fifoDepth N) :
    rtlFifoWrap N p = (p + 1) % fifoDepth N :=
  rtlFifo_wrap_eq (fifoDepth N) p (fifoDepth_pos N) hp

/-- Instance form of `rtlFifo_wrap_lt`. -/
theorem rtlFifoWrap_lt_of_lt (N p : Nat) (hp : p < fifoDepth N) :
    rtlFifoWrap N p < fifoDepth N :=
  rtlFifo_wrap_lt (fifoDepth N) p (fifoDepth_pos N) hp

/-- Indices that are congruent modulo `D` and both in `[0:D)` are equal. -/
theorem rtlFifoAbs_inj (N : Nat) (s : RtlFifoState α N) {k l : Nat}
    (_hhead : s.head < fifoDepth N) (hk : k < fifoDepth N) (hl : l < fifoDepth N)
    (heq : (s.head + k) % fifoDepth N = (s.head + l) % fifoDepth N) : k = l := by
  have h1 : s.head + k ≡ s.head + l [MOD fifoDepth N] := heq
  have h2 : k ≡ l [MOD fifoDepth N] :=
    (Nat.ModEq.refl s.head).add_left_cancel h1
  exact Nat.ModEq.eq_of_lt_of_lt h2 hk hl

/-- A cell below the occupancy is not the tail cell. -/
theorem rtlFifoCell_ne_tail (N : Nat) (s : RtlFifoState α N) (h : rtlFifoInv N s)
    (hcD : s.count < fifoDepth N) {k : Nat} (hk : k < s.count) :
    (s.head + k) % fifoDepth N ≠ s.tail := by
  obtain ⟨hhead, htail, hcount, htailEq⟩ := h
  intro heq
  have hkD : k < fifoDepth N := by omega
  have hinj := rtlFifoAbs_inj N s hhead hkD hcD (heq.trans htailEq)
  omega

/-- Updating the tail cell leaves every occupied cell unchanged. -/
theorem rtlFifoMem_update_ne (N : Nat) (s : RtlFifoState α N) (h : rtlFifoInv N s)
    (hcD : s.count < fifoDepth N) {k : Nat} (hk : k < s.count) (d : α) :
    Function.update s.mem ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩ d
        ⟨(s.head + k) % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩ =
      rtlFifoCell N s k := by
  obtain ⟨hhead, htail, hcount, htailEq⟩ := h
  have hne : (⟨(s.head + k) % fifoDepth N,
      Nat.mod_lt _ (fifoDepth_pos N)⟩ : Fin (fifoDepth N)) ≠
      ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩ := by
    intro heq
    have hval : (s.head + k) % fifoDepth N = s.tail % fifoDepth N := by
      simpa using congrArg Fin.val heq
    rw [Nat.mod_eq_of_lt htail] at hval
    exact rtlFifoCell_ne_tail N s ⟨hhead, htail, hcount, htailEq⟩ hcD hk hval
  rw [Function.update_apply, if_neg hne]
  rfl

/-- Pop-only next state: the abstraction is the tail of the old queue. -/
theorem rtlFifoAbs_tail (N : Nat) (s : RtlFifoState α N)
    (hhead : s.head < fifoDepth N) (_hc0 : 0 < s.count) :
    rtlFifoAbs N { s with
      head := rtlFifoWrap N s.head
      count := s.count - 1 } =
      (rtlFifoAbs N s).tail := by
  apply List.ext_getElem
  · simp [rtlFifoAbs_length]
  · intro i hi₁ hi₂
    rw [List.getElem_tail]
    simp only [rtlFifoAbs, rtlFifoCell, List.getElem_ofFn, List.length_ofFn]
    have hidx : (rtlFifoWrap N s.head + i) % fifoDepth N =
        (s.head + (i + 1)) % fifoDepth N := by
      rw [rtlFifoWrap_eq_of_lt N s.head hhead, Nat.mod_add_mod]
      congr 1
      omega
    exact congrArg s.mem (Fin.ext hidx)

/-- Push-only next state: the abstraction appends the written datum. -/
theorem rtlFifoAbs_snoc (N : Nat) (s : RtlFifoState α N) (h : rtlFifoInv N s)
    (hcD : s.count < fifoDepth N) (d : α) :
    rtlFifoAbs N { s with
      tail := rtlFifoWrap N s.tail
      count := s.count + 1
      mem := Function.update s.mem ⟨s.tail % fifoDepth N,
        Nat.mod_lt _ (fifoDepth_pos N)⟩ d } =
      rtlFifoAbs N s ++ [d] := by
  obtain ⟨hhead, htail, hcount, htailEq⟩ := h
  apply List.ext_getElem
  · simp [rtlFifoAbs_length]
  · intro i hi₁ hi₂
    rw [List.getElem_append]
    simp only [rtlFifoAbs, rtlFifoCell, List.getElem_ofFn, List.length_ofFn]
    by_cases hlt : i < s.count
    · rw [dif_pos hlt]
      have hne : (⟨(s.head + i) % fifoDepth N,
          Nat.mod_lt _ (fifoDepth_pos N)⟩ : Fin (fifoDepth N)) ≠
          ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩ := by
        intro heq
        have hval : (s.head + i) % fifoDepth N = s.tail % fifoDepth N := by
          simpa using congrArg Fin.val heq
        rw [Nat.mod_eq_of_lt htail] at hval
        exact rtlFifoCell_ne_tail N s ⟨hhead, htail, hcount, htailEq⟩ hcD hlt hval
      rw [Function.update_apply, if_neg hne]
    · have hic : i = s.count := by
        have h1 := hi₁
        rw [rtlFifoAbs_length] at h1
        change i < s.count + 1 at h1
        omega
      rw [dif_neg hlt]
      subst hic
      have hfin : (⟨(s.head + s.count) % fifoDepth N,
          Nat.mod_lt _ (fifoDepth_pos N)⟩ : Fin (fifoDepth N)) =
          ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩ := by
        apply Fin.ext
        show (s.head + s.count) % fifoDepth N = s.tail % fifoDepth N
        rw [Nat.mod_eq_of_lt htail]
        exact htailEq.symm
      rw [Function.update_apply, if_pos hfin]
      simp

/-- Push + pop next state: the abstraction drops the old head and appends the
written datum. -/
theorem rtlFifoAbs_both (N : Nat) (s : RtlFifoState α N) (h : rtlFifoInv N s)
    (hcD : s.count < fifoDepth N) (hc0 : 0 < s.count) (d : α) :
    rtlFifoAbs N { s with
      head := rtlFifoWrap N s.head
      tail := rtlFifoWrap N s.tail
      mem := Function.update s.mem ⟨s.tail % fifoDepth N,
        Nat.mod_lt _ (fifoDepth_pos N)⟩ d } =
      (rtlFifoAbs N s).tail ++ [d] := by
  obtain ⟨hhead, htail, hcount, htailEq⟩ := h
  apply List.ext_getElem
  · simp [rtlFifoAbs_length, List.length_tail]
    omega
  · intro i hi₁ hi₂
    rw [List.getElem_append]
    by_cases hlt : i < s.count - 1
    · rw [dif_pos (by simp [rtlFifoAbs_length]; omega)]
      rw [List.getElem_tail]
      simp only [rtlFifoAbs, rtlFifoCell, List.getElem_ofFn, List.length_ofFn]
      have hidx : (rtlFifoWrap N s.head + i) % fifoDepth N =
          (s.head + (i + 1)) % fifoDepth N := by
        rw [rtlFifoWrap_eq_of_lt N s.head hhead, Nat.mod_add_mod]
        congr 1
        omega
      have hne : (⟨(rtlFifoWrap N s.head + i) % fifoDepth N,
          Nat.mod_lt _ (fifoDepth_pos N)⟩ : Fin (fifoDepth N)) ≠
          ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩ := by
        intro heq
        have hval : (rtlFifoWrap N s.head + i) % fifoDepth N =
            s.tail % fifoDepth N := by
          simpa using congrArg Fin.val heq
        rw [rtlFifoWrap_eq_of_lt N s.head hhead, Nat.mod_add_mod,
          Nat.mod_eq_of_lt htail] at hval
        have hval' : (s.head + (i + 1)) % fifoDepth N = s.tail := by
          rw [show s.head + 1 + i = s.head + (i + 1) by omega] at hval
          exact hval
        exact rtlFifoCell_ne_tail N s ⟨hhead, htail, hcount, htailEq⟩ hcD
          (by omega) hval'
      rw [Function.update_apply, if_neg hne]
      exact congrArg s.mem (Fin.ext hidx)
    · have hic : i = s.count - 1 := by
        have h1 := hi₁
        rw [rtlFifoAbs_length] at h1
        change i < s.count at h1
        omega
      rw [dif_neg (by simp [rtlFifoAbs_length]; omega)]
      subst hic
      simp only [rtlFifoAbs, rtlFifoCell, List.getElem_ofFn, List.length_ofFn]
      have hfin : (⟨(rtlFifoWrap N s.head + (s.count - 1)) % fifoDepth N,
          Nat.mod_lt _ (fifoDepth_pos N)⟩ : Fin (fifoDepth N)) =
          ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩ := by
        apply Fin.ext
        show (rtlFifoWrap N s.head + (s.count - 1)) % fifoDepth N = s.tail % fifoDepth N
        rw [rtlFifoWrap_eq_of_lt N s.head hhead, Nat.mod_add_mod,
          Nat.mod_eq_of_lt htail]
        have : s.head + 1 + (s.count - 1) = s.head + s.count := by omega
        rw [this]
        exact htailEq.symm
      rw [Function.update_apply, if_pos hfin]
      simp

/-! ## L3: gating agreement -/

theorem rtlFifo_push_eq (N : Nat) (s : RtlFifoState α N) (i : FifoInput α) :
    rtlFifoPush N s i = fifoPush N (rtlFifoAbs N s) i := by
  simp [rtlFifoPush, fifoPush, fifoInReady, rtlFifoAbs_length]

theorem rtlFifo_pop_eq (N : Nat) (s : RtlFifoState α N) (i : FifoInput α) :
    rtlFifoPop N s i = fifoPop (rtlFifoAbs N s) i := by
  simp [rtlFifoPop, fifoPop, fifoOutValid, rtlFifoAbs_length]

/-! ## L4: invariant step -/

theorem rtlFifo_inv_step (N : Nat) (s : RtlFifoState α N) (i : FifoInput α)
    (h : rtlFifoInv N s) : rtlFifoInv N (rtlFifoStep N s i) := by
  obtain ⟨hhead, htail, hcount, htailEq⟩ := h
  have hD := fifoDepth_pos N
  by_cases hp : rtlFifoPush N s i = true <;> by_cases hq : rtlFifoPop N s i = true
  · -- push and pop
    have hp' : s.count < fifoDepth N := by
      have h : i.inValid = true ∧ s.count < fifoDepth N := by simpa [rtlFifoPush] using hp
      exact h.2
    have hq' : 0 < s.count := by
      have h : i.outReady = true ∧ 0 < s.count := by simpa [rtlFifoPop] using hq
      exact h.2
    simp [rtlFifoStep, hp, hq, rtlFifoInv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact rtlFifoWrap_lt_of_lt N s.head hhead
    · exact rtlFifoWrap_lt_of_lt N s.tail htail
    · omega
    · rw [rtlFifoWrap_eq_of_lt N s.head hhead, rtlFifoWrap_eq_of_lt N s.tail htail,
        htailEq, Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1
      omega
  · -- push only
    have hp' : s.count < fifoDepth N := by
      have h : i.inValid = true ∧ s.count < fifoDepth N := by simpa [rtlFifoPush] using hp
      exact h.2
    simp [rtlFifoStep, hp, hq, rtlFifoInv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hhead
    · exact rtlFifoWrap_lt_of_lt N s.tail htail
    · omega
    · rw [rtlFifoWrap_eq_of_lt N s.tail htail, htailEq, Nat.mod_add_mod]
      congr 1
  · -- pop only
    have hq' : 0 < s.count := by
      have h : i.outReady = true ∧ 0 < s.count := by simpa [rtlFifoPop] using hq
      exact h.2
    simp [rtlFifoStep, hp, hq, rtlFifoInv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact rtlFifoWrap_lt_of_lt N s.head hhead
    · exact htail
    · omega
    · rw [rtlFifoWrap_eq_of_lt N s.head hhead, Nat.mod_add_mod]
      have h : s.head + 1 + (s.count - 1) = s.head + s.count := by omega
      rw [h, htailEq]
  · -- neither
    have hstep : rtlFifoStep N s i = s := by
      simp [rtlFifoStep, hp, hq]
    rw [hstep]
    exact ⟨hhead, htail, hcount, htailEq⟩

/-! ## L5: one-step simulation -/

theorem rtlFifo_one_step (N : Nat) (s : RtlFifoState α N) (i : FifoInput α)
    (h : rtlFifoInv N s) :
    rtlFifoAbs N (rtlFifoStep N s i) = fifoStep N (rtlFifoAbs N s) i := by
  obtain ⟨hhead, htail, hcount, htailEq⟩ := h
  have hinv : rtlFifoInv N s := ⟨hhead, htail, hcount, htailEq⟩
  by_cases hp : rtlFifoPush N s i = true <;> by_cases hq : rtlFifoPop N s i = true
  · -- push and pop
    have hp' : s.count < fifoDepth N := by
      have h : i.inValid = true ∧ s.count < fifoDepth N := by simpa [rtlFifoPush] using hp
      exact h.2
    have hq' : 0 < s.count := by
      have h : i.outReady = true ∧ 0 < s.count := by simpa [rtlFifoPop] using hq
      exact h.2
    have hstep : rtlFifoStep N s i = { s with
        head := rtlFifoWrap N s.head
        tail := rtlFifoWrap N s.tail
        mem := Function.update s.mem ⟨s.tail % fifoDepth N,
          Nat.mod_lt _ (fifoDepth_pos N)⟩ i.inData } := by
      simp [rtlFifoStep, hp, hq]
    rw [hstep, rtlFifoAbs_both N s hinv hp' hq' i.inData]
    simp [fifoStep, ← rtlFifo_pop_eq N s i, ← rtlFifo_push_eq N s i, hp, hq]
  · -- push only
    have hp' : s.count < fifoDepth N := by
      have h : i.inValid = true ∧ s.count < fifoDepth N := by simpa [rtlFifoPush] using hp
      exact h.2
    have hstep : rtlFifoStep N s i = { s with
        tail := rtlFifoWrap N s.tail
        count := s.count + 1
        mem := Function.update s.mem ⟨s.tail % fifoDepth N,
          Nat.mod_lt _ (fifoDepth_pos N)⟩ i.inData } := by
      simp [rtlFifoStep, hp, hq]
    rw [hstep, rtlFifoAbs_snoc N s hinv hp' i.inData]
    simp [fifoStep, ← rtlFifo_pop_eq N s i, ← rtlFifo_push_eq N s i, hp, hq]
  · -- pop only
    have hq' : 0 < s.count := by
      have h : i.outReady = true ∧ 0 < s.count := by simpa [rtlFifoPop] using hq
      exact h.2
    have hstep : rtlFifoStep N s i = { s with
        head := rtlFifoWrap N s.head
        count := s.count - 1 } := by
      simp [rtlFifoStep, hp, hq]
    rw [hstep, rtlFifoAbs_tail N s hhead hq']
    simp [fifoStep, ← rtlFifo_pop_eq N s i, ← rtlFifo_push_eq N s i, hp, hq]
  · -- neither
    have hstep : rtlFifoStep N s i = s := by
      simp [rtlFifoStep, hp, hq]
    rw [hstep]
    simp [fifoStep, ← rtlFifo_pop_eq N s i, ← rtlFifo_push_eq N s i, hp, hq]

/-! ## L6: trace, output and invariant -/

theorem rtlFifo_inv_holds [Inhabited α] (N : Nat) (inp : Nat → FifoInput α) (t : Nat) :
    rtlFifoInv N (rtlFifoRun N inp t) :=
  Rtl.inv_holds (rtlFifoCircuit N) (rtlFifo_inv_init N)
    (fun s i h => rtlFifo_inv_step N s i h) inp t

theorem rtlFifo_trace [Inhabited α] (N : Nat) (inp : Nat → FifoInput α) (t : Nat) :
    rtlFifoAbs N (rtlFifoRun N inp t) = (fifoCircuit N α).run inp t := by
  induction t with
  | zero => simpa [rtlFifoRun, rtlFifoCircuit, fifoCircuit] using rtlFifoAbs_init (α := α) N
  | succ t ih =>
    rw [rtlFifoRun, Rtl.run_succ]
    change rtlFifoAbs N (rtlFifoStep N (rtlFifoRun N inp t) (inp t)) =
      (fifoCircuit N α).run inp (t + 1)
    rw [rtlFifo_one_step N _ (inp t) (rtlFifo_inv_holds N inp t), ih]
    rfl

/-- The head of the abstraction is the memory cell at `head % D`. -/
theorem rtlFifoAbs_head (N : Nat) (s : RtlFifoState α N) :
    (rtlFifoAbs N s).head? =
      if 0 < s.count then
        some (s.mem ⟨s.head % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩)
      else none := by
  by_cases hc : 0 < s.count
  · simp only [rtlFifoAbs, List.head?_eq_getElem?, List.getElem?_ofFn]
    simp [hc, rtlFifoCell]
  · have hc0 : s.count = 0 := by omega
    simp [rtlFifoAbs, List.head?_eq_getElem?, hc0]

theorem rtlFifo_out_eq (N : Nat) (s : RtlFifoState α N) (i : FifoInput α)
    (h : rtlFifoInv N s) :
    rtlFifoOut N s i = fifoOut N (rtlFifoAbs N s) := by
  obtain ⟨hhead, htail, hcount, htailEq⟩ := h
  simp [rtlFifoOut, fifoOut, fifoOutValid, fifoInReady, rtlFifoAbs_length,
    rtlFifoAbs_head]

theorem rtlFifo_obs_eq [Inhabited α] (N : Nat) (inp : Nat → FifoInput α) (t : Nat) :
    Rtl.obs (rtlFifoCircuit N) inp t = (fifoCircuit N α).eval inp t := by
  have htrace : rtlFifoAbs N ((rtlFifoCircuit N).run inp t) = (fifoCircuit N α).run inp t := by
    simpa [rtlFifoRun] using rtlFifo_trace N inp t
  unfold Rtl.obs SeqCircuit.eval
  change rtlFifoOut N (rtlFifoRun N inp t) (inp t) =
    fifoOut N ((fifoCircuit N α).run inp t)
  rw [rtlFifo_out_eq N _ _ (rtlFifo_inv_holds N inp t), rtlFifo_trace N inp t]

theorem rtlFifo_reset_safe [Inhabited α] (N : Nat) (inp : Nat → FifoInput α) :
    ResetInactive (fun t => (Rtl.obs (rtlFifoCircuit N) inp t).outValid) ∧
      (Rtl.obs (rtlFifoCircuit N) inp 0).inReady = true := by
  constructor
  · simp [ResetInactive, Rtl.obs, Rtl.run_zero, rtlFifoCircuit, rtlFifoInit, rtlFifoOut]
  · simp [Rtl.obs, Rtl.run_zero, rtlFifoCircuit, rtlFifoInit, rtlFifoOut, fifoDepth]

theorem rtlFifo_outValid_iff (N : Nat) (s : RtlFifoState α N) (i : FifoInput α) :
    (rtlFifoOut N s i).outValid = true ↔ 0 < (rtlFifoAbs N s).length := by
  rw [rtlFifoAbs_length]
  simp [rtlFifoOut]

theorem rtlFifo_bounded_occupancy [Inhabited α] (N : Nat) (inp : Nat → FifoInput α)
    (t : Nat) :
    (rtlFifoAbs N (rtlFifoRun N inp t)).length ≤ fifoDepth N := by
  rw [rtlFifoAbs_length]
  exact (rtlFifo_inv_holds N inp t).2.2.1

/-! ## L7: RTL-level conservation -/

/-- Beat accepted on this edge, read directly from the RTL push condition. -/
def rtlFifoInStep (N : Nat) (s : RtlFifoState α N) (i : FifoInput α) : List α :=
  if rtlFifoPush N s i then [i.inData] else []

/-- Beat emitted on this edge, read directly from the RTL pop condition and the
memory head. -/
def rtlFifoOutStep (N : Nat) (s : RtlFifoState α N) (i : FifoInput α) : List α :=
  if rtlFifoPop N s i then (rtlFifoAbs N s).take 1 else []

theorem rtlFifoInStep_eq (N : Nat) (s : RtlFifoState α N) (i : FifoInput α) :
    rtlFifoInStep N s i = fifoInStep N (rtlFifoAbs N s) i := by
  simp [rtlFifoInStep, fifoInStep, rtlFifo_push_eq]

theorem rtlFifoOutStep_eq (N : Nat) (s : RtlFifoState α N) (i : FifoInput α) :
    rtlFifoOutStep N s i = fifoOutStep (rtlFifoAbs N s) i := by
  simp [rtlFifoOutStep, fifoOutStep, rtlFifo_pop_eq]

theorem rtlFifo_step_queue_eq (N : Nat) (s : RtlFifoState α N) (i : FifoInput α)
    (h : rtlFifoInv N s) :
    rtlFifoOutStep N s i ++ rtlFifoAbs N (rtlFifoStep N s i) =
      rtlFifoAbs N s ++ rtlFifoInStep N s i := by
  rw [rtlFifoOutStep_eq, rtlFifoInStep_eq, rtlFifo_one_step N s i h]
  exact fifo_step_queue_eq N (rtlFifoAbs N s) i

/-- Cumulative accepted inputs of the RTL. -/
def rtlFifoAcceptedTrace [Inhabited α] (N : Nat) (inp : Nat → FifoInput α) :
    Nat → List α
  | 0 => []
  | t + 1 =>
    rtlFifoAcceptedTrace N inp t ++ rtlFifoInStep N (rtlFifoRun N inp t) (inp t)

/-- Cumulative emitted outputs of the RTL. -/
def rtlFifoEmittedTrace [Inhabited α] (N : Nat) (inp : Nat → FifoInput α) :
    Nat → List α
  | 0 => []
  | t + 1 =>
    rtlFifoEmittedTrace N inp t ++ rtlFifoOutStep N (rtlFifoRun N inp t) (inp t)

theorem rtlFifoAcceptedTrace_eq [Inhabited α] (N : Nat) (inp : Nat → FifoInput α) :
    ∀ t, rtlFifoAcceptedTrace N inp t = fifoAcceptedTrace N inp t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have htrace : rtlFifoAbs N (rtlFifoRun N inp t) = (fifoCircuit N α).run inp t :=
      rtlFifo_trace N inp t
    simp only [rtlFifoAcceptedTrace, fifoAcceptedTrace, ih, rtlFifoInStep_eq]
    rw [htrace]

theorem rtlFifoEmittedTrace_eq [Inhabited α] (N : Nat) (inp : Nat → FifoInput α) :
    ∀ t, rtlFifoEmittedTrace N inp t = fifoEmittedTrace N inp t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have htrace : rtlFifoAbs N (rtlFifoRun N inp t) = (fifoCircuit N α).run inp t :=
      rtlFifo_trace N inp t
    simp only [rtlFifoEmittedTrace, fifoEmittedTrace, ih, rtlFifoOutStep_eq]
    rw [htrace]

/-! ## L8: transfer of the `Protocol.SyncFifo` interface theorems -/

theorem rtlFifoStep_output_stable (N : Nat) (s : RtlFifoState α N) (i : FifoInput α)
    (h : rtlFifoInv N s) (hval : (rtlFifoOut N s i).outValid = true)
    (hnr : i.outReady = false) :
    (rtlFifoOut N (rtlFifoStep N s i) i).outValid = true ∧
      (rtlFifoOut N (rtlFifoStep N s i) i).outData = (rtlFifoOut N s i).outData := by
  have hval' : fifoOutValid (rtlFifoAbs N s) = true := by
    have h2 : (fifoOut N (rtlFifoAbs N s)).outValid = true := by
      rw [← rtlFifo_out_eq N s i h]
      exact hval
    simpa [fifoOut] using h2
  have habs := fifoStep_output_stable N (rtlFifoAbs N s) i hval' hnr
  have hinv' := rtlFifo_inv_step N s i h
  constructor
  · have h1 : (rtlFifoOut N (rtlFifoStep N s i) i).outValid =
        (fifoOut N (rtlFifoAbs N (rtlFifoStep N s i))).outValid := by
      rw [rtlFifo_out_eq N _ i hinv']
    rw [h1, rtlFifo_one_step N s i h]
    exact habs.1
  · have h1 : (rtlFifoOut N (rtlFifoStep N s i) i).outData =
        (fifoOut N (rtlFifoAbs N (rtlFifoStep N s i))).outData := by
      rw [rtlFifo_out_eq N _ i hinv']
    rw [h1, rtlFifo_one_step N s i h]
    change (fifoStep N (rtlFifoAbs N s) i).head? = (rtlFifoOut N s i).outData
    rw [habs.2]
    have h3 : (rtlFifoOut N s i).outData = (rtlFifoAbs N s).head? := by
      rw [rtlFifo_out_eq N s i h]
      rfl
    rw [h3]

theorem rtlFifo_output_stable [Inhabited α] (N : Nat) (inp : Nat → FifoInput α) (t : Nat)
    (hval : (Rtl.obs (rtlFifoCircuit N) inp t).outValid = true)
    (hnr : (inp t).outReady = false) :
    (Rtl.obs (rtlFifoCircuit N) inp (t + 1)).outValid = true ∧
      (Rtl.obs (rtlFifoCircuit N) inp (t + 1)).outData =
        (Rtl.obs (rtlFifoCircuit N) inp t).outData := by
  unfold Rtl.obs
  rw [Rtl.run_succ]
  exact rtlFifoStep_output_stable N ((rtlFifoCircuit N).run inp t) (inp t)
    (rtlFifo_inv_holds N inp t) hval hnr

theorem rtlFifo_data_integrity [Inhabited α] (N : Nat) (inp : Nat → FifoInput α) (t : Nat) :
    rtlFifoEmittedTrace N inp t ++ rtlFifoAbs N (rtlFifoRun N inp t) =
      rtlFifoAcceptedTrace N inp t := by
  rw [rtlFifoEmittedTrace_eq, rtlFifoAcceptedTrace_eq, rtlFifo_trace]
  exact fifo_data_integrity N inp t

end RTLLink.Spec
