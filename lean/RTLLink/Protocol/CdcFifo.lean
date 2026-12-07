import Mathlib.Data.Nat.Init
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

/-!
# Two-clock FIFO with Gray-coded pointers (CDC)

A clock-domain-crossing (CDC) FIFO is the standard way to move data between
two asynchronous clocks.  The writer and reader keep *binary* pointers, but the
pointer that crosses the domain boundary is its **Gray code**, because
consecutive Gray codes differ in exactly one bit.  A receiver that samples the
bus while that bit is changing therefore sees either the old or the new pointer
("metastability resolved either way"), and because the decoded value is
monotone the resulting `full` / `empty` comparisons stay conservative.

This module gives a Lean 4 model of that argument and proves it:

* **Gray code** (`gray`, `gray_inj_on`, `gray_step_oneBit`,
  `sample_old_or_new`, `grayDecode_sample`): injective on `[0, 2^W)`,
  consecutive codes differ in exactly one bit, and any single-bit-corrupted
  sample decodes to the old or the new pointer.
* **Arbitrary relative clock speed** (`Clock`, `wTime`, `rTime`, `time_split`):
  a schedule assigns every global step to one of the two domains; no ratio
  between the clocks is assumed, and the two local times always sum to the
  global time.
* **FIFO safety and data integrity** (`cdcStep`, `cdcRun`, `no_overflow`,
  `no_underflow`, `pops_prefix`, `kth_pop`): for *every* schedule the
  occupancy never exceeds the depth, no pop occurs on an empty queue, and the
  emitted sequence is a prefix of the accepted writes, with the `k`-th pop
  equal to the `k`-th input.
* **Conservative sampling** (`sampled_pointer_conservative`,
  `stale_pointer_no_overflow`, `stale_pointer_nonempty`): a pointer sampled
  from the other domain is never ahead of the true pointer, so the depth /
  emptiness tests that use it never overflow or underflow.

Scope: pointers are natural numbers, so pointer wrap-around is not modelled;
the depth is a `Nat` and payloads are an arbitrary type.  This is a library /
engineering contribution: CDC FIFOs and Gray codes are textbook, and the
novelty claim is a machine-checked interleaving model plus its safety proofs,
not new mathematics.
-/

set_option autoImplicit false

namespace RTLLink.Protocol

variable {α : Type}

/-! ## Gray code -/

/-- Binary-reflected Gray code of a natural number. -/
def gray (n : Nat) : Nat := n ^^^ (n >>> 1)

/-- Bit `i` of the Gray code is the xor of bits `i` and `i + 1`. -/
theorem testBit_gray (n i : Nat) :
    (gray n).testBit i = (n.testBit i ^^ n.testBit (i + 1)) := by
  unfold gray
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 1 i]

theorem testBit_two_mul (a i : Nat) : (2 * a).testBit (i + 1) = a.testBit i := by
  have h : 2 * a = a <<< 1 := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [h, Nat.testBit_shiftLeft]
  simp

theorem testBit_two_mul_zero (a : Nat) : (2 * a).testBit 0 = false := by
  rw [Nat.testBit_zero]
  have : 2 * a % 2 = 0 := by omega
  simp [this]

theorem testBit_one_succ (i : Nat) : (1 : Nat).testBit (i + 1) = false :=
  Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))

theorem two_mul_xor (a b : Nat) : (2 * a) ^^^ (2 * b) = 2 * (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
      rw [Nat.testBit_xor, testBit_two_mul_zero, testBit_two_mul_zero,
        Bool.false_xor, testBit_two_mul_zero]
  | succ i =>
      rw [Nat.testBit_xor, testBit_two_mul, testBit_two_mul, testBit_two_mul,
        Nat.testBit_xor]

theorem two_mul_add_one_eq_xor (m : Nat) : 2 * m + 1 = (2 * m) ^^^ 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
      rw [Nat.testBit_xor, testBit_two_mul_zero, Nat.testBit_zero]
      have h : (2 * m + 1) % 2 = 1 := by omega
      rw [h]
      rfl
  | succ i =>
      rw [Nat.testBit_xor, testBit_two_mul, Nat.testBit_succ]
      have h : (2 * m + 1) / 2 = m := by omega
      rw [h, testBit_one_succ, Bool.xor_false]

theorem shiftRight_two_mul (m : Nat) : (2 * m) >>> 1 = m := by
  rw [Nat.shiftRight_eq_div_pow]
  norm_num

theorem shiftRight_two_mul_add_one (m : Nat) : (2 * m + 1) >>> 1 = m := by
  rw [Nat.shiftRight_eq_div_pow]
  norm_num
  omega

theorem even_step (m : Nat) : (2 * m) ^^^ (2 * m + 1) = 1 := by
  calc (2 * m) ^^^ (2 * m + 1)
      = (2 * m) ^^^ ((2 * m) ^^^ 1) := by rw [two_mul_add_one_eq_xor]
    _ = ((2 * m) ^^^ (2 * m)) ^^^ 1 := by rw [← Nat.xor_assoc]
    _ = 1 := by rw [Nat.xor_self, Nat.zero_xor]

theorem odd_step (m : Nat) :
    (2 * m + 1) ^^^ (2 * (m + 1)) =
      (m ^^^ (m + 1)) + (m ^^^ (m + 1)) + 1 := by
  calc (2 * m + 1) ^^^ (2 * (m + 1))
      = ((2 * m) ^^^ 1) ^^^ (2 * (m + 1)) := by rw [two_mul_add_one_eq_xor]
    _ = ((2 * m) ^^^ (2 * (m + 1))) ^^^ 1 := by
          rw [Nat.xor_assoc, Nat.xor_comm 1 (2 * (m + 1)), ← Nat.xor_assoc]
    _ = (2 * (m ^^^ (m + 1))) ^^^ 1 := by rw [two_mul_xor]
    _ = 2 * (m ^^^ (m + 1)) + 1 := by rw [← two_mul_add_one_eq_xor]
    _ = (m ^^^ (m + 1)) + (m ^^^ (m + 1)) + 1 := by rw [Nat.two_mul]

theorem xor_cancel_right (a b m : Nat) : (a ^^^ m) ^^^ (b ^^^ m) = a ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases m.testBit i <;> rfl

theorem gray_even (m : Nat) : gray (2 * m + 1) ^^^ gray (2 * m) = 1 := by
  unfold gray
  rw [shiftRight_two_mul, shiftRight_two_mul_add_one]
  rw [xor_cancel_right, Nat.xor_comm (2 * m + 1) (2 * m), even_step]

/-- `n ^^^ (n + 1)` is a mask of low ones. -/
theorem xor_succ_eq_mask (n : Nat) : ∃ k, n ^^^ (n + 1) = 2 ^ k - 1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      refine ⟨1, ?_⟩
      rw [show m + m = 2 * m by omega, even_step]
      norm_num
    · subst hm
      obtain ⟨k, hk⟩ := ih m (by omega)
      refine ⟨k + 1, ?_⟩
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, odd_step, hk,
        Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

theorem xor_swap (a b c d : Nat) :
    (a ^^^ c) ^^^ (b ^^^ d) = (a ^^^ b) ^^^ (c ^^^ d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;>
    cases d.testBit i <;> rfl

theorem testBit_two_pow_sub_one (k i : Nat) :
    (2 ^ k - 1).testBit i = decide (i < k) := by
  induction k generalizing i with
  | zero =>
      have h : 2 ^ 0 - 1 = 0 := by norm_num
      rw [h, Nat.zero_testBit]
      simp
  | succ k ih =>
      have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      rw [h]
      cases i with
      | zero =>
          rw [Nat.testBit_zero]
          have h1 : (2 * (2 ^ k - 1) + 1) % 2 = 1 := by omega
          rw [h1]
          simp
      | succ i =>
          have hx : 2 * (2 ^ k - 1) + 1 = (2 * (2 ^ k - 1)) ^^^ 1 :=
            two_mul_add_one_eq_xor _
          rw [hx, Nat.testBit_xor, testBit_two_mul, ih i, testBit_one_succ,
            Bool.xor_false]
          simp

theorem mask_xor_mask_succ (b : Nat) :
    (2 ^ (b + 1) - 1) ^^^ (2 ^ b - 1) = 2 ^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_two_pow_sub_one, testBit_two_pow_sub_one,
    Nat.testBit_two_pow]
  rcases Nat.lt_or_ge i b with h | h
  · have h1 : i < b + 1 := by omega
    rw [decide_eq_true h, decide_eq_true h1,
      decide_eq_false (by omega : ¬ b = i)]
    rfl
  · rcases Nat.lt_or_ge i (b + 1) with h' | h'
    · have hib : i = b := by omega
      rw [hib, decide_eq_true (Nat.lt_succ_self b),
        decide_eq_false (Nat.lt_irrefl b), decide_eq_true rfl]
      rfl
    · rw [decide_eq_false (by omega), decide_eq_false (by omega),
        decide_eq_false (by omega : ¬ b = i)]
      rfl

theorem gray_odd (m b : Nat) (hb : m ^^^ (m + 1) = 2 ^ b - 1) :
    gray (2 * (m + 1)) ^^^ gray (2 * m + 1) = 2 ^ b := by
  unfold gray
  rw [shiftRight_two_mul, shiftRight_two_mul_add_one]
  have h1 : (m + 1) ^^^ m = 2 ^ b - 1 := by rw [Nat.xor_comm, hb]
  have h2 : (2 * (m + 1)) ^^^ (2 * m + 1) = 2 * (2 ^ b - 1) + 1 := by
    rw [Nat.xor_comm, odd_step, hb, Nat.two_mul]
  rw [xor_swap, h2, h1]
  have h3 : 2 * (2 ^ b - 1) + 1 = 2 ^ (b + 1) - 1 := by
    have h4 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega
  rw [h3, mask_xor_mask_succ]

/-- Consecutive Gray codes differ in exactly one bit. -/
theorem gray_step_oneBit (n : Nat) : ∃ k, gray (n + 1) ^^^ gray n = 2 ^ k := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    refine ⟨0, ?_⟩
    rw [show m + m = 2 * m by omega, gray_even, Nat.pow_zero]
  · subst hm
    obtain ⟨b, hb⟩ := xor_succ_eq_mask m
    refine ⟨b, ?_⟩
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    exact gray_odd m b hb

/-- Bits away from the changing position agree between `gray n` and
`gray (n + 1)`: this is the hypothesis a synchronizer can rely on. -/
theorem sample_bit_agree {n k : Nat} (hk : gray (n + 1) ^^^ gray n = 2 ^ k) :
    ∀ i, i ≠ k → (gray (n + 1)).testBit i = (gray n).testBit i := by
  intro i hi
  have h : (gray (n + 1)).testBit i =
      (((gray (n + 1) ^^^ gray n) ^^^ gray n)).testBit i := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [h, hk, Nat.testBit_xor, Nat.testBit_two_pow,
    decide_eq_false (by omega), Bool.false_xor]

/-- The Gray code is injective on `[0, 2 ^ W)`. -/
theorem gray_inj_on {W n m : Nat} (hn : n < 2 ^ W) (hm : m < 2 ^ W)
    (h : gray n = gray m) : n = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  have key : ∀ k, k ≤ W → n.testBit k = m.testBit k := by
    intro k
    exact Nat.decreasingInduction
      (motive := fun k _ => n.testBit k = m.testBit k)
      (fun j _ ih => by
        have hb : (n.testBit j ^^ n.testBit (j + 1)) =
            (m.testBit j ^^ m.testBit (j + 1)) := by
          rw [← testBit_gray, ← testBit_gray, h]
        rw [ih] at hb
        cases hj : n.testBit j <;> cases hmj : m.testBit j <;>
          simp_all)
      (by rw [Nat.testBit_lt_two_pow hn, Nat.testBit_lt_two_pow hm])
  by_cases hi : i ≤ W
  · exact key i hi
  · push Not at hi
    have h1 : n < 2 ^ i :=
      lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (le_of_lt hi))
    have h2 : m < 2 ^ i :=
      lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (le_of_lt hi))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-! ## Metastable sampling -/

/-- If `x` has no bit set outside position `k`, it is `0` or `2 ^ k`. -/
theorem eq_zero_or_two_pow_of_testBit {x k : Nat}
    (h : ∀ i, i ≠ k → x.testBit i = false) : x = 0 ∨ x = 2 ^ k := by
  cases hk : x.testBit k
  · left
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hik : i = k
    · subst hik
      rw [hk, Nat.zero_testBit]
    · rw [h i hik, Nat.zero_testBit]
  · right
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hik : i = k
    · subst hik
      rw [Nat.testBit_two_pow, decide_eq_true rfl, hk]
    · rw [h i hik, Nat.testBit_two_pow, decide_eq_false (by omega)]

/-- A sample that can only differ from `gray n` in the one bit that the
increment `n -> n + 1` changes is either the old or the new code. -/
theorem sample_old_or_new {n k s : Nat}
    (hk : gray (n + 1) ^^^ gray n = 2 ^ k)
    (hs : ∀ i, i ≠ k → s.testBit i = (gray n).testBit i) :
    s = gray n ∨ s = gray (n + 1) := by
  have hd : ∀ i, i ≠ k → (s ^^^ gray n).testBit i = false := by
    intro i hi
    rw [Nat.testBit_xor, hs i hi, Bool.xor_self]
  have cancel (x y : Nat) : (x ^^^ y) ^^^ y = x := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rcases eq_zero_or_two_pow_of_testBit hd with h | h
  · left
    rw [← cancel s (gray n), h, Nat.zero_xor]
  · right
    rw [← cancel s (gray n), h, ← cancel (gray (n + 1)) (gray n), hk]

/-- Decode a Gray code back to the binary pointer, on `[0, 2 ^ W)`. -/
noncomputable def grayDecode (W g : Nat) : Nat :=
  if h : ∃ n, n < 2 ^ W ∧ gray n = g then Classical.choose h else 0

theorem grayDecode_gray {W n : Nat} (hn : n < 2 ^ W) :
    grayDecode W (gray n) = n := by
  have h : ∃ m, m < 2 ^ W ∧ gray m = gray n := ⟨n, hn, rfl⟩
  unfold grayDecode
  rw [dif_pos h]
  exact gray_inj_on (Classical.choose_spec h).1 hn
    (Classical.choose_spec h).2

/-- A single-bit-corrupted sample of a Gray-coded pointer decodes to the old
or the new binary pointer. -/
theorem grayDecode_sample {W n k s : Nat} (hn : n + 1 < 2 ^ W)
    (hk : gray (n + 1) ^^^ gray n = 2 ^ k)
    (hs : ∀ i, i ≠ k → s.testBit i = (gray n).testBit i) :
    grayDecode W s = n ∨ grayDecode W s = n + 1 := by
  rcases sample_old_or_new hk hs with h | h
  · rw [h, grayDecode_gray (by omega)]
    exact Or.inl rfl
  · rw [h, grayDecode_gray hn]
    exact Or.inr rfl

/-- A sampled pointer never runs ahead of the true pointer: if the true
pointer has already advanced past `n + 1`, the sample decodes to at most it. -/
theorem sampled_pointer_conservative {W n r k s : Nat} (hn : n + 1 < 2 ^ W)
    (hk : gray (n + 1) ^^^ gray n = 2 ^ k)
    (hs : ∀ i, i ≠ k → s.testBit i = (gray n).testBit i)
    (hr : n + 1 ≤ r) : grayDecode W s ≤ r := by
  rcases grayDecode_sample hn hk hs with h | h <;> omega

/-! ## Two clock domains -/

/-- The clock domain that advances on a global step. -/
inductive Clock where
  | writer
  | reader
  deriving DecidableEq

/-- Number of writer ticks among the first `t` global steps. -/
def wTime (sched : Nat → Clock) : Nat → Nat
  | 0 => 0
  | t + 1 => if sched t = Clock.writer then wTime sched t + 1 else wTime sched t

/-- Number of reader ticks among the first `t` global steps. -/
def rTime (sched : Nat → Clock) : Nat → Nat
  | 0 => 0
  | t + 1 => if sched t = Clock.reader then rTime sched t + 1 else rTime sched t

/-- Every step belongs to exactly one domain, so the two local times sum to
the global time: no relative speed (ratio, stutter, burst) is excluded. -/
theorem time_split (sched : Nat → Clock) (t : Nat) :
    wTime sched t + rTime sched t = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h1 : wTime sched (t + 1) =
          (if sched t = Clock.writer then wTime sched t + 1 else wTime sched t) := rfl
      have h2 : rTime sched (t + 1) =
          (if sched t = Clock.reader then rTime sched t + 1 else rTime sched t) := rfl
      rw [h1, h2]
      by_cases h : sched t = Clock.writer
      · rw [if_pos h, if_neg (by rw [h]; exact fun hh => Clock.noConfusion hh)]
        omega
      · have h2' : sched t = Clock.reader := by
          cases hs : sched t <;> simp_all
        rw [if_neg h, if_pos h2']
        omega

/-! ## FIFO state and step -/

/-- Accepted writes and emitted reads, oldest first. -/
structure CdcState (α : Type) where
  pushed : List α
  pops : List α

/-- One global step: the writer pushes the next input if there is room, the
reader emits the oldest pending value if there is one. -/
def cdcStep (depth : Nat) (sched : Nat → Clock) (inp : Nat → α) (t : Nat)
    (s : CdcState α) : CdcState α :=
  match sched t with
  | Clock.writer =>
      if s.pushed.length - s.pops.length < depth then
        { s with pushed := s.pushed ++ [inp s.pushed.length] }
      else s
  | Clock.reader =>
      match s.pushed[s.pops.length]? with
      | some d => { s with pops := s.pops ++ [d] }
      | none => s

/-- Run the two-clock FIFO for `t` global steps. -/
def cdcRun (depth : Nat) (sched : Nat → Clock) (inp : Nat → α) :
    Nat → CdcState α
  | 0 => ⟨[], []⟩
  | t + 1 => cdcStep depth sched inp t (cdcRun depth sched inp t)

/-- Every accepted write is the next input value, in acceptance order. -/
def PushedOk (inp : Nat → α) (s : CdcState α) : Prop :=
  s.pushed = (List.range s.pushed.length).map inp

/-- Every emitted value is the next accepted write, in emission order. -/
def PopsOk (inp : Nat → α) (s : CdcState α) : Prop :=
  s.pops = (List.range s.pops.length).map inp

/-- Occupancy is non-negative and never exceeds the depth. -/
def Bounded (depth : Nat) (s : CdcState α) : Prop :=
  s.pops.length ≤ s.pushed.length ∧ s.pushed.length - s.pops.length ≤ depth

theorem getElem?_range_map (inp : Nat → α) (n k : Nat) :
    ((List.range n).map inp)[k]? = if k < n then some (inp k) else none := by
  induction n generalizing k with
  | zero =>
      have h : List.range 0 = [] := rfl
      rw [h]
      simp
  | succ n ih =>
      rw [List.range_succ, List.map_append]
      rw [List.getElem?_append]
      simp only [List.length_map, List.length_range]
      by_cases hk : k < n
      · rw [if_pos hk, ih k, if_pos hk, if_pos (by omega)]
      · rw [if_neg hk]
        by_cases hk' : k = n
        · subst hk'
          simp
        · have h1 : ¬ k - n < 1 := by omega
          rw [List.getElem?_eq_none (by simp; omega), if_neg (by omega)]

theorem pushed_ok_step (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) {s : CdcState α} (h : PushedOk inp s) :
    PushedOk inp (cdcStep depth sched inp t s) := by
  unfold PushedOk at h ⊢
  unfold cdcStep
  split
  · split
    · rw [List.length_append]
      simp only [List.length_singleton]
      rw [List.range_succ, List.map_append, h]
      simp
    · assumption
  · split
    · assumption
    · assumption

theorem pops_ok_step (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) {s : CdcState α} (hp : PushedOk inp s) (hr : PopsOk inp s) :
    PopsOk inp (cdcStep depth sched inp t s) := by
  unfold PopsOk at hr ⊢
  unfold PushedOk at hp
  unfold cdcStep
  split
  · split
    · assumption
    · assumption
  · split
    · rename_i d hd
      have hget : s.pushed[s.pops.length]? = some d := hd
      rw [hp, getElem?_range_map] at hget
      have hlt : s.pops.length < s.pushed.length := by
        by_contra hge
        push Not at hge
        rw [if_neg (by omega)] at hget
        simp at hget
      rw [if_pos hlt] at hget
      have hd' : d = inp s.pops.length := (Option.some.inj hget).symm
      rw [List.length_append]
      simp only [List.length_singleton]
      rw [List.range_succ, List.map_append, hr, hd']
      simp
    · assumption

theorem bounded_step (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) {s : CdcState α} (h : Bounded depth s) :
    Bounded depth (cdcStep depth sched inp t s) := by
  unfold Bounded at h ⊢
  unfold cdcStep
  split
  · split
    · rw [List.length_append]
      simp only [List.length_singleton]
      omega
    · assumption
  · split
    · rename_i d hd
      have : s.pops.length < s.pushed.length := by
        by_contra hge
        push Not at hge
        rw [List.getElem?_eq_none (by simpa using hge)] at hd
        simp at hd
      rw [List.length_append]
      simp only [List.length_singleton]
      omega
    · assumption

theorem pushed_ok_run (depth : Nat) (sched : Nat → Clock) (inp : Nat → α) :
    ∀ t, PushedOk inp (cdcRun depth sched inp t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => exact pushed_ok_step depth sched inp t ih

theorem pops_ok_run (depth : Nat) (sched : Nat → Clock) (inp : Nat → α) :
    ∀ t, PopsOk inp (cdcRun depth sched inp t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
      exact pops_ok_step depth sched inp t
        (pushed_ok_run depth sched inp t) ih

theorem bounded_run (depth : Nat) (sched : Nat → Clock) (inp : Nat → α) :
    ∀ t, Bounded depth (cdcRun depth sched inp t) := by
  intro t
  induction t with
  | zero =>
      unfold Bounded cdcRun
      simp
  | succ t ih => exact bounded_step depth sched inp t ih

/-! ## FIFO correctness -/

/-- No pop ever occurs on an empty FIFO, under any schedule. -/
theorem no_underflow (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) :
    (cdcRun depth sched inp t).pops.length ≤
      (cdcRun depth sched inp t).pushed.length :=
  (bounded_run depth sched inp t).1

/-- The occupancy never exceeds the depth, under any schedule. -/
theorem no_overflow (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) :
    (cdcRun depth sched inp t).pushed.length -
      (cdcRun depth sched inp t).pops.length ≤ depth :=
  (bounded_run depth sched inp t).2

/-- The emitted sequence is a prefix of the accepted writes: no loss,
duplication or reordering, independent of the relative clock speed. -/
theorem pops_prefix (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) :
    (cdcRun depth sched inp t).pops =
      (cdcRun depth sched inp t).pushed.take
        (cdcRun depth sched inp t).pops.length := by
  have hp := pushed_ok_run depth sched inp t
  have hr := pops_ok_run depth sched inp t
  have hb := bounded_run depth sched inp t
  unfold PushedOk at hp
  unfold PopsOk at hr
  rw [hr, hp, ← List.map_take, List.take_range]
  simp only [List.length_map, List.length_range, Nat.min_eq_left hb.1]

/-- Schedule independence: the `k`-th emitted value is the `k`-th accepted
write, i.e. the input `inp k`, whatever the interleaving. -/
theorem kth_pop (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t k : Nat) (hk : k < (cdcRun depth sched inp t).pops.length) :
    (cdcRun depth sched inp t).pops[k] = inp k := by
  have hr := pops_ok_run depth sched inp t
  unfold PopsOk at hr
  have h1 : (cdcRun depth sched inp t).pops[k]? = some (inp k) := by
    rw [hr, getElem?_range_map, if_pos hk]
  have h2 : (cdcRun depth sched inp t).pops[k]? =
      some ((cdcRun depth sched inp t).pops[k]) :=
    List.getElem?_eq_getElem hk
  rw [h1] at h2
  exact (Option.some.inj h2).symm

/-! ## Conservative pointer crossing -/

/-- Stale reader pointer: if the writer compares against an old reader
pointer, "not full" is still a safe conclusion. -/
theorem stale_pointer_no_overflow {depth w r p : Nat} (hp : p ≤ r)
    (h : w - p < depth) : w - r < depth := by
  omega

/-- Stale writer pointer: if the reader compares against an old writer
pointer, "non-empty" is still a safe conclusion. -/
theorem stale_pointer_nonempty {w r q : Nat} (hq : q ≤ w) (h : r < q) :
    r < w := by
  omega

end RTLLink.Protocol
