import RTLLink.BitVecExt
import RTLLink.Arithmetic.FullAdder

namespace RTLLink.Arithmetic

open RTLLink.Core

/-- Arbitrary-width `W`-bit ripple-carry adder returning `(sum, cout)`. -/
def rca : (W : Nat) → BitVec W → BitVec W → Bool → BitVec W × Bool
  | 0, _, _, cin => (0#0, cin)
  | W + 1, a, b, cin =>
    let (s0, c1) := fullAdder (lsb a) (lsb b) cin
    let (sHi, cout) := rca W (tail a) (tail b) c1
    (snocLsb s0 sHi, cout)

theorem rca_zero (a b : BitVec 0) (cin : Bool) :
    rca 0 a b cin = (0#0, cin) :=
  rfl

/-- Exact arithmetic specification of `rca` for any bit-width `W`. -/
theorem rca_toNat (W : Nat) (a b : BitVec W) (cin : Bool) :
    (rca W a b cin).1.toNat + (rca W a b cin).2.toNat * 2 ^ W =
      a.toNat + b.toNat + cin.toNat := by
  induction W generalizing cin with
  | zero =>
    have ha : a.toNat = 0 := by
      have := a.isLt
      omega
    have hb : b.toNat = 0 := by
      have := b.isLt
      omega
    simp [rca, ha, hb]
  | succ W ih =>
    simp only [rca]
    have hfa := fullAdder_spec (lsb a) (lsb b) cin
    have hih := ih (tail a) (tail b) (fullAdder (lsb a) (lsb b) cin).2
    have ha := lsb_add_two_tail a
    have hb := lsb_add_two_tail b
    rw [snocLsb_toNat]
    have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by
      rw [Nat.pow_succ]
      omega
    have hmul : (rca W (tail a) (tail b) (fullAdder (lsb a) (lsb b) cin).2).2.toNat * (2 * 2 ^ W) =
        2 * ((rca W (tail a) (tail b) (fullAdder (lsb a) (lsb b) cin).2).2.toNat * 2 ^ W) :=
      Nat.mul_left_comm _ 2 (2 ^ W)
    rw [hpow, hmul]
    omega

/-- The sum output of `rca` equals Lean's native modular `BitVec` addition for all `W`. -/
theorem rca_eq_add (W : Nat) (a b : BitVec W) (cin : Bool) :
    (rca W a b cin).1 = a + b + BitVec.ofNat W cin.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hsum := rca_toNat W a b cin
  have hlt : (rca W a b cin).1.toNat < 2 ^ W := (rca W a b cin).1.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod, Nat.mod_add_mod]
  have hmod : (a.toNat + b.toNat + cin.toNat) % 2 ^ W =
      ((rca W a b cin).1.toNat + (rca W a b cin).2.toNat * 2 ^ W) % 2 ^ W := by
    rw [hsum]
  rw [hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- The carry-out bit of `rca` is `true` iff the exact sum overflows `2 ^ W`. -/
theorem rca_cout_iff (W : Nat) (a b : BitVec W) (cin : Bool) :
    (rca W a b cin).2 = true ↔ 2 ^ W ≤ a.toNat + b.toNat + cin.toNat := by
  have hsum := rca_toNat W a b cin
  have hlt : (rca W a b cin).1.toNat < 2 ^ W := (rca W a b cin).1.isLt
  cases hcout : (rca W a b cin).2 <;> simp [hcout] at hsum ⊢ <;> omega

/-- `rca` is commutative in its two bitvector operands for any width `W`. -/
theorem rca_comm (W : Nat) (a b : BitVec W) (cin : Bool) :
    rca W a b cin = rca W b a cin := by
  induction W generalizing cin with
  | zero => rfl
  | succ W ih =>
    simp only [rca, fullAdder_comm (lsb a) (lsb b) cin]
    rw [ih (tail a) (tail b)]

end RTLLink.Arithmetic
