import RTLLink.Tactics

namespace RTLLink.Core

/-- Least significant bit of a non-empty bitvector. -/
def lsb {W : Nat} (x : BitVec (W + 1)) : Bool :=
  (x.toNat % 2) == 1

/-- Upper `W` bits of a `(W + 1)`-bit vector (logical right shift by 1). -/
def tail {W : Nat} (x : BitVec (W + 1)) : BitVec W :=
  BitVec.ofNat W (x.toNat / 2)

/-- Construct a `(W + 1)`-bit vector by prepending `b` as the LSB to `hi`. -/
def snocLsb {W : Nat} (b : Bool) (hi : BitVec W) : BitVec (W + 1) :=
  BitVec.ofNat (W + 1) (b.toNat + 2 * hi.toNat)

@[hw_simp, simp]
theorem lsb_toNat {W : Nat} (x : BitVec (W + 1)) :
    (lsb x).toNat = x.toNat % 2 := by
  unfold lsb
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]

theorem lsb_eq_getLsbD {W : Nat} (x : BitVec (W + 1)) :
    lsb x = x.getLsbD 0 := by
  unfold lsb
  simp [BitVec.getLsbD, Nat.testBit]

@[hw_simp, simp]
theorem tail_toNat {W : Nat} (x : BitVec (W + 1)) :
    (tail x).toNat = x.toNat / 2 := by
  unfold tail
  rw [BitVec.toNat_ofNat]
  have hlt : x.toNat < 2 ^ (W + 1) := x.isLt
  have hpow : 2 ^ (W + 1) = 2 ^ W * 2 := Nat.pow_succ 2 W
  apply Nat.mod_eq_of_lt
  omega

@[hw_simp, simp]
theorem snocLsb_toNat {W : Nat} (b : Bool) (hi : BitVec W) :
    (snocLsb b hi).toNat = b.toNat + 2 * hi.toNat := by
  unfold snocLsb
  rw [BitVec.toNat_ofNat]
  have hhi : hi.toNat < 2 ^ W := hi.isLt
  have hb : b.toNat ≤ 1 := bool_toNat_le_one b
  have hpow : 2 ^ (W + 1) = 2 ^ W * 2 := Nat.pow_succ 2 W
  apply Nat.mod_eq_of_lt
  omega

theorem lsb_add_two_tail {W : Nat} (x : BitVec (W + 1)) :
    (lsb x).toNat + 2 * (tail x).toNat = x.toNat := by
  rw [lsb_toNat, tail_toNat]
  omega

@[hw_simp, simp]
theorem snocLsb_lsb_tail {W : Nat} (x : BitVec (W + 1)) :
    snocLsb (lsb x) (tail x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [snocLsb_toNat, lsb_add_two_tail]

@[hw_simp, simp]
theorem lsb_snocLsb {W : Nat} (b : Bool) (hi : BitVec W) :
    lsb (snocLsb b hi) = b := by
  unfold lsb
  rw [snocLsb_toNat]
  cases b <;> simp [Nat.add_mod]

@[hw_simp, simp]
theorem tail_snocLsb {W : Nat} (b : Bool) (hi : BitVec W) :
    tail (snocLsb b hi) = hi := by
  apply BitVec.eq_of_toNat_eq
  rw [tail_toNat, snocLsb_toNat]
  cases b <;> simp <;> omega

end RTLLink.Core
