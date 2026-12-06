import RTLLink.BitVecExt
import RTLLink.Arithmetic.FullAdder
import RTLLink.Arithmetic.RippleCarryAdder

namespace RTLLink.Arithmetic

open RTLLink.Core

/-!
# Parallel-prefix adder

This file develops a structural, arbitrary-width parallel-prefix adder built on
the classic *generate / propagate* monoid.  A bit position contributes the pair
`(g, p) = (a && b, a || b)`.  Two adjacent segments are combined with
`prefixOp`, whose identity is `prefixId = (false, true)`.

The main results are:

* `prefixOp_assoc` — the generate/propagate combination is associative.
* `prefixAdder_eq_rca` — the prefix adder is structurally equivalent to `rca`.
* `prefixAdder_toNat` / `prefixAdder_eq_add` — its numeric specification.
-/

/-- Prefix combination of generate/propagate pairs `(gₕ, pₕ)` (high segment) and
    `(gₗ, pₗ)` (low segment). -/
def prefixOp (x y : Bool × Bool) : Bool × Bool :=
  (x.1 || (x.2 && y.1), x.2 && y.2)

/-- Monoid identity of `prefixOp`: nothing generates, everything propagates. -/
def prefixId : Bool × Bool :=
  (false, true)

/-- Per-bit generate/propagate pair. -/
def gpBit (a b : Bool) : Bool × Bool :=
  (a && b, a || b)

/-- `prefixOp` is associative, so prefix combination can be reassociated freely. -/
theorem prefixOp_assoc (x y z : Bool × Bool) :
    prefixOp (prefixOp x y) z = prefixOp x (prefixOp y z) := by
  obtain ⟨gx, px⟩ := x
  obtain ⟨gy, py⟩ := y
  obtain ⟨gz, pz⟩ := z
  cases gx <;> cases px <;> cases gy <;> cases py <;> cases gz <;> cases pz <;>
    simp [prefixOp]

@[simp] theorem prefixOp_id_left (x : Bool × Bool) : prefixOp prefixId x = x := by
  obtain ⟨g, p⟩ := x
  cases g <;> cases p <;> simp [prefixOp, prefixId]

@[simp] theorem prefixOp_id_right (x : Bool × Bool) : prefixOp x prefixId = x := by
  obtain ⟨g, p⟩ := x
  cases g <;> cases p <;> simp [prefixOp, prefixId]

/-- Combining a bit's `gp` with the segment below it and extracting the carry-out
    agrees with the full-adder carry. -/
theorem prefixOp_gpBit_carry (a0 b0 cin : Bool) (acc : Bool × Bool) :
    ((prefixOp (gpBit a0 b0) acc).1 || ((prefixOp (gpBit a0 b0) acc).2 && cin)) =
      (fullAdder a0 b0 (acc.1 || (acc.2 && cin))).2 := by
  obtain ⟨g, p⟩ := acc
  cases g <;> cases p <;> cases a0 <;> cases b0 <;> cases cin <;>
    simp [prefixOp, gpBit, fullAdder]

/-- Reversed-ordering form used by the bottom-up `gpOf` reduction: carrying a
    higher segment over a single bit. -/
theorem prefixOp_carry_gpBit (acc : Bool × Bool) (a0 b0 cin : Bool) :
    ((prefixOp acc (gpBit a0 b0)).1 || ((prefixOp acc (gpBit a0 b0)).2 && cin)) =
      (acc.1 || (acc.2 && (fullAdder a0 b0 cin).2)) := by
  obtain ⟨g, p⟩ := acc
  cases g <;> cases p <;> cases a0 <;> cases b0 <;> cases cin <;>
    simp [prefixOp, gpBit, fullAdder]

/-- Structural parallel-prefix sum of a `W`-bit slice.  The accumulator `acc`
    holds the prefix generate/propagate pair of every bit position below the
    current one; the carry into each bit is `acc.1 || (acc.2 && cin)`. -/
def prefixSum : (W : Nat) → BitVec W → BitVec W → Bool → Bool × Bool → BitVec W
  | 0, _, _, _, _ => 0#0
  | W + 1, a, b, cin, acc =>
    let c := acc.1 || (acc.2 && cin)
    let s0 := xor (xor (lsb a) (lsb b)) c
    snocLsb s0 (prefixSum W (tail a) (tail b) cin (prefixOp (gpBit (lsb a) (lsb b)) acc))

/-- Combined generate/propagate pair of an entire `W`-bit block. -/
def gpOf : (W : Nat) → BitVec W → BitVec W → Bool × Bool
  | 0, _, _ => prefixId
  | W + 1, a, b => prefixOp (gpOf W (tail a) (tail b)) (gpBit (lsb a) (lsb b))

/-- Arbitrary-width structural parallel-prefix adder returning `(sum, cout)`. -/
def prefixAdder (W : Nat) (a b : BitVec W) (cin : Bool) : BitVec W × Bool :=
  (prefixSum W a b cin prefixId,
   (gpOf W a b).1 || ((gpOf W a b).2 && cin))

/-- Functional specification of `prefixSum`: it equals the ripple-carry adder's
    sum with the carry-in induced by the running prefix pair `acc`. -/
theorem prefixSum_spec (W : Nat) (a b : BitVec W) (cin : Bool) (acc : Bool × Bool) :
    prefixSum W a b cin acc = (rca W a b (acc.1 || (acc.2 && cin))).1 := by
  induction W generalizing acc with
  | zero => rfl
  | succ W ih =>
    simp only [prefixSum, rca]
    rw [← prefixOp_gpBit_carry (lsb a) (lsb b) cin acc]
    rw [ih (tail a) (tail b) (prefixOp (gpBit (lsb a) (lsb b)) acc)]
    simp only [fullAdder]

/-- The carry-out derived from `gpOf` equals the ripple-carry adder's carry-out. -/
theorem gpOf_cout (W : Nat) (a b : BitVec W) (cin : Bool) :
    ((gpOf W a b).1 || ((gpOf W a b).2 && cin)) = (rca W a b cin).2 := by
  induction W generalizing cin with
  | zero => simp [gpOf, prefixId, rca]
  | succ W ih =>
    simp only [gpOf, rca]
    rw [prefixOp_carry_gpBit (gpOf W (tail a) (tail b)) (lsb a) (lsb b) cin]
    exact ih (tail a) (tail b) ((fullAdder (lsb a) (lsb b) cin).2)

/-- The parallel-prefix adder is structurally equivalent to the ripple-carry adder. -/
theorem prefixAdder_eq_rca (W : Nat) (a b : BitVec W) (cin : Bool) :
    prefixAdder W a b cin = rca W a b cin := by
  unfold prefixAdder
  rw [prefixSum_spec W a b cin prefixId, gpOf_cout W a b cin]
  simp only [prefixId, Bool.false_or, Bool.true_and]

/-- Exact arithmetic specification of `prefixAdder` for any bit-width `W`. -/
theorem prefixAdder_toNat (W : Nat) (a b : BitVec W) (cin : Bool) :
    (prefixAdder W a b cin).1.toNat + (prefixAdder W a b cin).2.toNat * 2 ^ W =
      a.toNat + b.toNat + cin.toNat := by
  rw [prefixAdder_eq_rca]
  exact rca_toNat W a b cin

/-- The sum output of `prefixAdder` equals Lean's native modular `BitVec` addition. -/
theorem prefixAdder_eq_add (W : Nat) (a b : BitVec W) (cin : Bool) :
    (prefixAdder W a b cin).1 = a + b + BitVec.ofNat W cin.toNat := by
  rw [prefixAdder_eq_rca]
  exact rca_eq_add W a b cin

/-- Carry-out of `prefixAdder` is high iff the exact sum overflows `2 ^ W`. -/
theorem prefixAdder_cout_iff (W : Nat) (a b : BitVec W) (cin : Bool) :
    (prefixAdder W a b cin).2 = true ↔ 2 ^ W ≤ a.toNat + b.toNat + cin.toNat := by
  rw [prefixAdder_eq_rca]
  exact rca_cout_iff W a b cin

end RTLLink.Arithmetic
