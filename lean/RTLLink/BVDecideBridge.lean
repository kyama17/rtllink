/-
# `bv_decide` bridge: fixed-width leaves for arbitrary-width hardware proofs

RTLLink's arithmetic library proves its specifications for **all** bit widths
(`∀ W`), by structural induction on `W`:

* `RTLLink.Arithmetic.rca_eq_add`
  `(rca W a b cin).1 = a + b + BitVec.ofNat W cin.toNat`
* `RTLLink.Arithmetic.prefixAdder_eq_rca`
  `prefixAdder W a b cin = rca W a b cin`

These are the strongest possible statements, but they are *interactive* proofs:
the induction invariant, the `snocLsb`/`tail` arithmetic, and the carry
bookkeeping all have to be discovered by hand.

This file demonstrates the complementary **hybrid** strategy: at a concrete
width, hand the same obligations to Lean 4's verified bit-blasting tactic
`bv_decide` (`Std.Tactic.BVDecide`, CaDiCaL + LRAT proof checking).  `bv_decide`
needs no induction invariant, but it only works on *closed-width* goals and its
cost grows with the number of bits (see `docs/benchmark_scaling.md` and
`scripts/benchmark_scaling.py`).

The two approaches are not in competition: the `∀ W` inductive theorem is the
specification, and `bv_decide` is an independent, proof-producing cross-check of
concrete instances.  The theorems below are therefore deliberately duplicated:
the `*_bv_decide_*` versions are proved by SAT, while the `*_at_*_via_induction`
versions are one-line corollaries of the arbitrary-width inductive theorems.

The module is Mathlib-free (`Std.Tactic.BVDecide` + the two Mathlib-free
arithmetic modules), so it stays cheap to build and easy to benchmark.

Trust note: `bv_decide` native-checks its LRAT certificate, so each theorem
records an automatically generated
`Std.Tactic.BVDecide.Reflect.verifyBVExpr ... = true` trust axiom.  This file
declares **no** hand-written axioms or unfinished placeholders of its own; the generated axiom is
inherent to the `bv_decide` tactic and is the reason it is fast.
-/
import Std.Tactic.BVDecide
import RTLLink.Arithmetic.RippleCarryAdder
import RTLLink.Arithmetic.PrefixAdder

set_option autoImplicit false
set_option maxHeartbeats 1000000
-- Needed when `simp` unfolds the structural `rca`/`prefixSum` recursion at 64 bits.
set_option maxRecDepth 10000

namespace RTLLink.Spec

open RTLLink.Arithmetic
open RTLLink.Core

/-! ## Bridge lemmas: from `toNat` recursion to supported bitvector operations

`rca` and `prefixSum` are written with `lsb`, `tail`, and `snocLsb`, which are
defined through `toNat`, `%`, and `/`.  `bv_decide` cannot bit-blast those
primitives, so the proofs below first rewrite them to operations that live in
the supported fragment (`getLsbD`, `extractLsb'`, and `++`/`ofBool`).

These lemmas are reusable for *any* fixed-width lemma about `rca`, `prefixSum`,
`gpOf`, or `prefixAdder`. -/

/-- `tail` is exactly the low `W` bits starting at bit 1, i.e. `extractLsb' 1 W`. -/
theorem tail_eq_extractLsb' {W : Nat} (x : BitVec (W + 1)) :
    tail x = BitVec.extractLsb' 1 W x := by
  apply BitVec.eq_of_toNat_eq
  rw [tail_toNat, BitVec.extractLsb'_toNat]
  have hlt : x.toNat < 2 ^ (W + 1) := x.isLt
  have hshift : x.toNat >>> 1 = x.toNat / 2 := by
    simp [Nat.shiftRight_eq_div_pow]
  rw [hshift]
  have hmod : x.toNat / 2 % 2 ^ W = x.toNat / 2 := by
    apply Nat.mod_eq_of_lt
    omega
  rw [hmod]

/-- `snocLsb b hi` is the append of `hi` with the one-bit vector `ofBool b`. -/
theorem snocLsb_eq_append {W : Nat} (b : Bool) (hi : BitVec W) :
    snocLsb b hi = hi ++ BitVec.ofBool b := by
  apply BitVec.eq_of_toNat_eq
  rw [snocLsb_toNat, BitVec.toNat_append_eq_mul_add]
  simp only [BitVec.toNat_ofBool, Nat.reducePow]
  omega

/-! ## Generic bitvector identities (closed width, no hardware definitions)

These are the bread-and-butter `bv_decide` goals: pure `BitVec` algebra that is
painful by hand but handled directly by bit-blasting. -/

/-- Fixed-width (16-bit) commutativity of bitvector addition, by SAT. -/
theorem bv_decide_add_comm_16 (a b : BitVec 16) : a + b = b + a := by
  bv_decide

/-- Fixed-width (16-bit) associativity of bitvector addition, by SAT. -/
theorem bv_decide_add_assoc_16 (a b c : BitVec 16) :
    a + b + c = a + (b + c) := by
  bv_decide

/-- 32-bit addition is commutative; the same proof obligation at twice the width. -/
theorem bv_decide_add_comm_32 (a b : BitVec 32) : a + b = b + a := by
  bv_decide

/-- 32-bit addition is associative. -/
theorem bv_decide_add_assoc_32 (a b c : BitVec 32) :
    a + b + c = a + (b + c) := by
  bv_decide

/-- Doubling a 16-bit word is the same as adding it to itself. -/
theorem bv_decide_mul_double_16 (a : BitVec 16) : a * 2#16 = a + a := by
  bv_decide

/-- Doubling a 32-bit word is the same as adding it to itself. -/
theorem bv_decide_mul_double_32 (a : BitVec 32) : a * 2#32 = a + a := by
  bv_decide

/-- Masking the low nibble and then truncating to 4 bits is just truncation:
this is the bit-level form of `truncLow`. -/
theorem bv_decide_trunc_mask_8 (a : BitVec 8) :
    (a &&& 0x0F#8).setWidth 4 = a.setWidth 4 := by
  bv_decide

/-! ## Fixed-width correctness of `rca`

The statements are literally the `∀ W` specification `rca_eq_add`, specialised at
`W = 4, 8, 16, 32`.  Each proof is the same three-step recipe:

1. `simp only [rca, fullAdder, ...]` unfolds the structural recursion at the
   concrete width (this is where `maxRecDepth` matters at 64 bits);
2. the bridge lemmas put the result in the bit-blasting fragment;
3. `bv_decide` closes the resulting fixed-width circuit equivalence.

No induction, no invariant, and zero unfinished goals. -/

/-- 4-bit ripple-carry sum equals modular bitvector addition. -/
theorem rca_bv_decide_4 (a b : BitVec 4) (cin : Bool) :
    (rca 4 a b cin).1 = a + b + BitVec.ofNat 4 cin.toNat := by
  simp only [rca, fullAdder, lsb_eq_getLsbD, tail_eq_extractLsb', snocLsb_eq_append]
  bv_decide

/-- 8-bit ripple-carry sum equals modular bitvector addition. -/
theorem rca_bv_decide_8 (a b : BitVec 8) (cin : Bool) :
    (rca 8 a b cin).1 = a + b + BitVec.ofNat 8 cin.toNat := by
  simp only [rca, fullAdder, lsb_eq_getLsbD, tail_eq_extractLsb', snocLsb_eq_append]
  bv_decide

/-- 16-bit ripple-carry sum equals modular bitvector addition.

This is the theorem frozen in `research/tasks/bv-decide-bridge/contract.json`. -/
theorem rca_bv_decide_16 (a b : BitVec 16) (cin : Bool) :
    (rca 16 a b cin).1 = a + b + BitVec.ofNat 16 cin.toNat := by
  simp only [rca, fullAdder, lsb_eq_getLsbD, tail_eq_extractLsb', snocLsb_eq_append]
  bv_decide

/-- 32-bit ripple-carry sum equals modular bitvector addition. -/
theorem rca_bv_decide_32 (a b : BitVec 32) (cin : Bool) :
    (rca 32 a b cin).1 = a + b + BitVec.ofNat 32 cin.toNat := by
  simp only [rca, fullAdder, lsb_eq_getLsbD, tail_eq_extractLsb', snocLsb_eq_append]
  bv_decide

/-! ## Fixed-width correctness of `prefixAdder`

`prefixAdder` is structurally different from `rca` (generate/propagate monoid,
bottom-up prefix scan), so these are independent SAT checks.  They also
cross-validate the `∀ W` structural theorem `prefixAdder_eq_rca`. -/

/-- 4-bit parallel-prefix sum equals modular bitvector addition. -/
theorem prefixAdder_bv_decide_4 (a b : BitVec 4) (cin : Bool) :
    (prefixAdder 4 a b cin).1 = a + b + BitVec.ofNat 4 cin.toNat := by
  simp only [prefixAdder, prefixSum, gpOf, prefixOp, gpBit, prefixId,
    lsb_eq_getLsbD, tail_eq_extractLsb', snocLsb_eq_append]
  bv_decide

/-- 8-bit parallel-prefix sum equals modular bitvector addition. -/
theorem prefixAdder_bv_decide_8 (a b : BitVec 8) (cin : Bool) :
    (prefixAdder 8 a b cin).1 = a + b + BitVec.ofNat 8 cin.toNat := by
  simp only [prefixAdder, prefixSum, gpOf, prefixOp, gpBit, prefixId,
    lsb_eq_getLsbD, tail_eq_extractLsb', snocLsb_eq_append]
  bv_decide

/-- 16-bit parallel-prefix sum equals modular bitvector addition. -/
theorem prefixAdder_bv_decide_16 (a b : BitVec 16) (cin : Bool) :
    (prefixAdder 16 a b cin).1 = a + b + BitVec.ofNat 16 cin.toNat := by
  simp only [prefixAdder, prefixSum, gpOf, prefixOp, gpBit, prefixId,
    lsb_eq_getLsbD, tail_eq_extractLsb', snocLsb_eq_append]
  bv_decide

/-- 32-bit parallel-prefix sum equals modular bitvector addition. -/
theorem prefixAdder_bv_decide_32 (a b : BitVec 32) (cin : Bool) :
    (prefixAdder 32 a b cin).1 = a + b + BitVec.ofNat 32 cin.toNat := by
  simp only [prefixAdder, prefixSum, gpOf, prefixOp, gpBit, prefixId,
    lsb_eq_getLsbD, tail_eq_extractLsb', snocLsb_eq_append]
  bv_decide

/-! ## Contrast: the `∀ W` inductive theorems already cover these widths

The following one-line proofs show the conceptual difference.  The inductive
theorems are *width-generic*: one proof, valid for every `W`, with no per-width
SAT run.  The `bv_decide` theorems above are independent fixed-width checks,
useful when a width is imposed by an RTL interface or a test harness.

Keep both: the generic theorem is the specification of record, and the
`bv_decide` lemmas are an adversarial, proof-producing sanity check. -/

/-- The arbitrary-width inductive theorem instantiated at 16 bits. -/
theorem rca_at_16_via_induction (a b : BitVec 16) (cin : Bool) :
    (rca 16 a b cin).1 = a + b + BitVec.ofNat 16 cin.toNat :=
  rca_eq_add 16 a b cin

/-- The arbitrary-width structural equivalence `prefixAdder = rca`, at 16 bits. -/
theorem prefixAdder_eq_rca_at_16_via_induction (a b : BitVec 16) (cin : Bool) :
    prefixAdder 16 a b cin = rca 16 a b cin :=
  prefixAdder_eq_rca 16 a b cin

/-- The arbitrary-width numerical specification of `prefixAdder`, at 16 bits. -/
theorem prefixAdder_at_16_via_induction (a b : BitVec 16) (cin : Bool) :
    (prefixAdder 16 a b cin).1 = a + b + BitVec.ofNat 16 cin.toNat :=
  prefixAdder_eq_add 16 a b cin

end RTLLink.Spec
