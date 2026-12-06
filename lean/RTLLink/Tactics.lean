import Lean

namespace RTLLink.Core

/-- Simp attribute for hardware verification rewrite rules in downstream modules. -/
register_simp_attr hw_simp

@[simp]
theorem bool_toNat_false : Bool.toNat false = 0 := rfl

@[simp]
theorem bool_toNat_true : Bool.toNat true = 1 := rfl

theorem bool_toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

end RTLLink.Core
