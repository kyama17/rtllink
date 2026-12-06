namespace RTLLink.Arithmetic

/-- 1-bit half adder returning `(sum, carry)`. -/
def halfAdder (a b : Bool) : Bool × Bool :=
  (xor a b, a && b)

/-- 1-bit full adder returning `(sum, cout)`. -/
def fullAdder (a b cin : Bool) : Bool × Bool :=
  (xor (xor a b) cin, (a && b) || (cin && xor a b))

/-- 1-bit full adder constructed structurally from two half adders. -/
def fullAdderFromHA (a b cin : Bool) : Bool × Bool :=
  let (s1, c1) := halfAdder a b
  let (sum, c2) := halfAdder s1 cin
  (sum, c1 || c2)

theorem halfAdder_spec (a b : Bool) :
    (halfAdder a b).1.toNat + 2 * (halfAdder a b).2.toNat = a.toNat + b.toNat := by
  cases a <;> cases b <;> decide

theorem fullAdder_spec (a b cin : Bool) :
    (fullAdder a b cin).1.toNat + 2 * (fullAdder a b cin).2.toNat =
      a.toNat + b.toNat + cin.toNat := by
  cases a <;> cases b <;> cases cin <;> decide

theorem fullAdder_eq_fromHA (a b cin : Bool) :
    fullAdder a b cin = fullAdderFromHA a b cin := by
  cases a <;> cases b <;> cases cin <;> decide

theorem fullAdder_comm (a b cin : Bool) :
    fullAdder a b cin = fullAdder b a cin := by
  cases a <;> cases b <;> cases cin <;> decide

end RTLLink.Arithmetic
