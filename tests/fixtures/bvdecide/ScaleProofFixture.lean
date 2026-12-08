/-
  Small, self-contained fixture for issue #63 (Phase C).

  It demonstrates the *strategy*, not a large-block result: control atoms and
  data atoms are separated, each cone is split into two independent copies, and
  each resulting fixed-width obligation is discharged by `bv_decide` (SAT +
  LRAT, kernel-checked).  N=4 / DW=2 keeps the fixture cheap; the real
  N=128 / 1912-cell bench remains opt-in and outside the sign-off gate.

  This file is test data, not an emitter target.  No generated model, example
  RTL, design.toml or audit code depends on it.
-/
import Std.Tactic.BVDecide

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace RTLLink.Spec.Gen.BvDecideScaleFixture

/-- Control cone word (4 request bits). -/
abbrev Req := BitVec 4
/-- Payload word (2 data bits) of one copy. -/
abbrev Data := BitVec 2

/-- Control cone: split the request mask into two disjoint atom groups. -/
def maskLow (req : Req) : BitVec 2 := req.extractLsb 1 0
def maskHigh (req : Req) : BitVec 2 := req.extractLsb 3 2

/-- Data cone: one mux copy, selecting between two payload halves. -/
def copyData (sel : BitVec 1) (x y : Data) : Data :=
  if sel = 0 then x else y

/-- Control cone / copy 0: the low mask is exactly the low bits. -/
theorem bvdecide_mask_next_control_copy0 (req : Req) :
    (0x0#2 ++ maskLow req) &&& 0xF#4 = (req &&& 0x3#4) := by
  simp [maskLow]
  bv_decide

/-- Control cone / copy 1: the high mask is exactly the high bits. -/
theorem bvdecide_mask_next_control_copy1 (req : Req) :
    (maskHigh req ++ 0x0#2) &&& 0xF#4 = (req &&& 0xC#4) := by
  simp [maskHigh]
  bv_decide

/-- Data cone / copy 0: masking after the mux equals muxing after masking. -/
theorem bvdecide_data_o_data_copy0 (sel : BitVec 1) (x y : Data) :
    copyData sel x y &&& 0x3#2 = copyData sel (x &&& 0x3#2) (y &&& 0x3#2) := by
  simp [copyData]
  bv_decide

/-- Data cone / copy 1: the mux is idempotent on one payload copy. -/
theorem bvdecide_data_o_data_copy1 (sel : BitVec 1) (x y : Data) :
    copyData sel (copyData sel x y) y = copyData sel x y := by
  simp [copyData]
  bv_decide

#print axioms bvdecide_mask_next_control_copy0
#print axioms bvdecide_mask_next_control_copy1
#print axioms bvdecide_data_o_data_copy0
#print axioms bvdecide_data_o_data_copy1

end RTLLink.Spec.Gen.BvDecideScaleFixture
