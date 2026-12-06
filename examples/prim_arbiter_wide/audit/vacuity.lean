import RTLLink.Spec.PrimArbiterPpcLarge

/-!
# Vacuity witnesses for `model-reduce-bench` (issue #52)

Five concrete, non-trivial instantiations of the two pinned larger images.
Every fact below is decided on a *concrete* state/input, never `rfl`; the
theorems are also instantiated at those states.

The EDP=1 witness uses the netlist-correct value: the pinned #50 shim declares
`data_i` as one `[DW-1:0]` word, so `data_i[idx]` is a single bit zero-extended
into `data_o`.  With `data[0] = 0x0f` (LSB 1) and `data[1] = 0xf0` (LSB 0),
`idx = 0` and `data_o = 0x01`, not `0x0f`.  This is the documented STUCK
finding for the Stage-1/2 full-word datapath law; no theorem was weakened
silently.

1. EDP=1 data mux: mask=0000, req=0011, ready=true -> idx=0, data_o=0x01.
2. EDP=1 backpressure: mask=0000, req=0011, ready=false -> mask'=1111
   (inclusive prefix OR) and idx=0 is preserved on the next cycle.
3. N=8 mask: mask=00000000, req=10000000, ready=true -> mask'=00000000
   (top-closed; the wrap mutant would produce 00000001).
4. N=8 idx/gnt: mask=00000000, req=00000011 -> gnt=bit0, idx=0.
5. Non-top-closed masks (0001 at N=4, 00000001 at N=8) show the invariant is
   not the whole state space.
-/

set_option autoImplicit false

namespace ModelReduceBenchAudit

open RTLLink.Spec
open RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8
open RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0

local notation "gStep4" => RTLLink.Spec.PrimArbiterPpcLargeLink.gStep4
local notation "gOut4" => RTLLink.Spec.PrimArbiterPpcLargeLink.gOut4
local notation "gStep8" => RTLLink.Spec.PrimArbiterPpcLargeLink.gStep8
local notation "gOut8" => RTLLink.Spec.PrimArbiterPpcLargeLink.gOut8

def s4 : RTLLink.Spec.PrimArbiterPpcLargeLink.GState4 := { mask := 0 }
def s8 : RTLLink.Spec.PrimArbiterPpcLargeLink.GState8 := { mask := 0 }

def data4 : Fin 4 → BitVec 8 := fun i =>
  if i = 0 then 0x0f else if i = 1 then 0xf0 else 0

-- (1) EDP=1 data mux.
example : (gOut4 s4 0b0011 data4 true).idx = 0 := by decide
example : (gOut4 s4 0b0011 data4 true).data = 0x01 := by decide
example : (gOut4 s4 0b0011 data4 true).data =
    data4 ⟨(gOut4 s4 0b0011 data4 true).idx.toNat, by omega⟩ &&& 1 :=
  primArbiterPpcData_eq s4 0b0011 data4 (by decide)

-- (2) EDP=1 backpressure: the inclusive prefix OR of 0011 is 1111.
example : (gStep4 s4 true 0b0011 false).mask = 0b1111 := by decide
example : (gOut4 (gStep4 s4 true 0b0011 false) 0b0011 data4 false).idx =
    (gOut4 s4 0b0011 data4 false).idx :=
  primArbiterPpcBackpressureLockEdp1 s4 0b0011 data4 (by decide) (by decide)

-- (3) N=8 mask: a top request appends a zero, staying top-closed.
example : (gStep8 s8 true 0b10000000 true).mask = 0 := by decide
example : maskTopInv8 (gStep8 s8 true 0b10000000 true).mask :=
  primArbiterPpcN8MaskTopStep s8 0b10000000 true (by decide)

-- (4) N=8 idx/gnt agreement.
example : (gOut8 s8 0b00000011 true).gnt = 0b00000001 := by decide
example : (gOut8 s8 0b00000011 true).idx = 0 := by decide
example : (gOut8 s8 0b00000011 true).gnt =
    (1 : BitVec 8) <<< (gOut8 s8 0b00000011 true).idx.toNat :=
  primArbiterPpcN8IdxGntAgree s8 0b00000011 (by decide)

-- (5) The invariant is not the whole state space.
example : ¬ maskTopInv4 (0b0001 : BitVec 4) := by decide
example : ¬ maskTopInv8 (0b00000001 : BitVec 8) := by decide

end ModelReduceBenchAudit
