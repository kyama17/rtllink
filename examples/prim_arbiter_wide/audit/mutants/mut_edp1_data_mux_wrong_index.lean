import RTLLink.Spec.PrimArbiterPpcLarge

/-!
# Implementer mutant `mut_edp1_data_mux_wrong_index` -- MUST FAIL

At N=4 / EnDataPort=1 / DW=8 the EDP=1 datapath selects `data_i[idx]`.
The mutant selects the *next* lane, `(idx + 1) % 4`, of the shim word.

Refuting state: `mask=0000`, `req=0011`, `ready=true`, `data[0]` LSB 1 and
all other lane LSBs 0.  The correct `idx=0` gives `data_o=0x01`; the mutant
gives `data_o=0x00`.  `primArbiterPpcData_eq` (and the concrete `decide`
below) reject it.  The failure must be a counterexample, not a syntax error.
-/

set_option autoImplicit false

namespace ModelReduceBenchMutData

open RTLLink.Spec
open RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8

local notation "gOut4" => RTLLink.Spec.PrimArbiterPpcLargeLink.gOut4

def badOut (s : GState) (req : BitVec 4) (data : Fin 4 → BitVec 8) (ready : Bool) : PpcOut :=
  { gnt := if ready then winner s req else 0
    idx := index s req
    valid := req != 0
    data := if req = 0 then 0 else
      data ⟨((index s req).toNat + 1) % 4, Nat.mod_lt _ (by decide : 0 < 4)⟩ &&& 1 }

def s : GState := { mask := 0 }
def d : Fin 4 → BitVec 8 := fun i => if i = 0 then 0x01 else 0

example : (gOut4 s 0b0011 d true).data = 0x01 := by decide
example : (badOut s 0b0011 d true).data = 0 := by decide

/-- Frozen EDP=1 law at the mutant: FALSE, so `decide` fails. -/
theorem mut_edp1_data_mux_wrong_index :
    (badOut s 0b0011 d true).data = 0x01 := by
  decide

end ModelReduceBenchMutData
