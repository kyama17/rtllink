import Std

/-!
  issue #156 Task 4: kernel equivalence proof for the two emitted
  `prim_arbiter_wide` generic models (OpenTitan prim_arbiter_ppc,
  N=4, EnDataPort=1, DW=8).

  Image B (module `prim_arbiter_wide_slang`) is the 23-cell byte-unmodified
  OpenTitan RTL image from Yosys 0.48+80 + slang.so; image A (module
  `prim_arbiter_wide_indep`) is the same RTL from Yosys 0.71+164 + slang.so
  with `rename prim_arbiter_ppc prim_arbiter_wide_indep` and `setundef -zero`.
  The two generated generic models are inlined below byte-for-byte (minus
  their top-level `import Std`, which this file provides once).

  The proof quantifies over ALL state bits (the single 4-bit mask register)
  and ALL inputs (including data_i[31:0], req_i, rst_ni, ready_i, req_chk_i
  and clk_i).  No control-fixed case split is used.  No bv_decide,
  native_decide, sorry or hand-written axiom is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace RTLLink.Spec.Gen.PrimArbiterWideSlang

/-- Netlist-derived state: one `BitVec` per register. -/
structure GState where
  r_gen_normal_case_mask : BitVec 4
  deriving DecidableEq, Repr

/-- Primary inputs plus abstract blackbox outputs (clock excluded). -/
structure Input where
  clk_i : BitVec 1
  data_i : BitVec 32
  ready_i : BitVec 1
  req_chk_i : BitVec 1
  req_i : BitVec 4
  rst_ni : BitVec 1
  deriving DecidableEq, Repr

/-- Primary outputs of the module. -/
structure Output where
  data_o : BitVec 8
  gnt_o : BitVec 4
  idx_o : BitVec 2
  valid_o : BitVec 1
  deriving DecidableEq, Repr

def step (s : GState) (i : Input) : GState :=
  let w_auto_builder_cc_359_Unop_46 : BitVec 1 := ((bif ((((i.req_i))) != 0#4) then 1#1 else 0#1))
  let w_auto_builder_cc_330_Biop_53 : BitVec 1 := ((bif (((((w_auto_builder_cc_359_Unop_46))) != 0#1) && ((((i.ready_i))) != 0#1)) then 1#1 else 0#1))
  let w_auto_builder_cc_359_Unop_57 : BitVec 1 := ((bif (!((((i.ready_i))) != 0#1)) then 1#1 else 0#1))
  let w_auto_builder_cc_330_Biop_59 : BitVec 1 := ((bif (((((w_auto_builder_cc_359_Unop_46))) != 0#1) && ((((w_auto_builder_cc_359_Unop_57))) != 0#1)) then 1#1 else 0#1))
  let w_auto_builder_cc_330_Biop_1 : BitVec 4 := ((((((s.r_gen_normal_case_mask)))) &&& ((((i.req_i))))))
  let w_auto_builder_cc_359_Unop_5 : BitVec 1 := ((bif ((((w_auto_builder_cc_330_Biop_1))) != 0#4) then 1#1 else 0#1))
  let w_auto_slang_frontend_cc_2012_operator___3 : BitVec 4 := (bif ((((w_auto_builder_cc_359_Unop_5))) == 1#1) then (((w_auto_builder_cc_330_Biop_1))) else (((i.req_i))))
  let w_auto_builder_cc_330_Biop_13 : BitVec 1 := ((((((BitVec.extractLsb' 0 1 (w_auto_slang_frontend_cc_2012_operator___3))))) ||| ((((BitVec.extractLsb' 1 1 (w_auto_slang_frontend_cc_2012_operator___3)))))))
  let w_auto_builder_cc_330_Biop_16 : BitVec 1 := ((((((w_auto_builder_cc_330_Biop_13)))) ||| ((((BitVec.extractLsb' 2 1 (w_auto_slang_frontend_cc_2012_operator___3)))))))
  let w_auto_builder_cc_330_Biop_19 : BitVec 1 := ((((((w_auto_builder_cc_330_Biop_16)))) ||| ((((BitVec.extractLsb' 3 1 (w_auto_slang_frontend_cc_2012_operator___3)))))))
  let w_procmux_84 : BitVec 4 := (bif ((((w_auto_builder_cc_330_Biop_59))) == 1#1) then ((((((w_auto_builder_cc_330_Biop_19) ++ (w_auto_builder_cc_330_Biop_16)) ++ (w_auto_builder_cc_330_Biop_13)) ++ (BitVec.extractLsb' 0 1 (w_auto_slang_frontend_cc_2012_operator___3))))) else (((s.r_gen_normal_case_mask))))
  let w_procmux_87 : BitVec 4 := (bif ((((w_auto_builder_cc_330_Biop_53))) == 1#1) then (((0#4))) else (((w_procmux_84))))
  let w_procmux_91 : BitVec 4 := (bif ((((w_auto_builder_cc_330_Biop_53))) == 1#1) then ((((((w_auto_builder_cc_330_Biop_16) ++ (w_auto_builder_cc_330_Biop_13)) ++ (BitVec.extractLsb' 0 1 (w_auto_slang_frontend_cc_2012_operator___3))) ++ (0#1)))) else (((w_procmux_87))))
  {
    r_gen_normal_case_mask := (bif (!(((i.rst_ni) == 1#1))) then ((0#4)) else (((w_procmux_91))))
  }

def out (s : GState) (i : Input) : Output :=
  let w_auto_builder_cc_359_Unop_46 : BitVec 1 := ((bif ((((i.req_i))) != 0#4) then 1#1 else 0#1))
  let w_auto_builder_cc_330_Biop_1 : BitVec 4 := ((((((s.r_gen_normal_case_mask)))) &&& ((((i.req_i))))))
  let w_auto_builder_cc_359_Unop_5 : BitVec 1 := ((bif ((((w_auto_builder_cc_330_Biop_1))) != 0#4) then 1#1 else 0#1))
  let w_auto_slang_frontend_cc_2012_operator___3 : BitVec 4 := (bif ((((w_auto_builder_cc_359_Unop_5))) == 1#1) then (((w_auto_builder_cc_330_Biop_1))) else (((i.req_i))))
  let w_auto_builder_cc_330_Biop_13 : BitVec 1 := ((((((BitVec.extractLsb' 0 1 (w_auto_slang_frontend_cc_2012_operator___3))))) ||| ((((BitVec.extractLsb' 1 1 (w_auto_slang_frontend_cc_2012_operator___3)))))))
  let w_auto_builder_cc_330_Biop_16 : BitVec 1 := ((((((w_auto_builder_cc_330_Biop_13)))) ||| ((((BitVec.extractLsb' 2 1 (w_auto_slang_frontend_cc_2012_operator___3)))))))
  let w_auto_builder_cc_330_Biop_19 : BitVec 1 := ((((((w_auto_builder_cc_330_Biop_16)))) ||| ((((BitVec.extractLsb' 3 1 (w_auto_slang_frontend_cc_2012_operator___3)))))))
  let w_auto_builder_cc_330_Biop_21 : BitVec 4 := (((((((((w_auto_builder_cc_330_Biop_19) ++ (w_auto_builder_cc_330_Biop_16)) ++ (w_auto_builder_cc_330_Biop_13)) ++ (BitVec.extractLsb' 0 1 (w_auto_slang_frontend_cc_2012_operator___3)))))) ^^^ (((((((w_auto_builder_cc_330_Biop_16) ++ (w_auto_builder_cc_330_Biop_13)) ++ (BitVec.extractLsb' 0 1 (w_auto_slang_frontend_cc_2012_operator___3))) ++ (0#1)))))))
  let w_procmux_118 : BitVec 8 := (bif ((((BitVec.extractLsb' 0 1 (w_auto_builder_cc_330_Biop_21)))) == 1#1) then (((BitVec.extractLsb' 24 8 (i.data_i)))) else (((0#8))))
  let w_procmux_115 : BitVec 8 := (bif ((((BitVec.extractLsb' 1 1 (w_auto_builder_cc_330_Biop_21)))) == 1#1) then (((BitVec.extractLsb' 16 8 (i.data_i)))) else (((w_procmux_118))))
  let w_procmux_111 : BitVec 8 := (bif ((((BitVec.extractLsb' 2 1 (w_auto_builder_cc_330_Biop_21)))) == 1#1) then (((BitVec.extractLsb' 8 8 (i.data_i)))) else (((w_procmux_115))))
  let w_procmux_106 : BitVec 8 := (bif ((((BitVec.extractLsb' 3 1 (w_auto_builder_cc_330_Biop_21)))) == 1#1) then (((BitVec.extractLsb' 0 8 (i.data_i)))) else (((w_procmux_111))))
  let w_auto_slang_frontend_cc_2012_operator___42 : BitVec 4 := (bif ((((i.ready_i))) == 1#1) then (((w_auto_builder_cc_330_Biop_21))) else (((0#4))))
  let w_procmux_102 : BitVec 2 := (bif ((((BitVec.extractLsb' 1 1 (w_auto_builder_cc_330_Biop_21)))) == 1#1) then (((1#2))) else (((0#2))))
  let w_procmux_98 : BitVec 2 := (bif ((((BitVec.extractLsb' 2 1 (w_auto_builder_cc_330_Biop_21)))) == 1#1) then (((2#2))) else (((w_procmux_102))))
  let w_procmux_93 : BitVec 2 := (bif ((((BitVec.extractLsb' 3 1 (w_auto_builder_cc_330_Biop_21)))) == 1#1) then (((3#2))) else (((w_procmux_98))))
  {
    data_o := ((w_procmux_106))
    gnt_o := ((w_auto_slang_frontend_cc_2012_operator___42))
    idx_o := ((w_procmux_93))
    valid_o := ((w_auto_builder_cc_359_Unop_46))
  }

def init : GState :=
  {
    r_gen_normal_case_mask := (0#4)
  }

/-- Flattened state/output values for the independent crosscheck. -/
def probe (s : GState) (i : Input) : List Nat :=
  let s' := step s i
  let o := out s i
  [s'.r_gen_normal_case_mask.toNat, o.data_o.toNat, o.gnt_o.toNat, o.idx_o.toNat, o.valid_o.toNat]

def probeInit (i : Input) : List Nat := probe init i

end RTLLink.Spec.Gen.PrimArbiterWideSlang

namespace RTLLink.Spec.Gen.PrimArbiterWideIndep

/-- Netlist-derived state: one `BitVec` per register. -/
structure GState where
  r_gen_normal_case_mask : BitVec 4
  deriving DecidableEq, Repr

/-- Primary inputs plus abstract blackbox outputs (clock excluded). -/
structure Input where
  clk_i : BitVec 1
  data_i : BitVec 32
  ready_i : BitVec 1
  req_chk_i : BitVec 1
  req_i : BitVec 4
  rst_ni : BitVec 1
  deriving DecidableEq, Repr

/-- Primary outputs of the module. -/
structure Output where
  data_o : BitVec 8
  gnt_o : BitVec 4
  idx_o : BitVec 2
  valid_o : BitVec 1
  deriving DecidableEq, Repr

def step (s : GState) (i : Input) : GState :=
  let w_n_25 : BitVec 1 := ((bif ((((i.req_i))) != 0#4) then 1#1 else 0#1))
  let w_n_31 : BitVec 1 := ((bif (((((w_n_25))) != 0#1) && ((((i.ready_i))) != 0#1)) then 1#1 else 0#1))
  let w_n_32 : BitVec 1 := ((bif (!((((i.ready_i))) != 0#1)) then 1#1 else 0#1))
  let w_n_33 : BitVec 1 := ((bif (((((w_n_25))) != 0#1) && ((((w_n_32))) != 0#1)) then 1#1 else 0#1))
  let w_n_1 : BitVec 4 := ((((((s.r_gen_normal_case_mask)))) &&& ((((i.req_i))))))
  let w_n_3 : BitVec 1 := ((bif ((((w_n_1))) != 0#4) then 1#1 else 0#1))
  let w_n_4 : BitVec 4 := (bif ((((w_n_3))) == 1#1) then (((w_n_1))) else (((i.req_i))))
  let w_n_7 : BitVec 1 := ((((((BitVec.extractLsb' 0 1 (w_n_4))))) ||| ((((BitVec.extractLsb' 1 1 (w_n_4)))))))
  let w_n_8 : BitVec 1 := ((((((w_n_7)))) ||| ((((BitVec.extractLsb' 2 1 (w_n_4)))))))
  let w_n_9 : BitVec 1 := ((((((w_n_8)))) ||| ((((BitVec.extractLsb' 3 1 (w_n_4)))))))
  let w_procmux_1 : BitVec 4 := (bif ((((w_n_33))) == 1#1) then ((((((w_n_9) ++ (w_n_8)) ++ (w_n_7)) ++ (BitVec.extractLsb' 0 1 (w_n_4))))) else (((s.r_gen_normal_case_mask))))
  let w_procmux_4 : BitVec 4 := (bif ((((w_n_31))) == 1#1) then (((0#4))) else (((w_procmux_1))))
  let w_procmux_8 : BitVec 4 := (bif ((((w_n_31))) == 1#1) then ((((((w_n_8) ++ (w_n_7)) ++ (BitVec.extractLsb' 0 1 (w_n_4))) ++ (0#1)))) else (((w_procmux_4))))
  {
    r_gen_normal_case_mask := (bif (!(((i.rst_ni) == 1#1))) then ((0#4)) else (((w_procmux_8))))
  }

def out (s : GState) (i : Input) : Output :=
  let w_n_25 : BitVec 1 := ((bif ((((i.req_i))) != 0#4) then 1#1 else 0#1))
  let w_n_1 : BitVec 4 := ((((((s.r_gen_normal_case_mask)))) &&& ((((i.req_i))))))
  let w_n_3 : BitVec 1 := ((bif ((((w_n_1))) != 0#4) then 1#1 else 0#1))
  let w_n_4 : BitVec 4 := (bif ((((w_n_3))) == 1#1) then (((w_n_1))) else (((i.req_i))))
  let w_n_7 : BitVec 1 := ((((((BitVec.extractLsb' 0 1 (w_n_4))))) ||| ((((BitVec.extractLsb' 1 1 (w_n_4)))))))
  let w_n_8 : BitVec 1 := ((((((w_n_7)))) ||| ((((BitVec.extractLsb' 2 1 (w_n_4)))))))
  let w_n_9 : BitVec 1 := ((((((w_n_8)))) ||| ((((BitVec.extractLsb' 3 1 (w_n_4)))))))
  let w_n_11 : BitVec 4 := (((((((((w_n_9) ++ (w_n_8)) ++ (w_n_7)) ++ (BitVec.extractLsb' 0 1 (w_n_4)))))) ^^^ (((((((w_n_8) ++ (w_n_7)) ++ (BitVec.extractLsb' 0 1 (w_n_4))) ++ (0#1)))))))
  let w_procmux_27 : BitVec 8 := (bif ((((BitVec.extractLsb' 0 1 (w_n_11)))) == 1#1) then (((BitVec.extractLsb' 24 8 (i.data_i)))) else (((0#8))))
  let w_procmux_25 : BitVec 8 := (bif ((((BitVec.extractLsb' 1 1 (w_n_11)))) == 1#1) then (((BitVec.extractLsb' 16 8 (i.data_i)))) else (((w_procmux_27))))
  let w_procmux_22 : BitVec 8 := (bif ((((BitVec.extractLsb' 2 1 (w_n_11)))) == 1#1) then (((BitVec.extractLsb' 8 8 (i.data_i)))) else (((w_procmux_25))))
  let w_procmux_19 : BitVec 8 := (bif ((((BitVec.extractLsb' 3 1 (w_n_11)))) == 1#1) then (((BitVec.extractLsb' 0 8 (i.data_i)))) else (((w_procmux_22))))
  let w_n_23 : BitVec 4 := (bif ((((i.ready_i))) == 1#1) then (((w_n_11))) else (((0#4))))
  let w_procmux_16 : BitVec 1 := (bif ((((BitVec.extractLsb' 1 1 (w_n_11)))) == 1#1) then (((1#1))) else (((0#1))))
  let w_procmux_14 : BitVec 2 := (bif ((((BitVec.extractLsb' 2 1 (w_n_11)))) == 1#1) then (((2#2))) else ((((0#1) ++ (w_procmux_16)))))
  let w_procmux_11 : BitVec 2 := (bif ((((BitVec.extractLsb' 3 1 (w_n_11)))) == 1#1) then (((3#2))) else (((w_procmux_14))))
  {
    data_o := ((w_procmux_19))
    gnt_o := ((w_n_23))
    idx_o := ((w_procmux_11))
    valid_o := ((w_n_25))
  }

def init : GState :=
  {
    r_gen_normal_case_mask := (0#4)
  }

/-- Flattened state/output values for the independent crosscheck. -/
def probe (s : GState) (i : Input) : List Nat :=
  let s' := step s i
  let o := out s i
  [s'.r_gen_normal_case_mask.toNat, o.data_o.toNat, o.gnt_o.toNat, o.idx_o.toNat, o.valid_o.toNat]

def probeInit (i : Input) : List Nat := probe init i

end RTLLink.Spec.Gen.PrimArbiterWideIndep

namespace RTLLink.Spec.Gen.PrimArbiterWideEquiv

abbrev ASt := RTLLink.Spec.Gen.PrimArbiterWideIndep.GState
abbrev BSt := RTLLink.Spec.Gen.PrimArbiterWideSlang.GState
abbrev AIn := RTLLink.Spec.Gen.PrimArbiterWideIndep.Input
abbrev BIn := RTLLink.Spec.Gen.PrimArbiterWideSlang.Input
abbrev AOut := RTLLink.Spec.Gen.PrimArbiterWideIndep.Output
abbrev BOut := RTLLink.Spec.Gen.PrimArbiterWideSlang.Output

def toB (s : ASt) : BSt :=
  { r_gen_normal_case_mask := s.r_gen_normal_case_mask }

def toIn (i : AIn) : BIn :=
  { clk_i := i.clk_i, data_i := i.data_i, ready_i := i.ready_i,
    req_chk_i := i.req_chk_i, req_i := i.req_i, rst_ni := i.rst_ni }

def same (a : ASt) (b : BSt) : Prop :=
  a.r_gen_normal_case_mask = b.r_gen_normal_case_mask

def sameOut (a : AOut) (b : BOut) : Prop :=
  a.data_o = b.data_o ∧ a.gnt_o = b.gnt_o ∧ a.idx_o = b.idx_o ∧
  a.valid_o = b.valid_o

theorem pad_cond_bit1 (p : Prop) [Decidable p] :
    (0#1 ++ (if p then (1#1 : BitVec 1) else 0#1)) =
      (if p then (1#2 : BitVec 2) else 0#2) := by
  by_cases h : p <;> simp [h]

/-- init: both images reset the mask register to zero. -/
theorem primarbiterwide_init_eq :
    same RTLLink.Spec.Gen.PrimArbiterWideIndep.init
         RTLLink.Spec.Gen.PrimArbiterWideSlang.init := by
  simp [same, RTLLink.Spec.Gen.PrimArbiterWideIndep.init,
        RTLLink.Spec.Gen.PrimArbiterWideSlang.init]

/-- step: full one-step equivalence over all state bits (4-bit mask) and all
    inputs (including the 32-bit data_i bus and req_chk_i). -/
theorem primarbiterwide_step_eq (s : ASt) (i : AIn) :
    same (RTLLink.Spec.Gen.PrimArbiterWideIndep.step s i)
         (RTLLink.Spec.Gen.PrimArbiterWideSlang.step (toB s) (toIn i)) := by
  cases s
  cases i
  simp [same, toB, toIn, RTLLink.Spec.Gen.PrimArbiterWideIndep.step,
        RTLLink.Spec.Gen.PrimArbiterWideSlang.step]

/-- out: all four primary outputs agree for every state and input. -/
theorem primarbiterwide_out_eq (s : ASt) (i : AIn) :
    sameOut (RTLLink.Spec.Gen.PrimArbiterWideIndep.out s i)
            (RTLLink.Spec.Gen.PrimArbiterWideSlang.out (toB s) (toIn i)) := by
  cases s
  cases i
  simp [sameOut, toB, toIn, RTLLink.Spec.Gen.PrimArbiterWideIndep.out,
        RTLLink.Spec.Gen.PrimArbiterWideSlang.out, pad_cond_bit1]

#print axioms primarbiterwide_init_eq
#print axioms primarbiterwide_step_eq
#print axioms primarbiterwide_out_eq

end RTLLink.Spec.Gen.PrimArbiterWideEquiv
