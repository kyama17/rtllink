import Std

/-!
  issue #145: FULL 21-bit kernel equivalence proof for the two emitted
  `prim_fifo_sync` images (unmodified RTL; image B = 53-cell slang 0.48,
  image A = 47-cell slang 0.71 + rename).  The two generated generic models
  are inlined below byte-for-byte (only their top-level `import Std` is
  hoisted).  They are emitted by `cli/rtllink/emit_generic.py` in the
  BVDecide-native pure BitVec AST format (no `ofBoolListLE`, no toNat/toInt
  comparisons, no Bool-to-Prop `if`).

  The proof quantifies over ALL 21 state bits (2x8-bit storage, 2-bit wptr,
  2-bit rptr, 1-bit under_rst) and ALL inputs (including wdata_i, clock/reset
  and handshake bits).  No control-fixed case split is used.

  The only image-specific rewrite is the pair of kernel-checked lemmas
  `b_ge_cell` / `b_lt_cell`: the 53-cell slang netlist retains two redundant
  comparison cells (`$ge`/`$lt`) whose value is provably constant, while the
  47-cell image already folded them away.  After rewriting those two cells,
  both native models simplify identically and `simp` closes every goal by
  equality.  No `bv_decide`, `native_decide`, `sorry`, `decide` on the model
  state or hand-written axiom is used (the helper lemmas are `decide` only on
  a 1-bit extracted value).  `#print axioms` is recorded below.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace RTLLink.Spec.Gen.PrimFifoSync

/-- Netlist-derived state: one `BitVec` per register. -/
structure GState where
  r__driver_gen_normal_fifo_storage_0 : BitVec 8
  r__driver_gen_normal_fifo_storage_1 : BitVec 8
  r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q : BitVec 2
  r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q : BitVec 2
  r_gen_normal_fifo_under_rst : BitVec 1
  deriving DecidableEq, Repr

/-- Primary inputs plus abstract blackbox outputs (clock excluded). -/
structure Input where
  clk_i : BitVec 1
  clr_i : BitVec 1
  rready_i : BitVec 1
  rst_ni : BitVec 1
  wdata_i : BitVec 8
  wvalid_i : BitVec 1
  deriving DecidableEq, Repr

/-- Primary outputs of the module. -/
structure Output where
  depth_o : BitVec 2
  err_o : BitVec 1
  full_o : BitVec 1
  rdata_o : BitVec 8
  rvalid_o : BitVec 1
  wready_o : BitVec 1
  deriving DecidableEq, Repr

def step (s : GState) (i : Input) : GState :=
  let w_auto_opt_expr_cc_716_replace_const_cells_163 : BitVec 1 := (~~~((((BitVec.extractLsb' 1 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))
  let w_auto_builder_cc_330_Biop_31 : BitVec 1 := ((bif (((((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == (((((w_auto_opt_expr_cc_716_replace_const_cells_163) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))) then 1#1 else 0#1))
  let w_auto_builder_cc_359_Unop_11 : BitVec 1 := (~~~((((w_auto_builder_cc_330_Biop_31)))))
  let w_auto_builder_cc_359_Unop_13 : BitVec 1 := (~~~((((s.r_gen_normal_fifo_under_rst)))))
  let w_auto_builder_cc_330_Biop_15 : BitVec 1 := ((((((w_auto_builder_cc_359_Unop_11)))) &&& ((((w_auto_builder_cc_359_Unop_13))))))
  let w_auto_builder_cc_330_Biop_83 : BitVec 1 := ((((((i.wvalid_i)))) &&& ((((w_auto_builder_cc_330_Biop_15))))))
  let w_auto_builder_cc_50_Ge_100 : BitVec 1 := ((bif (BitVec.sle (((((0#1))).signExtend 2)) (((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))))) then 1#1 else 0#1))
  let w_auto_builder_cc_56_Lt_102 : BitVec 1 := ((bif (BitVec.slt ((((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))).signExtend 3)) ((((2#3))))) then 1#1 else 0#1))
  let w_auto_builder_cc_88_LogicAnd_104 : BitVec 1 := ((bif (((((w_auto_builder_cc_50_Ge_100))) != 0#1) && ((((w_auto_builder_cc_56_Lt_102))) != 0#1)) then 1#1 else 0#1))
  let w_auto_builder_cc_112_Mux_106 : BitVec 8 := (bif ((((w_auto_builder_cc_88_LogicAnd_104))) == 1#1) then (((255#8))) else (((0#8))))
  let w_auto_builder_cc_38_Demux_110 : BitVec 16 := (bif ((((BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == (1#1)) then (((((w_auto_builder_cc_112_Mux_106))) ++ (0#8))) else (bif ((((BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == (0#1)) then (((0#8) ++ (((w_auto_builder_cc_112_Mux_106))))) else (0#16)))
  let w_auto_builder_cc_128_Bwmux_112 : BitVec 16 := (((((((s.r__driver_gen_normal_fifo_storage_1) ++ (s.r__driver_gen_normal_fifo_storage_0))))) &&& (~~~((((w_auto_builder_cc_38_Demux_110)))))) ||| ((((((i.wdata_i) ++ (i.wdata_i))))) &&& ((((w_auto_builder_cc_38_Demux_110))))))
  let w_procmux_121 : BitVec 16 := (bif ((((w_auto_builder_cc_330_Biop_83))) == 1#1) then (((w_auto_builder_cc_128_Bwmux_112))) else ((((s.r__driver_gen_normal_fifo_storage_1) ++ (s.r__driver_gen_normal_fifo_storage_0)))))
  let w_auto_builder_cc_330_Biop_33 : BitVec 1 := ((bif (((((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == ((((s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))) then 1#1 else 0#1))
  let w_auto_builder_cc_359_Unop_115 : BitVec 1 := (~~~((((w_auto_builder_cc_330_Biop_33)))))
  let w_auto_builder_cc_330_Biop_85 : BitVec 1 := ((((((w_auto_builder_cc_359_Unop_115)))) &&& ((((i.rready_i))))))
  let w_auto_builder_cc_359_Unop_87 : BitVec 1 := (~~~((((s.r_gen_normal_fifo_under_rst)))))
  let w_auto_builder_cc_330_Biop_89 : BitVec 1 := ((((((w_auto_builder_cc_330_Biop_85)))) &&& ((((w_auto_builder_cc_359_Unop_87))))))
  let w_auto_builder_cc_330_Biop_23 : BitVec 1 := ((((((w_auto_builder_cc_330_Biop_89)))) &&& ((((BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))))))
  let w_auto_builder_cc_330_Biop_78 : BitVec 2 := ((((((s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))) + ((((1#2))))))
  let w_procmux_123 : BitVec 2 := (bif ((((w_auto_builder_cc_330_Biop_89))) == 1#1) then (((w_auto_builder_cc_330_Biop_78))) else (((s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))
  let w_procmux_126 : BitVec 2 := (bif ((((w_auto_builder_cc_330_Biop_23))) == 1#1) then (((0#2))) else (((w_procmux_123))))
  let w_procmux_129 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_procmux_126))))
  let w_auto_builder_cc_359_Unop_27 : BitVec 1 := (~~~((((BitVec.extractLsb' 1 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))
  let w_procmux_133 : BitVec 2 := (bif ((((w_auto_builder_cc_330_Biop_23))) == 1#1) then ((((w_auto_builder_cc_359_Unop_27) ++ (0#1)))) else (((w_procmux_129))))
  let w_procmux_136 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_procmux_133))))
  let w_procmux_140 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_procmux_136))))
  let w_auto_builder_cc_330_Biop_19 : BitVec 1 := ((((((w_auto_builder_cc_330_Biop_83)))) &&& ((((BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))))))
  let w_auto_builder_cc_330_Biop_62 : BitVec 2 := ((((((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) + ((((1#2))))))
  let w_procmux_142 : BitVec 2 := (bif ((((w_auto_builder_cc_330_Biop_83))) == 1#1) then (((w_auto_builder_cc_330_Biop_62))) else (((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))
  let w_procmux_145 : BitVec 2 := (bif ((((w_auto_builder_cc_330_Biop_19))) == 1#1) then (((0#2))) else (((w_procmux_142))))
  let w_procmux_148 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_procmux_145))))
  let w_auto_builder_cc_359_Unop_25 : BitVec 1 := (~~~((((BitVec.extractLsb' 1 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))))
  let w_procmux_152 : BitVec 2 := (bif ((((w_auto_builder_cc_330_Biop_19))) == 1#1) then ((((w_auto_builder_cc_359_Unop_25) ++ (0#1)))) else (((w_procmux_148))))
  let w_procmux_155 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_procmux_152))))
  let w_procmux_159 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_procmux_155))))
  let w_auto_builder_cc_359_Unop_8 : BitVec 1 := (~~~((((s.r_gen_normal_fifo_under_rst)))))
  let w_procmux_161 : BitVec 1 := (bif ((((s.r_gen_normal_fifo_under_rst))) == 1#1) then (((w_auto_builder_cc_359_Unop_8))) else (((s.r_gen_normal_fifo_under_rst))))
  {
    r__driver_gen_normal_fifo_storage_0 := (((BitVec.extractLsb' 0 8 (w_procmux_121))))
    r__driver_gen_normal_fifo_storage_1 := (((BitVec.extractLsb' 8 8 (w_procmux_121))))
    r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := (bif (!(((i.rst_ni) == 1#1))) then ((0#2)) else (((w_procmux_140))))
    r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := (bif (!(((i.rst_ni) == 1#1))) then ((0#2)) else (((w_procmux_159))))
    r_gen_normal_fifo_under_rst := (bif (!(((i.rst_ni) == 1#1))) then ((1#1)) else (((w_procmux_161))))
  }

def out (s : GState) (i : Input) : Output :=
  let w_auto_opt_expr_cc_716_replace_const_cells_163 : BitVec 1 := (~~~((((BitVec.extractLsb' 1 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))
  let w_auto_builder_cc_330_Biop_31 : BitVec 1 := ((bif (((((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == (((((w_auto_opt_expr_cc_716_replace_const_cells_163) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))) then 1#1 else 0#1))
  let w_auto_builder_cc_359_Unop_11 : BitVec 1 := (~~~((((w_auto_builder_cc_330_Biop_31)))))
  let w_auto_builder_cc_359_Unop_13 : BitVec 1 := (~~~((((s.r_gen_normal_fifo_under_rst)))))
  let w_auto_builder_cc_330_Biop_15 : BitVec 1 := ((((((w_auto_builder_cc_359_Unop_11)))) &&& ((((w_auto_builder_cc_359_Unop_13))))))
  let w_auto_builder_cc_330_Biop_33 : BitVec 1 := ((bif (((((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == ((((s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))) then 1#1 else 0#1))
  let w_auto_builder_cc_359_Unop_115 : BitVec 1 := (~~~((((w_auto_builder_cc_330_Biop_33)))))
  let w_auto_builder_cc_330_Biop_44 : BitVec 1 := ((bif (((((BitVec.extractLsb' 1 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))) == ((((BitVec.extractLsb' 1 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))))) then 1#1 else 0#1))
  let w_auto_builder_cc_330_Biop_37 : BitVec 2 := ((((((2#2)))) - (((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))))
  let w_auto_builder_cc_330_Biop_39 : BitVec 2 := ((((((w_auto_builder_cc_330_Biop_37)))) + (((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))))))
  let w_auto_builder_cc_330_Biop_41 : BitVec 2 := (((((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))))) - (((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))))
  let w_auto_slang_frontend_cc_2012_operator___36 : BitVec 2 := (bif ((((w_auto_builder_cc_330_Biop_44))) == 1#1) then (((w_auto_builder_cc_330_Biop_41))) else (((w_auto_builder_cc_330_Biop_39))))
  let w_auto_slang_frontend_cc_2012_operator___35 : BitVec 2 := (bif ((((w_auto_builder_cc_330_Biop_31))) == 1#1) then (((2#2))) else (((w_auto_slang_frontend_cc_2012_operator___36))))
  let w_auto_builder_cc_56_Lt_91 : BitVec 1 := ((bif (BitVec.slt ((((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))).signExtend 3)) ((((2#3))))) then 1#1 else 0#1))
  let w_auto_builder_cc_195_Bmux_93 : BitVec 8 := (bif ((((BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))) == (1#1)) then (BitVec.extractLsb' 8 8 ((((s.r__driver_gen_normal_fifo_storage_1) ++ (s.r__driver_gen_normal_fifo_storage_0))))) else (bif ((((BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))) == (0#1)) then (BitVec.extractLsb' 0 8 ((((s.r__driver_gen_normal_fifo_storage_1) ++ (s.r__driver_gen_normal_fifo_storage_0))))) else (0#8)))
  let w_auto_builder_cc_112_Mux_95 : BitVec 8 := (bif ((((w_auto_builder_cc_56_Lt_91))) == 1#1) then (((w_auto_builder_cc_195_Bmux_93))) else (((0#8))))
  let w_auto_slang_frontend_cc_2012_operator___117 : BitVec 8 := (bif ((((w_auto_builder_cc_330_Biop_33))) == 1#1) then (((0#8))) else (((w_auto_builder_cc_112_Mux_95))))
  {
    depth_o := ((w_auto_slang_frontend_cc_2012_operator___35))
    err_o := ((0#1))
    full_o := ((w_auto_builder_cc_330_Biop_31))
    rdata_o := ((w_auto_slang_frontend_cc_2012_operator___117))
    rvalid_o := ((w_auto_builder_cc_359_Unop_115))
    wready_o := ((w_auto_builder_cc_330_Biop_15))
  }

def init : GState :=
  {
    r__driver_gen_normal_fifo_storage_0 := (0#8)
    r__driver_gen_normal_fifo_storage_1 := (0#8)
    r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := (0#2)
    r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := (0#2)
    r_gen_normal_fifo_under_rst := (0#1)
  }

/-- Flattened state/output values for the independent crosscheck. -/
def probe (s : GState) (i : Input) : List Nat :=
  let s' := step s i
  let o := out s i
  [s'.r__driver_gen_normal_fifo_storage_0.toNat, s'.r__driver_gen_normal_fifo_storage_1.toNat, s'.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.toNat, s'.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.toNat, s'.r_gen_normal_fifo_under_rst.toNat, o.depth_o.toNat, o.err_o.toNat, o.full_o.toNat, o.rdata_o.toNat, o.rvalid_o.toNat, o.wready_o.toNat]

def probeInit (i : Input) : List Nat := probe init i

end RTLLink.Spec.Gen.PrimFifoSync
namespace RTLLink.Spec.Gen.PrimFifoSyncIndep

/-- Netlist-derived state: one `BitVec` per register. -/
structure GState where
  r__driver_gen_normal_fifo_storage_0 : BitVec 8
  r__driver_gen_normal_fifo_storage_1 : BitVec 8
  r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q : BitVec 2
  r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q : BitVec 2
  r_gen_normal_fifo_under_rst : BitVec 1
  deriving DecidableEq, Repr

/-- Primary inputs plus abstract blackbox outputs (clock excluded). -/
structure Input where
  clk_i : BitVec 1
  clr_i : BitVec 1
  rready_i : BitVec 1
  rst_ni : BitVec 1
  wdata_i : BitVec 8
  wvalid_i : BitVec 1
  deriving DecidableEq, Repr

/-- Primary outputs of the module. -/
structure Output where
  depth_o : BitVec 2
  err_o : BitVec 1
  full_o : BitVec 1
  rdata_o : BitVec 8
  rvalid_o : BitVec 1
  wready_o : BitVec 1
  deriving DecidableEq, Repr

def step (s : GState) (i : Input) : GState :=
  let w_auto_opt_expr_cc_728_replace_const_cells_43 : BitVec 1 := (~~~((((BitVec.extractLsb' 1 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))
  let w_n_24 : BitVec 1 := ((bif (((((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == (((((w_auto_opt_expr_cc_728_replace_const_cells_43) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))) then 1#1 else 0#1))
  let w_n_5 : BitVec 1 := (~~~((((w_n_24)))))
  let w_n_6 : BitVec 1 := (~~~((((s.r_gen_normal_fifo_under_rst)))))
  let w_n_7 : BitVec 1 := ((((((w_n_5)))) &&& ((((w_n_6))))))
  let w_n_61 : BitVec 1 := ((((((i.wvalid_i)))) &&& ((((w_n_7))))))
  let w_n_70 : BitVec 16 := (bif ((((BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == (1#1)) then (((((255#8))) ++ (0#8))) else (bif ((((BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == (0#1)) then (((0#8) ++ (((255#8))))) else (0#16)))
  let w_n_71 : BitVec 16 := (((((((s.r__driver_gen_normal_fifo_storage_1) ++ (s.r__driver_gen_normal_fifo_storage_0))))) &&& (~~~((((w_n_70)))))) ||| ((((((i.wdata_i) ++ (i.wdata_i))))) &&& ((((w_n_70))))))
  let w_procmux_1 : BitVec 16 := (bif ((((w_n_61))) == 1#1) then (((w_n_71))) else ((((s.r__driver_gen_normal_fifo_storage_1) ++ (s.r__driver_gen_normal_fifo_storage_0)))))
  let w_n_26 : BitVec 1 := ((bif (((((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == ((((s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))) then 1#1 else 0#1))
  let w_n_75 : BitVec 1 := (~~~((((w_n_26)))))
  let w_n_63 : BitVec 1 := ((((((w_n_75)))) &&& ((((i.rready_i))))))
  let w_n_64 : BitVec 1 := (~~~((((s.r_gen_normal_fifo_under_rst)))))
  let w_n_65 : BitVec 1 := ((((((w_n_63)))) &&& ((((w_n_64))))))
  let w_n_17 : BitVec 1 := ((((((w_n_65)))) &&& ((((BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))))))
  let w_n_45 : BitVec 2 := ((((((s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))) + ((((1#2))))))
  let w_procmux_3 : BitVec 2 := (bif ((((w_n_65))) == 1#1) then (((w_n_45))) else (((s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))
  let w_procmux_6 : BitVec 2 := (bif ((((w_n_17))) == 1#1) then (((0#2))) else (((w_procmux_3))))
  let w_procmux_9 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_procmux_6))))
  let w_n_21 : BitVec 1 := (~~~((((BitVec.extractLsb' 1 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))
  let w_procmux_13 : BitVec 2 := (bif ((((w_n_17))) == 1#1) then ((((w_n_21) ++ (0#1)))) else (((w_procmux_9))))
  let w_procmux_16 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_procmux_13))))
  let w_procmux_20 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_procmux_16))))
  let w_n_14 : BitVec 1 := ((((((w_n_61)))) &&& ((((BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))))))
  let w_n_38 : BitVec 2 := ((((((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) + ((((1#2))))))
  let w_procmux_22 : BitVec 2 := (bif ((((w_n_61))) == 1#1) then (((w_n_38))) else (((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))
  let w_procmux_25 : BitVec 2 := (bif ((((w_n_14))) == 1#1) then (((0#2))) else (((w_procmux_22))))
  let w_procmux_28 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_procmux_25))))
  let w_n_19 : BitVec 1 := (~~~((((BitVec.extractLsb' 1 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))))
  let w_procmux_32 : BitVec 2 := (bif ((((w_n_14))) == 1#1) then ((((w_n_19) ++ (0#1)))) else (((w_procmux_28))))
  let w_procmux_35 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_procmux_32))))
  let w_procmux_39 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_procmux_35))))
  let w_n_3 : BitVec 1 := (~~~((((s.r_gen_normal_fifo_under_rst)))))
  let w_procmux_41 : BitVec 1 := (bif ((((s.r_gen_normal_fifo_under_rst))) == 1#1) then (((w_n_3))) else (((s.r_gen_normal_fifo_under_rst))))
  {
    r__driver_gen_normal_fifo_storage_0 := (((BitVec.extractLsb' 0 8 (w_procmux_1))))
    r__driver_gen_normal_fifo_storage_1 := (((BitVec.extractLsb' 8 8 (w_procmux_1))))
    r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := (bif (!(((i.rst_ni) == 1#1))) then ((0#2)) else (((w_procmux_20))))
    r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := (bif (!(((i.rst_ni) == 1#1))) then ((0#2)) else (((w_procmux_39))))
    r_gen_normal_fifo_under_rst := (bif (!(((i.rst_ni) == 1#1))) then ((1#1)) else (((w_procmux_41))))
  }

def out (s : GState) (i : Input) : Output :=
  let w_auto_opt_expr_cc_728_replace_const_cells_43 : BitVec 1 := (~~~((((BitVec.extractLsb' 1 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))
  let w_n_24 : BitVec 1 := ((bif (((((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == (((((w_auto_opt_expr_cc_728_replace_const_cells_43) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))) then 1#1 else 0#1))
  let w_n_5 : BitVec 1 := (~~~((((w_n_24)))))
  let w_n_6 : BitVec 1 := (~~~((((s.r_gen_normal_fifo_under_rst)))))
  let w_n_7 : BitVec 1 := ((((((w_n_5)))) &&& ((((w_n_6))))))
  let w_n_26 : BitVec 1 := ((bif (((((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == ((((s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))) then 1#1 else 0#1))
  let w_n_75 : BitVec 1 := (~~~((((w_n_26)))))
  let w_n_28 : BitVec 1 := ((bif (((((BitVec.extractLsb' 1 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))) == ((((BitVec.extractLsb' 1 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))))) then 1#1 else 0#1))
  let w_n_30 : BitVec 2 := ((((((2#2)))) - (((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))))
  let w_n_31 : BitVec 2 := ((((((w_n_30)))) + (((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))))))
  let w_n_29 : BitVec 2 := (((((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))))) - (((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))))
  let w_n_32 : BitVec 2 := (bif ((((w_n_28))) == 1#1) then (((w_n_29))) else (((w_n_31))))
  let w_n_33 : BitVec 2 := (bif ((((w_n_24))) == 1#1) then (((2#2))) else (((w_n_32))))
  let w_n_67 : BitVec 8 := (bif ((((BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))) == (1#1)) then (BitVec.extractLsb' 8 8 ((((s.r__driver_gen_normal_fifo_storage_1) ++ (s.r__driver_gen_normal_fifo_storage_0))))) else (bif ((((BitVec.extractLsb' 0 1 (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))) == (0#1)) then (BitVec.extractLsb' 0 8 ((((s.r__driver_gen_normal_fifo_storage_1) ++ (s.r__driver_gen_normal_fifo_storage_0))))) else (0#8)))
  let w_n_77 : BitVec 8 := (bif ((((w_n_26))) == 1#1) then (((0#8))) else (((w_n_67))))
  {
    depth_o := ((w_n_33))
    err_o := ((0#1))
    full_o := ((w_n_24))
    rdata_o := ((w_n_77))
    rvalid_o := ((w_n_75))
    wready_o := ((w_n_7))
  }

def init : GState :=
  {
    r__driver_gen_normal_fifo_storage_0 := (0#8)
    r__driver_gen_normal_fifo_storage_1 := (0#8)
    r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := (0#2)
    r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := (0#2)
    r_gen_normal_fifo_under_rst := (0#1)
  }

/-- Flattened state/output values for the independent crosscheck. -/
def probe (s : GState) (i : Input) : List Nat :=
  let s' := step s i
  let o := out s i
  [s'.r__driver_gen_normal_fifo_storage_0.toNat, s'.r__driver_gen_normal_fifo_storage_1.toNat, s'.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.toNat, s'.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.toNat, s'.r_gen_normal_fifo_under_rst.toNat, o.depth_o.toNat, o.err_o.toNat, o.full_o.toNat, o.rdata_o.toNat, o.rvalid_o.toNat, o.wready_o.toNat]

def probeInit (i : Input) : List Nat := probe init i

end RTLLink.Spec.Gen.PrimFifoSyncIndep

namespace RTLLink.Spec.Gen.PrimFifoSyncEquiv

abbrev ASt := RTLLink.Spec.Gen.PrimFifoSyncIndep.GState
abbrev BSt := RTLLink.Spec.Gen.PrimFifoSync.GState
abbrev AIn := RTLLink.Spec.Gen.PrimFifoSyncIndep.Input
abbrev BIn := RTLLink.Spec.Gen.PrimFifoSync.Input
abbrev AOut := RTLLink.Spec.Gen.PrimFifoSyncIndep.Output
abbrev BOut := RTLLink.Spec.Gen.PrimFifoSync.Output

def toB (s : ASt) : BSt :=
  { r__driver_gen_normal_fifo_storage_0 := s.r__driver_gen_normal_fifo_storage_0
    r__driver_gen_normal_fifo_storage_1 := s.r__driver_gen_normal_fifo_storage_1
    r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q
    r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q
    r_gen_normal_fifo_under_rst := s.r_gen_normal_fifo_under_rst }

def toIn (i : AIn) : BIn :=
  { clk_i := i.clk_i, clr_i := i.clr_i, rready_i := i.rready_i,
    rst_ni := i.rst_ni, wdata_i := i.wdata_i, wvalid_i := i.wvalid_i }

def same (a : ASt) (b : BSt) : Prop :=
  a.r__driver_gen_normal_fifo_storage_0 = b.r__driver_gen_normal_fifo_storage_0 ∧
  a.r__driver_gen_normal_fifo_storage_1 = b.r__driver_gen_normal_fifo_storage_1 ∧
  a.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = b.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q ∧
  a.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = b.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q ∧
  a.r_gen_normal_fifo_under_rst = b.r_gen_normal_fifo_under_rst

def sameOut (a : AOut) (b : BOut) : Prop :=
  a.depth_o = b.depth_o ∧ a.err_o = b.err_o ∧ a.full_o = b.full_o ∧
  a.rdata_o = b.rdata_o ∧ a.rvalid_o = b.rvalid_o ∧ a.wready_o = b.wready_o

theorem bit1_eq_zero_or_one_2 (w : BitVec 2) :
    BitVec.extractLsb' 0 1 w = 0#1 ∨ BitVec.extractLsb' 0 1 w = 1#1 := by
  have hlt := BitVec.isLt (BitVec.extractLsb' 0 1 w)
  have hval : (BitVec.extractLsb' 0 1 w).toNat = 0 ∨
      (BitVec.extractLsb' 0 1 w).toNat = 1 := by
    simp at hlt
    omega
  cases hval with
  | inl h => left; apply BitVec.eq_of_toNat_eq; simpa using h
  | inr h => right; apply BitVec.eq_of_toNat_eq; simpa using h

theorem b_ge (w : BitVec 2) :
    BitVec.sle (BitVec.signExtend 2 (0#1))
      ((0#1) ++ BitVec.extractLsb' 0 1 w) = true := by
  rcases bit1_eq_zero_or_one_2 w with h | h <;> rw [h] <;> decide

theorem b_lt (w : BitVec 2) :
    BitVec.slt (BitVec.signExtend 3 ((0#1) ++ BitVec.extractLsb' 0 1 w))
      (2#3) = true := by
  rcases bit1_eq_zero_or_one_2 w with h | h <;> rw [h] <;> decide

theorem b_ge_cell (w : BitVec 2) :
    (bif (BitVec.sle (BitVec.signExtend 2 (0#1))
      ((0#1) ++ BitVec.extractLsb' 0 1 w)) then (1#1 : BitVec 1) else 0#1) = 1#1 := by
  rw [b_ge]
  decide

theorem b_lt_cell (w : BitVec 2) :
    (bif (BitVec.slt (BitVec.signExtend 3 ((0#1) ++ BitVec.extractLsb' 0 1 w))
      (2#3)) then (1#1 : BitVec 1) else 0#1) = 1#1 := by
  rw [b_lt]
  decide

/-- init: both images reset every register to zero. -/
theorem primfifo_init_eq : same RTLLink.Spec.Gen.PrimFifoSyncIndep.init
                                 RTLLink.Spec.Gen.PrimFifoSync.init := by
  simp [same, RTLLink.Spec.Gen.PrimFifoSyncIndep.init,
        RTLLink.Spec.Gen.PrimFifoSync.init]

/-- step: full one-step equivalence over all 21 state bits and all inputs. -/
theorem primfifo_step_eq (s : ASt) (i : AIn) :
    same (RTLLink.Spec.Gen.PrimFifoSyncIndep.step s i)
         (RTLLink.Spec.Gen.PrimFifoSync.step (toB s) (toIn i)) := by
  cases s
  cases i
  simp only [same, toB, toIn,
        RTLLink.Spec.Gen.PrimFifoSyncIndep.step,
        RTLLink.Spec.Gen.PrimFifoSync.step,
        b_ge_cell, b_lt_cell]
  simp

/-- out: all six primary outputs agree for every state and input. -/
theorem primfifo_out_eq (s : ASt) (i : AIn) :
    sameOut (RTLLink.Spec.Gen.PrimFifoSyncIndep.out s i)
            (RTLLink.Spec.Gen.PrimFifoSync.out (toB s) (toIn i)) := by
  cases s
  cases i
  simp only [sameOut, toB,
        RTLLink.Spec.Gen.PrimFifoSyncIndep.out,
        RTLLink.Spec.Gen.PrimFifoSync.out,
        b_lt_cell]
  simp

#print axioms primfifo_init_eq
#print axioms primfifo_step_eq
#print axioms primfifo_out_eq

end RTLLink.Spec.Gen.PrimFifoSyncEquiv
