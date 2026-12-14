import Std
import Std.Tactic.BVDecide
/-!
  issue #141: FULL kernel equivalence evidence for prim_fifo_sync two images.

  The two emitted generic models are inlined below byte-for-byte (only their
  top-level `import Std` is hoisted).  Three forall-state theorems are proved
  by kernel-checked `simp` + `bv_decide` over the 21-bit state (2x8-bit storage,
  2-bit wptr, 2-bit rptr, 1-bit under_rst).  No case split is used.

  The only non-reflexive rewriting is a small set of kernel-checked lemmas
  that lower the emitter's Nat/Int comparisons into the reifiable BitVec
  fragment: concat_eq_append', cleanBV / ofBoolListLE_eq_cleanBV, toNat_beq,
  toInt_lt_toInt_eq_slt and toInt_ge_toInt_eq_sle (the last two restate
  BitVec.slt_iff_toInt_lt / sle_iff_toInt_le), plus two always-true control
  lemmas for the slang image's small `$ge` / `$lt` cells.

  No native_decide, no sorry, no hand-written axiom.  See independent.json.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

theorem concat_eq_append' {n : Nat} (v : BitVec n) (b : Bool) :
    v.concat b = v ++ (if b then 1#1 else 0#1) := by
  cases b <;> rfl

def cleanBV : (bs : List Bool) → BitVec bs.length
  | [] => 0#0
  | b :: bs => cleanBV bs ++ (if b then 1#1 else 0#1)

theorem ofBoolListLE_eq_cleanBV (bs : List Bool) :
    BitVec.ofBoolListLE bs = cleanBV bs := by
  induction bs with
  | nil => simp [BitVec.ofBoolListLE, cleanBV]
  | cons b bs ih => simp [BitVec.ofBoolListLE, cleanBV, ih, concat_eq_append']

@[simp] theorem toNat_beq {w : Nat} (a b : BitVec w) :
    (a.toNat == b.toNat) = (a == b) := by
  by_cases h : a = b
  · subst b; simp
  · have hn : a.toNat ≠ b.toNat := fun hn => h (BitVec.eq_of_toNat_eq hn)
    rw [beq_false_of_ne hn, beq_false_of_ne h]
-- BitVec.toNat_inj is deliberately NOT a simp lemma here: it would turn a
-- reifiable BitVec equality `a == b` into a Nat equality whose right side then
-- expands into <<< / ||| / ~~~ (unreifiable by BVDecide).

@[simp] theorem toInt_lt_toInt_eq_slt {w : Nat} (a b : BitVec w) :
    (decide (a.toInt < b.toInt)) = a.slt b := by
  cases hs : a.slt b
  · have hnot : ¬ a.toInt < b.toInt := by
      intro hlt
      have ht : a.slt b = true := (BitVec.slt_iff_toInt_lt).2 hlt
      simp [hs] at ht
    simp [hnot, hs]
  · have hlt : a.toInt < b.toInt := (BitVec.slt_iff_toInt_lt).1 hs
    simp [hlt, hs]

@[simp] theorem toInt_ge_toInt_eq_sle {w : Nat} (a b : BitVec w) :
    (decide (a.toInt >= b.toInt)) = b.sle a := by
  cases hs : b.sle a
  · have hnot : ¬ b.toInt ≤ a.toInt := by
      intro hle
      have ht : b.sle a = true := (BitVec.sle_iff_toInt_le).2 hle
      simp [hs] at ht
    simp [show ¬ (a.toInt >= b.toInt) from hnot, hs]
  · have hle : b.toInt ≤ a.toInt := (BitVec.sle_iff_toInt_le).1 hs
    simp [show a.toInt >= b.toInt from hle, hs]

-- The `$ge`/`$lt` control cells are zero-extended 1-bit quantities, so their
-- signed value is their unsigned value (0 or 1).  These kernel-checked
-- rewrites also catch the forms BVDecide's own normalizer produces.
@[simp] theorem decide_zeroExt_toInt_nonneg (b : BitVec 1) :
    decide (0 ≤ (0#1 ++ b).toInt) = true := by
  rw [BitVec.toInt_append]
  simp

@[simp] theorem decide_zeroExt_toInt_lt_two (b : BitVec 1) :
    decide ((0#2 ++ b).toInt < 2) = true := by
  rw [BitVec.toInt_append]
  simp
  omega
attribute [bv_normalize] decide_zeroExt_toInt_nonneg
attribute [bv_normalize] decide_zeroExt_toInt_lt_two

/-- General width-2/3 forms, tagged so BVDecide's own preprocessing rewrites
    them even when it reconstructs the comparisons during reification. -/
@[simp, bv_normalize] theorem decide_zero_le_toInt_w2 (a : BitVec 2) :
    decide (0 ≤ a.toInt) = (0#2).sle a := by
  cases hs : (0#2).sle a
  · have hnot : ¬ (0 : Int) ≤ a.toInt := by
      intro hle
      have ht : (0#2).sle a = true :=
        (BitVec.sle_iff_toInt_le).2 (by simpa using hle)
      simp [hs] at ht
    simp [hnot, hs]
  · have hle : (0 : Int) ≤ a.toInt := by
      have := (BitVec.sle_iff_toInt_le).1 hs
      simpa using this
    simp [hle, hs]

@[simp, bv_normalize] theorem decide_toInt_lt_two_w3 (a : BitVec 3) :
    decide (a.toInt < 2) = a.slt 2#3 := by
  cases hs : a.slt 2#3
  · have hnot : ¬ a.toInt < (2 : Int) := by
      intro hlt
      have ht : a.slt 2#3 = true :=
        (BitVec.slt_iff_toInt_lt).2 (by simpa using hlt)
      simp [hs] at ht
    simp [hnot, hs]
  · have hlt : a.toInt < (2 : Int) := by
      have := (BitVec.slt_iff_toInt_lt).1 hs
      simpa using this
    simp [hlt, hs]

/-- The slang image's `$ge` cell (2-bit zero-extended wptr[0] >= 0) is true for
    every value of wptr[0].  Rewriting this emitted form *before* the general
    ofBoolListLE lowering keeps the Int comparison out of the SAT goal. -/
theorem slang_ge_100 (b : Bool) :
    BitVec.ofBoolListLE [((BitVec.ofBoolListLE [b, false]).toInt) >=
                          ((BitVec.ofBoolListLE [false, false]).toInt)] =
      BitVec.ofBoolListLE [true] := by
  simp [toInt_ge_toInt_eq_sle, BitVec.sle]
  cases b <;> rfl

/-- The slang image's `$lt` cell (zero-extended wptr[0] < 2) is true for every
    value of wptr[0]. -/
theorem slang_lt_102 (b : Bool) :
    BitVec.ofBoolListLE [((BitVec.ofBoolListLE [b, false, false]).toInt) <
                          ((BitVec.ofBoolListLE [false, true, false]).toInt)] =
      BitVec.ofBoolListLE [true] := by
  simp [toInt_lt_toInt_eq_slt, BitVec.slt]
  cases b <;> rfl

-- Generated by cli/rtllink/emit_generic.py; DO NOT EDIT.
-- DO NOT EDIT: re-run the emitter instead.
--
-- image: prim_fifo_sync_slang_unmodified.json
-- image sha256: 3329472a20db4574a1b48e34fe8484b8b73d9ad4aab973fb97f09936a7ec9cea
-- module: prim_fifo_sync
-- cells: 53 ($add 3, $aldff 3, $and 6, $bmux 1, $bwmux 1, $demux 1, $dff 2, $eq 3, $ge 1, $logic_and 1, $lt 2, $mux 19, $not 8, $sub 2)
-- accepted cells: $add $adff $adffe $aldff $and $bmux $bwmux $demux $dff $dffe $eq $ge $gt $le $logic_and $logic_not $logic_or $lt $mul $mux $nand $ne $neg $nor $not $or $pmux $reduce_and $reduce_bool $reduce_or $reduce_xnor $reduce_xor $sdff $sdffe $shift $shiftx $shl $shr $sshl $sshr $sub $uge $ugt $ule $ult $xnor $xor
-- scope: one clock, two-valued nets, no X/Z, no delays, no hierarchy.
-- blackbox cells are abstract inputs; no combinational law is claimed.
-- src (module): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:14.8
-- src (cell $driver$gen_normal_fifo.storage[0]): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:189.5
-- src (cell $driver$gen_normal_fifo.storage[1]): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:189.5
-- src (cell $driver$gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:130.5
-- src (cell $driver$gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:118.5
-- src (cell $driver$gen_normal_fifo.under_rst): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:149.5
-- src (cell $procmux$121): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:191.9-191.39|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:190.7-192.10
-- src (cell $procmux$123): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:138.9-138.75|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:137.16-139.10
-- src (cell $procmux$126): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:136.9-136.46|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:135.16-139.10
-- src (cell $procmux$129): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:134.9-134.45|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:133.16-139.10
-- src (cell $procmux$133): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:136.9-136.46|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:135.16-139.10
-- src (cell $procmux$136): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:134.9-134.45|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:133.16-139.10
-- src (cell $procmux$140): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:134.9-134.45|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:133.16-139.10
-- src (cell $procmux$142): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:126.9-126.75|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:125.16-127.10
-- src (cell $procmux$145): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:124.9-124.46|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:123.16-127.10
-- src (cell $procmux$148): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:122.9-122.45|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:121.16-127.10
-- src (cell $procmux$152): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:124.9-124.46|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:123.16-127.10
-- src (cell $procmux$155): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:122.9-122.45|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:121.16-127.10
-- src (cell $procmux$159): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:122.9-122.45|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:121.16-127.10
-- src (cell $procmux$161): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:153.9-153.33|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:152.16-154.10
-- src (net $auto$slang_frontend.cc:675:finish$\gen_normal_fifo.storage$114): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:190.7-192.10
-- src (net $auto$slang_frontend.cc:675:finish$\gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q$80): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:137.16-139.10
-- src (net $auto$slang_frontend.cc:675:finish$\gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q$81): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:135.16-139.10
-- src (net $auto$slang_frontend.cc:675:finish$\gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q$82): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:133.16-139.10
-- src (net $auto$slang_frontend.cc:675:finish$\gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q$64): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:125.16-127.10
-- src (net $auto$slang_frontend.cc:675:finish$\gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q$65): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:123.16-127.10
-- src (net $auto$slang_frontend.cc:675:finish$\gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q$66): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:121.16-127.10
-- src (net $auto$slang_frontend.cc:675:finish$\gen_normal_fifo.under_rst$10): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:152.16-154.10
-- src (net clk_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:24.27
-- src (net clr_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:27.27
-- src (net depth_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:38.27
-- src (net err_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:39.27
-- src (net full_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:37.27
-- src (net gen_normal_fifo.empty): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:157.11
-- src (net gen_normal_fifo.fifo_empty): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:145.54
-- src (net gen_normal_fifo.fifo_incr_rptr): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:145.38
-- src (net gen_normal_fifo.fifo_incr_wptr): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:145.22
-- src (net gen_normal_fifo.fifo_rptr): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:144.33
-- src (net gen_normal_fifo.fifo_wptr): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:144.22
-- src (net gen_normal_fifo.rdata_int): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:194.23
-- src (net gen_normal_fifo.storage): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:184.34
-- src (net gen_normal_fifo.storage_rdata): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:185.23
-- src (net gen_normal_fifo.u_fifo_cnt.clk_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:21.9
-- src (net gen_normal_fifo.u_fifo_cnt.clr_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:23.9
-- src (net gen_normal_fifo.u_fifo_cnt.depth_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:33.29
-- src (net gen_normal_fifo.u_fifo_cnt.empty_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:30.16
-- src (net gen_normal_fifo.u_fifo_cnt.err_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:34.16
-- src (net gen_normal_fifo.u_fifo_cnt.full_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:29.16
-- src (net gen_normal_fifo.u_fifo_cnt.incr_rptr_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:25.9
-- src (net gen_normal_fifo.u_fifo_cnt.incr_wptr_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:24.9
-- src (net gen_normal_fifo.u_fifo_cnt.rptr_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:28.27
-- src (net gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:40.24
-- src (net gen_normal_fifo.u_fifo_cnt.rptr_wrap_msb): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:47.24
-- src (net gen_normal_fifo.u_fifo_cnt.rptr_wrap_set): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:52.24
-- src (net gen_normal_fifo.u_fifo_cnt.rptr_wrap_set_cnt): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:40.41
-- src (net gen_normal_fifo.u_fifo_cnt.rst_ni): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:22.9
-- src (net gen_normal_fifo.u_fifo_cnt.wptr_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:27.27
-- src (net gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:39.24
-- src (net gen_normal_fifo.u_fifo_cnt.wptr_wrap_msb): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:47.9
-- src (net gen_normal_fifo.u_fifo_cnt.wptr_wrap_set): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:52.9
-- src (net gen_normal_fifo.u_fifo_cnt.wptr_wrap_set_cnt): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:39.41
-- src (net gen_normal_fifo.under_rst): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:148.11
-- src (net rdata_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:35.27
-- src (net rready_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:34.27
-- src (net rst_ni): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:25.27
-- src (net rvalid_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:33.27
-- src (net wdata_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:31.27
-- src (net wready_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:30.27
-- src (net wvalid_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:29.27
-- no bv_decide, no native_decide, no custom axiom.


set_option autoImplicit false
set_option linter.unusedVariables false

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
  let w_auto_opt_expr_cc_716_replace_const_cells_163 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 1)]
  let w_auto_builder_cc_330_Biop_31 : BitVec 1 := BitVec.ofBoolListLE [(((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q).toNat) == ((BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0, (w_auto_opt_expr_cc_716_replace_const_cells_163).getLsbD 0]).toNat))]
  let w_auto_builder_cc_359_Unop_11 : BitVec 1 := BitVec.ofBoolListLE [(!(w_auto_builder_cc_330_Biop_31).getLsbD 0)]
  let w_auto_builder_cc_359_Unop_13 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_under_rst.getLsbD 0)]
  let w_auto_builder_cc_330_Biop_15 : BitVec 1 := BitVec.ofBoolListLE [((w_auto_builder_cc_359_Unop_11).getLsbD 0 && (w_auto_builder_cc_359_Unop_13).getLsbD 0)]
  let w_auto_builder_cc_330_Biop_83 : BitVec 1 := BitVec.ofBoolListLE [(i.wvalid_i.getLsbD 0 && (w_auto_builder_cc_330_Biop_15).getLsbD 0)]
  let w_auto_builder_cc_50_Ge_100 : BitVec 1 := BitVec.ofBoolListLE [(((BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0, false]).toInt) >= ((BitVec.ofBoolListLE [false, false]).toInt))]
  let w_auto_builder_cc_56_Lt_102 : BitVec 1 := BitVec.ofBoolListLE [(((BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0, false, false]).toInt) < ((BitVec.ofBoolListLE [false, true, false]).toInt))]
  let w_auto_builder_cc_88_LogicAnd_104 : BitVec 1 := BitVec.ofBoolListLE [((w_auto_builder_cc_50_Ge_100).getLsbD 0 && (w_auto_builder_cc_56_Lt_102).getLsbD 0)]
  let w_auto_builder_cc_112_Mux_106 : BitVec 8 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_88_LogicAnd_104).getLsbD 0 then true else false), (if (w_auto_builder_cc_88_LogicAnd_104).getLsbD 0 then true else false), (if (w_auto_builder_cc_88_LogicAnd_104).getLsbD 0 then true else false), (if (w_auto_builder_cc_88_LogicAnd_104).getLsbD 0 then true else false), (if (w_auto_builder_cc_88_LogicAnd_104).getLsbD 0 then true else false), (if (w_auto_builder_cc_88_LogicAnd_104).getLsbD 0 then true else false), (if (w_auto_builder_cc_88_LogicAnd_104).getLsbD 0 then true else false), (if (w_auto_builder_cc_88_LogicAnd_104).getLsbD 0 then true else false)]
  let w_auto_builder_cc_38_Demux_110 : BitVec 16 := BitVec.ofBoolListLE [(if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then (w_auto_builder_cc_112_Mux_106).getLsbD 0 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then (w_auto_builder_cc_112_Mux_106).getLsbD 1 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then (w_auto_builder_cc_112_Mux_106).getLsbD 2 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then (w_auto_builder_cc_112_Mux_106).getLsbD 3 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then (w_auto_builder_cc_112_Mux_106).getLsbD 4 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then (w_auto_builder_cc_112_Mux_106).getLsbD 5 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then (w_auto_builder_cc_112_Mux_106).getLsbD 6 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then (w_auto_builder_cc_112_Mux_106).getLsbD 7 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then (w_auto_builder_cc_112_Mux_106).getLsbD 0 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then (w_auto_builder_cc_112_Mux_106).getLsbD 1 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then (w_auto_builder_cc_112_Mux_106).getLsbD 2 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then (w_auto_builder_cc_112_Mux_106).getLsbD 3 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then (w_auto_builder_cc_112_Mux_106).getLsbD 4 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then (w_auto_builder_cc_112_Mux_106).getLsbD 5 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then (w_auto_builder_cc_112_Mux_106).getLsbD 6 else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then (w_auto_builder_cc_112_Mux_106).getLsbD 7 else false)]
  let w_auto_builder_cc_128_Bwmux_112 : BitVec 16 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_38_Demux_110).getLsbD 0 then i.wdata_i.getLsbD 0 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 0), (if (w_auto_builder_cc_38_Demux_110).getLsbD 1 then i.wdata_i.getLsbD 1 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 1), (if (w_auto_builder_cc_38_Demux_110).getLsbD 2 then i.wdata_i.getLsbD 2 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 2), (if (w_auto_builder_cc_38_Demux_110).getLsbD 3 then i.wdata_i.getLsbD 3 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 3), (if (w_auto_builder_cc_38_Demux_110).getLsbD 4 then i.wdata_i.getLsbD 4 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 4), (if (w_auto_builder_cc_38_Demux_110).getLsbD 5 then i.wdata_i.getLsbD 5 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 5), (if (w_auto_builder_cc_38_Demux_110).getLsbD 6 then i.wdata_i.getLsbD 6 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 6), (if (w_auto_builder_cc_38_Demux_110).getLsbD 7 then i.wdata_i.getLsbD 7 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 7), (if (w_auto_builder_cc_38_Demux_110).getLsbD 8 then i.wdata_i.getLsbD 0 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 0), (if (w_auto_builder_cc_38_Demux_110).getLsbD 9 then i.wdata_i.getLsbD 1 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 1), (if (w_auto_builder_cc_38_Demux_110).getLsbD 10 then i.wdata_i.getLsbD 2 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 2), (if (w_auto_builder_cc_38_Demux_110).getLsbD 11 then i.wdata_i.getLsbD 3 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 3), (if (w_auto_builder_cc_38_Demux_110).getLsbD 12 then i.wdata_i.getLsbD 4 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 4), (if (w_auto_builder_cc_38_Demux_110).getLsbD 13 then i.wdata_i.getLsbD 5 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 5), (if (w_auto_builder_cc_38_Demux_110).getLsbD 14 then i.wdata_i.getLsbD 6 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 6), (if (w_auto_builder_cc_38_Demux_110).getLsbD 15 then i.wdata_i.getLsbD 7 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 7)]
  let w_procmux_121 : BitVec 16 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 0 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 0), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 1 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 1), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 2 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 2), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 3 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 3), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 4 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 4), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 5 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 5), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 6 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 6), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 7 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 7), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 8 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 0), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 9 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 1), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 10 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 2), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 11 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 3), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 12 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 4), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 13 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 5), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 14 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 6), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_128_Bwmux_112).getLsbD 15 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 7)]
  let w_auto_builder_cc_330_Biop_33 : BitVec 1 := BitVec.ofBoolListLE [(((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q).toNat) == ((s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q).toNat))]
  let w_auto_builder_cc_359_Unop_115 : BitVec 1 := BitVec.ofBoolListLE [(!(w_auto_builder_cc_330_Biop_33).getLsbD 0)]
  let w_auto_builder_cc_330_Biop_85 : BitVec 1 := BitVec.ofBoolListLE [((w_auto_builder_cc_359_Unop_115).getLsbD 0 && i.rready_i.getLsbD 0)]
  let w_auto_builder_cc_359_Unop_87 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_under_rst.getLsbD 0)]
  let w_auto_builder_cc_330_Biop_89 : BitVec 1 := BitVec.ofBoolListLE [((w_auto_builder_cc_330_Biop_85).getLsbD 0 && (w_auto_builder_cc_359_Unop_87).getLsbD 0)]
  let w_auto_builder_cc_330_Biop_23 : BitVec 1 := BitVec.ofBoolListLE [((w_auto_builder_cc_330_Biop_89).getLsbD 0 && s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0)]
  let w_auto_builder_cc_330_Biop_78 : BitVec 2 := (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q + BitVec.ofBoolListLE [true, false])
  let w_procmux_123 : BitVec 2 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_330_Biop_89).getLsbD 0 then (w_auto_builder_cc_330_Biop_78).getLsbD 0 else s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0), (if (w_auto_builder_cc_330_Biop_89).getLsbD 0 then (w_auto_builder_cc_330_Biop_78).getLsbD 1 else s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 1)]
  let w_procmux_126 : BitVec 2 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_330_Biop_23).getLsbD 0 then false else (w_procmux_123).getLsbD 0), (if (w_auto_builder_cc_330_Biop_23).getLsbD 0 then false else (w_procmux_123).getLsbD 1)]
  let w_procmux_129 : BitVec 2 := BitVec.ofBoolListLE [(if i.clr_i.getLsbD 0 then false else (w_procmux_126).getLsbD 0), (if i.clr_i.getLsbD 0 then false else (w_procmux_126).getLsbD 1)]
  let w_auto_builder_cc_359_Unop_27 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 1)]
  let w_procmux_133 : BitVec 2 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_330_Biop_23).getLsbD 0 then false else (w_procmux_129).getLsbD 0), (if (w_auto_builder_cc_330_Biop_23).getLsbD 0 then (w_auto_builder_cc_359_Unop_27).getLsbD 0 else (w_procmux_129).getLsbD 1)]
  let w_procmux_136 : BitVec 2 := BitVec.ofBoolListLE [(if i.clr_i.getLsbD 0 then false else (w_procmux_133).getLsbD 0), (if i.clr_i.getLsbD 0 then false else (w_procmux_133).getLsbD 1)]
  let w_procmux_140 : BitVec 2 := BitVec.ofBoolListLE [(if i.clr_i.getLsbD 0 then false else (w_procmux_136).getLsbD 0), (if i.clr_i.getLsbD 0 then false else (w_procmux_136).getLsbD 1)]
  let w_auto_builder_cc_330_Biop_19 : BitVec 1 := BitVec.ofBoolListLE [((w_auto_builder_cc_330_Biop_83).getLsbD 0 && s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0)]
  let w_auto_builder_cc_330_Biop_62 : BitVec 2 := (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q + BitVec.ofBoolListLE [true, false])
  let w_procmux_142 : BitVec 2 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_330_Biop_62).getLsbD 0 else s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0), (if (w_auto_builder_cc_330_Biop_83).getLsbD 0 then (w_auto_builder_cc_330_Biop_62).getLsbD 1 else s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 1)]
  let w_procmux_145 : BitVec 2 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_330_Biop_19).getLsbD 0 then false else (w_procmux_142).getLsbD 0), (if (w_auto_builder_cc_330_Biop_19).getLsbD 0 then false else (w_procmux_142).getLsbD 1)]
  let w_procmux_148 : BitVec 2 := BitVec.ofBoolListLE [(if i.clr_i.getLsbD 0 then false else (w_procmux_145).getLsbD 0), (if i.clr_i.getLsbD 0 then false else (w_procmux_145).getLsbD 1)]
  let w_auto_builder_cc_359_Unop_25 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 1)]
  let w_procmux_152 : BitVec 2 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_330_Biop_19).getLsbD 0 then false else (w_procmux_148).getLsbD 0), (if (w_auto_builder_cc_330_Biop_19).getLsbD 0 then (w_auto_builder_cc_359_Unop_25).getLsbD 0 else (w_procmux_148).getLsbD 1)]
  let w_procmux_155 : BitVec 2 := BitVec.ofBoolListLE [(if i.clr_i.getLsbD 0 then false else (w_procmux_152).getLsbD 0), (if i.clr_i.getLsbD 0 then false else (w_procmux_152).getLsbD 1)]
  let w_procmux_159 : BitVec 2 := BitVec.ofBoolListLE [(if i.clr_i.getLsbD 0 then false else (w_procmux_155).getLsbD 0), (if i.clr_i.getLsbD 0 then false else (w_procmux_155).getLsbD 1)]
  let w_auto_builder_cc_359_Unop_8 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_under_rst.getLsbD 0)]
  let w_procmux_161 : BitVec 1 := BitVec.ofBoolListLE [(if s.r_gen_normal_fifo_under_rst.getLsbD 0 then (w_auto_builder_cc_359_Unop_8).getLsbD 0 else s.r_gen_normal_fifo_under_rst.getLsbD 0)]
  {
    r__driver_gen_normal_fifo_storage_0 := BitVec.ofBoolListLE [(w_procmux_121).getLsbD 0, (w_procmux_121).getLsbD 1, (w_procmux_121).getLsbD 2, (w_procmux_121).getLsbD 3, (w_procmux_121).getLsbD 4, (w_procmux_121).getLsbD 5, (w_procmux_121).getLsbD 6, (w_procmux_121).getLsbD 7]
    r__driver_gen_normal_fifo_storage_1 := BitVec.ofBoolListLE [(w_procmux_121).getLsbD 8, (w_procmux_121).getLsbD 9, (w_procmux_121).getLsbD 10, (w_procmux_121).getLsbD 11, (w_procmux_121).getLsbD 12, (w_procmux_121).getLsbD 13, (w_procmux_121).getLsbD 14, (w_procmux_121).getLsbD 15]
    r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := BitVec.ofBoolListLE [(if (!(i.rst_ni.getLsbD 0)) then false else (w_procmux_140).getLsbD 0), (if (!(i.rst_ni.getLsbD 0)) then false else (w_procmux_140).getLsbD 1)]
    r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := BitVec.ofBoolListLE [(if (!(i.rst_ni.getLsbD 0)) then false else (w_procmux_159).getLsbD 0), (if (!(i.rst_ni.getLsbD 0)) then false else (w_procmux_159).getLsbD 1)]
    r_gen_normal_fifo_under_rst := BitVec.ofBoolListLE [(if (!(i.rst_ni.getLsbD 0)) then true else (w_procmux_161).getLsbD 0)]
  }

def out (s : GState) (i : Input) : Output :=
  let w_auto_opt_expr_cc_716_replace_const_cells_163 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 1)]
  let w_auto_builder_cc_330_Biop_31 : BitVec 1 := BitVec.ofBoolListLE [(((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q).toNat) == ((BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0, (w_auto_opt_expr_cc_716_replace_const_cells_163).getLsbD 0]).toNat))]
  let w_auto_builder_cc_359_Unop_11 : BitVec 1 := BitVec.ofBoolListLE [(!(w_auto_builder_cc_330_Biop_31).getLsbD 0)]
  let w_auto_builder_cc_359_Unop_13 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_under_rst.getLsbD 0)]
  let w_auto_builder_cc_330_Biop_15 : BitVec 1 := BitVec.ofBoolListLE [((w_auto_builder_cc_359_Unop_11).getLsbD 0 && (w_auto_builder_cc_359_Unop_13).getLsbD 0)]
  let w_auto_builder_cc_330_Biop_33 : BitVec 1 := BitVec.ofBoolListLE [(((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q).toNat) == ((s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q).toNat))]
  let w_auto_builder_cc_359_Unop_115 : BitVec 1 := BitVec.ofBoolListLE [(!(w_auto_builder_cc_330_Biop_33).getLsbD 0)]
  let w_auto_builder_cc_330_Biop_44 : BitVec 1 := BitVec.ofBoolListLE [(((BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 1]).toNat) == ((BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 1]).toNat))]
  let w_auto_builder_cc_330_Biop_37 : BitVec 2 := (BitVec.ofBoolListLE [false, true] - BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0, false])
  let w_auto_builder_cc_330_Biop_39 : BitVec 2 := ((w_auto_builder_cc_330_Biop_37) + BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0, false])
  let w_auto_builder_cc_330_Biop_41 : BitVec 2 := (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0, false] - BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0, false])
  let w_auto_slang_frontend_cc_2012_operator___36 : BitVec 2 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_330_Biop_44).getLsbD 0 then (w_auto_builder_cc_330_Biop_41).getLsbD 0 else (w_auto_builder_cc_330_Biop_39).getLsbD 0), (if (w_auto_builder_cc_330_Biop_44).getLsbD 0 then (w_auto_builder_cc_330_Biop_41).getLsbD 1 else (w_auto_builder_cc_330_Biop_39).getLsbD 1)]
  let w_auto_slang_frontend_cc_2012_operator___35 : BitVec 2 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_330_Biop_31).getLsbD 0 then false else (w_auto_slang_frontend_cc_2012_operator___36).getLsbD 0), (if (w_auto_builder_cc_330_Biop_31).getLsbD 0 then true else (w_auto_slang_frontend_cc_2012_operator___36).getLsbD 1)]
  let w_auto_builder_cc_56_Lt_91 : BitVec 1 := BitVec.ofBoolListLE [(((BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0, false, false]).toInt) < ((BitVec.ofBoolListLE [false, true, false]).toInt))]
  let w_auto_builder_cc_195_Bmux_93 : BitVec 8 := BitVec.ofBoolListLE [(if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 0 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 0 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 1 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 1 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 2 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 2 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 3 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 3 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 4 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 4 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 5 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 5 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 6 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 6 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 7 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 7 else false))]
  let w_auto_builder_cc_112_Mux_95 : BitVec 8 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_56_Lt_91).getLsbD 0 then (w_auto_builder_cc_195_Bmux_93).getLsbD 0 else false), (if (w_auto_builder_cc_56_Lt_91).getLsbD 0 then (w_auto_builder_cc_195_Bmux_93).getLsbD 1 else false), (if (w_auto_builder_cc_56_Lt_91).getLsbD 0 then (w_auto_builder_cc_195_Bmux_93).getLsbD 2 else false), (if (w_auto_builder_cc_56_Lt_91).getLsbD 0 then (w_auto_builder_cc_195_Bmux_93).getLsbD 3 else false), (if (w_auto_builder_cc_56_Lt_91).getLsbD 0 then (w_auto_builder_cc_195_Bmux_93).getLsbD 4 else false), (if (w_auto_builder_cc_56_Lt_91).getLsbD 0 then (w_auto_builder_cc_195_Bmux_93).getLsbD 5 else false), (if (w_auto_builder_cc_56_Lt_91).getLsbD 0 then (w_auto_builder_cc_195_Bmux_93).getLsbD 6 else false), (if (w_auto_builder_cc_56_Lt_91).getLsbD 0 then (w_auto_builder_cc_195_Bmux_93).getLsbD 7 else false)]
  let w_auto_slang_frontend_cc_2012_operator___117 : BitVec 8 := BitVec.ofBoolListLE [(if (w_auto_builder_cc_330_Biop_33).getLsbD 0 then false else (w_auto_builder_cc_112_Mux_95).getLsbD 0), (if (w_auto_builder_cc_330_Biop_33).getLsbD 0 then false else (w_auto_builder_cc_112_Mux_95).getLsbD 1), (if (w_auto_builder_cc_330_Biop_33).getLsbD 0 then false else (w_auto_builder_cc_112_Mux_95).getLsbD 2), (if (w_auto_builder_cc_330_Biop_33).getLsbD 0 then false else (w_auto_builder_cc_112_Mux_95).getLsbD 3), (if (w_auto_builder_cc_330_Biop_33).getLsbD 0 then false else (w_auto_builder_cc_112_Mux_95).getLsbD 4), (if (w_auto_builder_cc_330_Biop_33).getLsbD 0 then false else (w_auto_builder_cc_112_Mux_95).getLsbD 5), (if (w_auto_builder_cc_330_Biop_33).getLsbD 0 then false else (w_auto_builder_cc_112_Mux_95).getLsbD 6), (if (w_auto_builder_cc_330_Biop_33).getLsbD 0 then false else (w_auto_builder_cc_112_Mux_95).getLsbD 7)]
  {
    depth_o := BitVec.ofBoolListLE [(w_auto_slang_frontend_cc_2012_operator___35).getLsbD 0, (w_auto_slang_frontend_cc_2012_operator___35).getLsbD 1]
    err_o := BitVec.ofBoolListLE [false]
    full_o := BitVec.ofBoolListLE [(w_auto_builder_cc_330_Biop_31).getLsbD 0]
    rdata_o := BitVec.ofBoolListLE [(w_auto_slang_frontend_cc_2012_operator___117).getLsbD 0, (w_auto_slang_frontend_cc_2012_operator___117).getLsbD 1, (w_auto_slang_frontend_cc_2012_operator___117).getLsbD 2, (w_auto_slang_frontend_cc_2012_operator___117).getLsbD 3, (w_auto_slang_frontend_cc_2012_operator___117).getLsbD 4, (w_auto_slang_frontend_cc_2012_operator___117).getLsbD 5, (w_auto_slang_frontend_cc_2012_operator___117).getLsbD 6, (w_auto_slang_frontend_cc_2012_operator___117).getLsbD 7]
    rvalid_o := BitVec.ofBoolListLE [(w_auto_builder_cc_359_Unop_115).getLsbD 0]
    wready_o := BitVec.ofBoolListLE [(w_auto_builder_cc_330_Biop_15).getLsbD 0]
  }

def init : GState :=
  {
    r__driver_gen_normal_fifo_storage_0 := BitVec.ofBoolListLE [false, false, false, false, false, false, false, false]
    r__driver_gen_normal_fifo_storage_1 := BitVec.ofBoolListLE [false, false, false, false, false, false, false, false]
    r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := BitVec.ofBoolListLE [false, false]
    r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := BitVec.ofBoolListLE [false, false]
    r_gen_normal_fifo_under_rst := BitVec.ofBoolListLE [false]
  }

/-- Flattened state/output values for the independent crosscheck. -/
def probe (s : GState) (i : Input) : List Nat :=
  let s' := step s i
  let o := out s i
  [s'.r__driver_gen_normal_fifo_storage_0.toNat, s'.r__driver_gen_normal_fifo_storage_1.toNat, s'.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.toNat, s'.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.toNat, s'.r_gen_normal_fifo_under_rst.toNat, o.depth_o.toNat, o.err_o.toNat, o.full_o.toNat, o.rdata_o.toNat, o.rvalid_o.toNat, o.wready_o.toNat]

def probeInit (i : Input) : List Nat := probe init i

end RTLLink.Spec.Gen.PrimFifoSync
-- Generated by cli/rtllink/emit_generic.py; DO NOT EDIT.
-- DO NOT EDIT: re-run the emitter instead.
--
-- image: prim_fifo_sync_indep_unmodified.json
-- image sha256: 041a735ca1551d79e250701a7f369ff8f809b863b39e7660b3f9013b28b26968
-- module: prim_fifo_sync_indep
-- cells: 47 ($add 3, $aldff 3, $and 6, $bmux 1, $bwmux 1, $demux 1, $dff 2, $eq 3, $mux 17, $not 8, $sub 2)
-- accepted cells: $add $adff $adffe $aldff $and $bmux $bwmux $demux $dff $dffe $eq $ge $gt $le $logic_and $logic_not $logic_or $lt $mul $mux $nand $ne $neg $nor $not $or $pmux $reduce_and $reduce_bool $reduce_or $reduce_xnor $reduce_xor $sdff $sdffe $shift $shiftx $shl $shr $sshl $sshr $sub $uge $ugt $ule $ult $xnor $xor
-- scope: one clock, two-valued nets, no X/Z, no delays, no hierarchy.
-- blackbox cells are abstract inputs; no combinational law is claimed.
-- src (module): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:14.8
-- src (cell $14): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:53.26-53.66
-- src (cell $17): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:54.26-54.66
-- src (cell $19): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:57.31-57.45
-- src (cell $21): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:58.31-58.45
-- src (cell $24): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:61.19-61.86
-- src (cell $26): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:63.20-63.54
-- src (cell $28): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:71.20-71.50
-- src (cell $29): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:71.53-71.86
-- src (cell $3): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:153.22-153.32
-- src (cell $30): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:72.20-72.52
-- src (cell $31): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:72.20-72.70
-- src (cell $32): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:71.20-72.70
-- src (cell $33): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:70.20-72.70
-- src (cell $38): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:126.28-126.74
-- src (cell $45): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:138.28-138.74
-- src (cell $5): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:162.23-162.30
-- src (cell $6): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:162.33-162.43
-- src (cell $61): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:181.29-181.48
-- src (cell $63): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:182.29-182.48
-- src (cell $64): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:182.51-182.61
-- src (cell $65): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:182.29-182.61
-- src (cell $67): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:187.28-187.46
-- src (cell $7): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:162.23-162.43
-- src (cell $70): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:191.9-191.38
-- src (cell $71): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:191.9-191.38
-- src (cell $75): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:202.25-202.31
-- src (cell $77): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:206.24-206.53
-- src (cell $driver$gen_normal_fifo.storage[0]): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:189.5
-- src (cell $driver$gen_normal_fifo.storage[1]): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:189.5
-- src (cell $driver$gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:130.5
-- src (cell $driver$gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:118.5
-- src (cell $driver$gen_normal_fifo.under_rst): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:149.5
-- src (cell $procmux$1): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:191.9-191.39|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:190.7-192.10
-- src (cell $procmux$13): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:136.9-136.46|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:135.16-139.10
-- src (cell $procmux$16): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:134.9-134.45|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:133.16-139.10
-- src (cell $procmux$20): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:134.9-134.45|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:133.16-139.10
-- src (cell $procmux$22): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:126.9-126.75|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:125.16-127.10
-- src (cell $procmux$25): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:124.9-124.46|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:123.16-127.10
-- src (cell $procmux$28): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:122.9-122.45|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:121.16-127.10
-- src (cell $procmux$3): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:138.9-138.75|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:137.16-139.10
-- src (cell $procmux$32): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:124.9-124.46|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:123.16-127.10
-- src (cell $procmux$35): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:122.9-122.45|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:121.16-127.10
-- src (cell $procmux$39): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:122.9-122.45|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:121.16-127.10
-- src (cell $procmux$41): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:153.9-153.33|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:152.16-154.10
-- src (cell $procmux$6): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:136.9-136.46|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:135.16-139.10
-- src (cell $procmux$9): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:134.9-134.45|external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:133.16-139.10
-- src (net $gen_normal_fifo.storage$72): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:190.7-192.10
-- src (net $gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q$46): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:137.16-139.10
-- src (net $gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q$47): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:135.16-139.10
-- src (net $gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q$48): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:133.16-139.10
-- src (net $gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q$39): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:125.16-127.10
-- src (net $gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q$40): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:123.16-127.10
-- src (net $gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q$41): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:121.16-127.10
-- src (net $gen_normal_fifo.under_rst$4): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:152.16-154.10
-- src (net clk_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:24.27
-- src (net clr_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:27.27
-- src (net depth_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:38.27
-- src (net err_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:39.27
-- src (net full_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:37.27
-- src (net gen_normal_fifo.empty): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:157.11
-- src (net gen_normal_fifo.fifo_empty): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:145.54
-- src (net gen_normal_fifo.fifo_incr_rptr): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:145.38
-- src (net gen_normal_fifo.fifo_incr_wptr): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:145.22
-- src (net gen_normal_fifo.fifo_rptr): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:144.33
-- src (net gen_normal_fifo.fifo_wptr): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:144.22
-- src (net gen_normal_fifo.rdata_int): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:194.23
-- src (net gen_normal_fifo.storage): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:184.34
-- src (net gen_normal_fifo.storage_rdata): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:185.23
-- src (net gen_normal_fifo.u_fifo_cnt.clk_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:21.9
-- src (net gen_normal_fifo.u_fifo_cnt.clr_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:23.9
-- src (net gen_normal_fifo.u_fifo_cnt.depth_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:33.29
-- src (net gen_normal_fifo.u_fifo_cnt.empty_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:30.16
-- src (net gen_normal_fifo.u_fifo_cnt.err_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:34.16
-- src (net gen_normal_fifo.u_fifo_cnt.full_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:29.16
-- src (net gen_normal_fifo.u_fifo_cnt.incr_rptr_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:25.9
-- src (net gen_normal_fifo.u_fifo_cnt.incr_wptr_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:24.9
-- src (net gen_normal_fifo.u_fifo_cnt.rptr_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:28.27
-- src (net gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:40.24
-- src (net gen_normal_fifo.u_fifo_cnt.rptr_wrap_msb): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:47.24
-- src (net gen_normal_fifo.u_fifo_cnt.rptr_wrap_set): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:52.24
-- src (net gen_normal_fifo.u_fifo_cnt.rptr_wrap_set_cnt): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:40.41
-- src (net gen_normal_fifo.u_fifo_cnt.rst_ni): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:22.9
-- src (net gen_normal_fifo.u_fifo_cnt.wptr_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:27.27
-- src (net gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:39.24
-- src (net gen_normal_fifo.u_fifo_cnt.wptr_wrap_msb): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:47.9
-- src (net gen_normal_fifo.u_fifo_cnt.wptr_wrap_set): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:52.9
-- src (net gen_normal_fifo.u_fifo_cnt.wptr_wrap_set_cnt): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync_cnt.sv:39.41
-- src (net gen_normal_fifo.under_rst): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:148.11
-- src (net rdata_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:35.27
-- src (net rready_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:34.27
-- src (net rst_ni): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:25.27
-- src (net rvalid_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:33.27
-- src (net wdata_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:31.27
-- src (net wready_o): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:30.27
-- src (net wvalid_i): external/opentitan/upstream/hw/ip/prim/rtl/prim_fifo_sync.sv:29.27
-- no bv_decide, no native_decide, no custom axiom.


set_option autoImplicit false
set_option linter.unusedVariables false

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
  let w_auto_opt_expr_cc_728_replace_const_cells_43 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 1)]
  let w_n_24 : BitVec 1 := BitVec.ofBoolListLE [(((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q).toNat) == ((BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0, (w_auto_opt_expr_cc_728_replace_const_cells_43).getLsbD 0]).toNat))]
  let w_n_5 : BitVec 1 := BitVec.ofBoolListLE [(!(w_n_24).getLsbD 0)]
  let w_n_6 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_under_rst.getLsbD 0)]
  let w_n_7 : BitVec 1 := BitVec.ofBoolListLE [((w_n_5).getLsbD 0 && (w_n_6).getLsbD 0)]
  let w_n_61 : BitVec 1 := BitVec.ofBoolListLE [(i.wvalid_i.getLsbD 0 && (w_n_7).getLsbD 0)]
  let w_n_70 : BitVec 16 := BitVec.ofBoolListLE [(if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 0) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then true else false), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0] == 1) then true else false)]
  let w_n_71 : BitVec 16 := BitVec.ofBoolListLE [(if (w_n_70).getLsbD 0 then i.wdata_i.getLsbD 0 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 0), (if (w_n_70).getLsbD 1 then i.wdata_i.getLsbD 1 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 1), (if (w_n_70).getLsbD 2 then i.wdata_i.getLsbD 2 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 2), (if (w_n_70).getLsbD 3 then i.wdata_i.getLsbD 3 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 3), (if (w_n_70).getLsbD 4 then i.wdata_i.getLsbD 4 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 4), (if (w_n_70).getLsbD 5 then i.wdata_i.getLsbD 5 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 5), (if (w_n_70).getLsbD 6 then i.wdata_i.getLsbD 6 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 6), (if (w_n_70).getLsbD 7 then i.wdata_i.getLsbD 7 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 7), (if (w_n_70).getLsbD 8 then i.wdata_i.getLsbD 0 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 0), (if (w_n_70).getLsbD 9 then i.wdata_i.getLsbD 1 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 1), (if (w_n_70).getLsbD 10 then i.wdata_i.getLsbD 2 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 2), (if (w_n_70).getLsbD 11 then i.wdata_i.getLsbD 3 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 3), (if (w_n_70).getLsbD 12 then i.wdata_i.getLsbD 4 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 4), (if (w_n_70).getLsbD 13 then i.wdata_i.getLsbD 5 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 5), (if (w_n_70).getLsbD 14 then i.wdata_i.getLsbD 6 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 6), (if (w_n_70).getLsbD 15 then i.wdata_i.getLsbD 7 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 7)]
  let w_procmux_1 : BitVec 16 := BitVec.ofBoolListLE [(if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 0 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 0), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 1 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 1), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 2 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 2), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 3 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 3), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 4 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 4), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 5 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 5), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 6 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 6), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 7 else s.r__driver_gen_normal_fifo_storage_0.getLsbD 7), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 8 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 0), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 9 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 1), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 10 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 2), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 11 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 3), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 12 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 4), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 13 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 5), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 14 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 6), (if (w_n_61).getLsbD 0 then (w_n_71).getLsbD 15 else s.r__driver_gen_normal_fifo_storage_1.getLsbD 7)]
  let w_n_26 : BitVec 1 := BitVec.ofBoolListLE [(((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q).toNat) == ((s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q).toNat))]
  let w_n_75 : BitVec 1 := BitVec.ofBoolListLE [(!(w_n_26).getLsbD 0)]
  let w_n_63 : BitVec 1 := BitVec.ofBoolListLE [((w_n_75).getLsbD 0 && i.rready_i.getLsbD 0)]
  let w_n_64 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_under_rst.getLsbD 0)]
  let w_n_65 : BitVec 1 := BitVec.ofBoolListLE [((w_n_63).getLsbD 0 && (w_n_64).getLsbD 0)]
  let w_n_17 : BitVec 1 := BitVec.ofBoolListLE [((w_n_65).getLsbD 0 && s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0)]
  let w_n_45 : BitVec 2 := (s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q + BitVec.ofBoolListLE [true, false])
  let w_procmux_3 : BitVec 2 := BitVec.ofBoolListLE [(if (w_n_65).getLsbD 0 then (w_n_45).getLsbD 0 else s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0), (if (w_n_65).getLsbD 0 then (w_n_45).getLsbD 1 else s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 1)]
  let w_procmux_6 : BitVec 2 := BitVec.ofBoolListLE [(if (w_n_17).getLsbD 0 then false else (w_procmux_3).getLsbD 0), (if (w_n_17).getLsbD 0 then false else (w_procmux_3).getLsbD 1)]
  let w_procmux_9 : BitVec 2 := BitVec.ofBoolListLE [(if i.clr_i.getLsbD 0 then false else (w_procmux_6).getLsbD 0), (if i.clr_i.getLsbD 0 then false else (w_procmux_6).getLsbD 1)]
  let w_n_21 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 1)]
  let w_procmux_13 : BitVec 2 := BitVec.ofBoolListLE [(if (w_n_17).getLsbD 0 then false else (w_procmux_9).getLsbD 0), (if (w_n_17).getLsbD 0 then (w_n_21).getLsbD 0 else (w_procmux_9).getLsbD 1)]
  let w_procmux_16 : BitVec 2 := BitVec.ofBoolListLE [(if i.clr_i.getLsbD 0 then false else (w_procmux_13).getLsbD 0), (if i.clr_i.getLsbD 0 then false else (w_procmux_13).getLsbD 1)]
  let w_procmux_20 : BitVec 2 := BitVec.ofBoolListLE [(if i.clr_i.getLsbD 0 then false else (w_procmux_16).getLsbD 0), (if i.clr_i.getLsbD 0 then false else (w_procmux_16).getLsbD 1)]
  let w_n_14 : BitVec 1 := BitVec.ofBoolListLE [((w_n_61).getLsbD 0 && s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0)]
  let w_n_38 : BitVec 2 := (s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q + BitVec.ofBoolListLE [true, false])
  let w_procmux_22 : BitVec 2 := BitVec.ofBoolListLE [(if (w_n_61).getLsbD 0 then (w_n_38).getLsbD 0 else s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0), (if (w_n_61).getLsbD 0 then (w_n_38).getLsbD 1 else s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 1)]
  let w_procmux_25 : BitVec 2 := BitVec.ofBoolListLE [(if (w_n_14).getLsbD 0 then false else (w_procmux_22).getLsbD 0), (if (w_n_14).getLsbD 0 then false else (w_procmux_22).getLsbD 1)]
  let w_procmux_28 : BitVec 2 := BitVec.ofBoolListLE [(if i.clr_i.getLsbD 0 then false else (w_procmux_25).getLsbD 0), (if i.clr_i.getLsbD 0 then false else (w_procmux_25).getLsbD 1)]
  let w_n_19 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 1)]
  let w_procmux_32 : BitVec 2 := BitVec.ofBoolListLE [(if (w_n_14).getLsbD 0 then false else (w_procmux_28).getLsbD 0), (if (w_n_14).getLsbD 0 then (w_n_19).getLsbD 0 else (w_procmux_28).getLsbD 1)]
  let w_procmux_35 : BitVec 2 := BitVec.ofBoolListLE [(if i.clr_i.getLsbD 0 then false else (w_procmux_32).getLsbD 0), (if i.clr_i.getLsbD 0 then false else (w_procmux_32).getLsbD 1)]
  let w_procmux_39 : BitVec 2 := BitVec.ofBoolListLE [(if i.clr_i.getLsbD 0 then false else (w_procmux_35).getLsbD 0), (if i.clr_i.getLsbD 0 then false else (w_procmux_35).getLsbD 1)]
  let w_n_3 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_under_rst.getLsbD 0)]
  let w_procmux_41 : BitVec 1 := BitVec.ofBoolListLE [(if s.r_gen_normal_fifo_under_rst.getLsbD 0 then (w_n_3).getLsbD 0 else s.r_gen_normal_fifo_under_rst.getLsbD 0)]
  {
    r__driver_gen_normal_fifo_storage_0 := BitVec.ofBoolListLE [(w_procmux_1).getLsbD 0, (w_procmux_1).getLsbD 1, (w_procmux_1).getLsbD 2, (w_procmux_1).getLsbD 3, (w_procmux_1).getLsbD 4, (w_procmux_1).getLsbD 5, (w_procmux_1).getLsbD 6, (w_procmux_1).getLsbD 7]
    r__driver_gen_normal_fifo_storage_1 := BitVec.ofBoolListLE [(w_procmux_1).getLsbD 8, (w_procmux_1).getLsbD 9, (w_procmux_1).getLsbD 10, (w_procmux_1).getLsbD 11, (w_procmux_1).getLsbD 12, (w_procmux_1).getLsbD 13, (w_procmux_1).getLsbD 14, (w_procmux_1).getLsbD 15]
    r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := BitVec.ofBoolListLE [(if (!(i.rst_ni.getLsbD 0)) then false else (w_procmux_20).getLsbD 0), (if (!(i.rst_ni.getLsbD 0)) then false else (w_procmux_20).getLsbD 1)]
    r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := BitVec.ofBoolListLE [(if (!(i.rst_ni.getLsbD 0)) then false else (w_procmux_39).getLsbD 0), (if (!(i.rst_ni.getLsbD 0)) then false else (w_procmux_39).getLsbD 1)]
    r_gen_normal_fifo_under_rst := BitVec.ofBoolListLE [(if (!(i.rst_ni.getLsbD 0)) then true else (w_procmux_41).getLsbD 0)]
  }

def out (s : GState) (i : Input) : Output :=
  let w_auto_opt_expr_cc_728_replace_const_cells_43 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 1)]
  let w_n_24 : BitVec 1 := BitVec.ofBoolListLE [(((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q).toNat) == ((BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0, (w_auto_opt_expr_cc_728_replace_const_cells_43).getLsbD 0]).toNat))]
  let w_n_5 : BitVec 1 := BitVec.ofBoolListLE [(!(w_n_24).getLsbD 0)]
  let w_n_6 : BitVec 1 := BitVec.ofBoolListLE [(!s.r_gen_normal_fifo_under_rst.getLsbD 0)]
  let w_n_7 : BitVec 1 := BitVec.ofBoolListLE [((w_n_5).getLsbD 0 && (w_n_6).getLsbD 0)]
  let w_n_26 : BitVec 1 := BitVec.ofBoolListLE [(((s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q).toNat) == ((s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q).toNat))]
  let w_n_75 : BitVec 1 := BitVec.ofBoolListLE [(!(w_n_26).getLsbD 0)]
  let w_n_28 : BitVec 1 := BitVec.ofBoolListLE [(((BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 1]).toNat) == ((BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 1]).toNat))]
  let w_n_30 : BitVec 2 := (BitVec.ofBoolListLE [false, true] - BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0, false])
  let w_n_31 : BitVec 2 := ((w_n_30) + BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0, false])
  let w_n_29 : BitVec 2 := (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.getLsbD 0, false] - BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0, false])
  let w_n_32 : BitVec 2 := BitVec.ofBoolListLE [(if (w_n_28).getLsbD 0 then (w_n_29).getLsbD 0 else (w_n_31).getLsbD 0), (if (w_n_28).getLsbD 0 then (w_n_29).getLsbD 1 else (w_n_31).getLsbD 1)]
  let w_n_33 : BitVec 2 := BitVec.ofBoolListLE [(if (w_n_24).getLsbD 0 then false else (w_n_32).getLsbD 0), (if (w_n_24).getLsbD 0 then true else (w_n_32).getLsbD 1)]
  let w_n_67 : BitVec 8 := BitVec.ofBoolListLE [(if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 0 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 0 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 1 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 1 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 2 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 2 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 3 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 3 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 4 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 4 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 5 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 5 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 6 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 6 else false)), (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 1) then s.r__driver_gen_normal_fifo_storage_1.getLsbD 7 else (if (BitVec.ofBoolListLE [s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.getLsbD 0] == 0) then s.r__driver_gen_normal_fifo_storage_0.getLsbD 7 else false))]
  let w_n_77 : BitVec 8 := BitVec.ofBoolListLE [(if (w_n_26).getLsbD 0 then false else (w_n_67).getLsbD 0), (if (w_n_26).getLsbD 0 then false else (w_n_67).getLsbD 1), (if (w_n_26).getLsbD 0 then false else (w_n_67).getLsbD 2), (if (w_n_26).getLsbD 0 then false else (w_n_67).getLsbD 3), (if (w_n_26).getLsbD 0 then false else (w_n_67).getLsbD 4), (if (w_n_26).getLsbD 0 then false else (w_n_67).getLsbD 5), (if (w_n_26).getLsbD 0 then false else (w_n_67).getLsbD 6), (if (w_n_26).getLsbD 0 then false else (w_n_67).getLsbD 7)]
  {
    depth_o := BitVec.ofBoolListLE [(w_n_33).getLsbD 0, (w_n_33).getLsbD 1]
    err_o := BitVec.ofBoolListLE [false]
    full_o := BitVec.ofBoolListLE [(w_n_24).getLsbD 0]
    rdata_o := BitVec.ofBoolListLE [(w_n_77).getLsbD 0, (w_n_77).getLsbD 1, (w_n_77).getLsbD 2, (w_n_77).getLsbD 3, (w_n_77).getLsbD 4, (w_n_77).getLsbD 5, (w_n_77).getLsbD 6, (w_n_77).getLsbD 7]
    rvalid_o := BitVec.ofBoolListLE [(w_n_75).getLsbD 0]
    wready_o := BitVec.ofBoolListLE [(w_n_7).getLsbD 0]
  }

def init : GState :=
  {
    r__driver_gen_normal_fifo_storage_0 := BitVec.ofBoolListLE [false, false, false, false, false, false, false, false]
    r__driver_gen_normal_fifo_storage_1 := BitVec.ofBoolListLE [false, false, false, false, false, false, false, false]
    r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := BitVec.ofBoolListLE [false, false]
    r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := BitVec.ofBoolListLE [false, false]
    r_gen_normal_fifo_under_rst := BitVec.ofBoolListLE [false]
  }

/-- Flattened state/output values for the independent crosscheck. -/
def probe (s : GState) (i : Input) : List Nat :=
  let s' := step s i
  let o := out s i
  [s'.r__driver_gen_normal_fifo_storage_0.toNat, s'.r__driver_gen_normal_fifo_storage_1.toNat, s'.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.toNat, s'.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.toNat, s'.r_gen_normal_fifo_under_rst.toNat, o.depth_o.toNat, o.err_o.toNat, o.full_o.toNat, o.rdata_o.toNat, o.rvalid_o.toNat, o.wready_o.toNat]

def probeInit (i : Input) : List Nat := probe init i

end RTLLink.Spec.Gen.PrimFifoSyncIndep

namespace RTLLink.Spec.Gen.PrimFifoSyncFullEquiv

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

/-- init: both images reset every register to zero. -/
theorem primfifo_init_eq : same RTLLink.Spec.Gen.PrimFifoSyncIndep.init
                                 RTLLink.Spec.Gen.PrimFifoSync.init := by
  simp [same, RTLLink.Spec.Gen.PrimFifoSyncIndep.init,
        RTLLink.Spec.Gen.PrimFifoSync.init, cleanBV, ofBoolListLE_eq_cleanBV]

/-- step: full one-step equivalence over all 21 state bits with storage, data
    and the remaining control inputs fully symbolic.  The only BVDecide-opaque
    expressions in the emitted goal are the slang image's `$ge`/`$lt` cells,
    which depend solely on the two pointer LSBs.  A minimal 4-case split on
    those LSBs makes them concrete while keeping everything else symbolic. -/
theorem primfifo_step_eq (s : ASt) (i : AIn) :
    same (RTLLink.Spec.Gen.PrimFifoSyncIndep.step s i)
         (RTLLink.Spec.Gen.PrimFifoSync.step (toB s) (toIn i)) := by
  by_cases hw0 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 0#2 <;>
  by_cases hw1 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 1#2 <;>
  by_cases hw2 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 2#2 <;>
  by_cases hw3 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 3#2 <;>
  by_cases hr0 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 0#2 <;>
  by_cases hr1 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 1#2 <;>
  by_cases hr2 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 2#2 <;>
  by_cases hr3 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 3#2 <;>
    simp only [same, toB, toIn,
          RTLLink.Spec.Gen.PrimFifoSyncIndep.step,
          RTLLink.Spec.Gen.PrimFifoSync.step,
          slang_ge_100, slang_lt_102,
          hw0, hw1, hw2, hw3, hr0, hr1, hr2, hr3] <;>
    simp only [cleanBV, ofBoolListLE_eq_cleanBV, concat_eq_append',
          BitVec.ofBoolListLE] <;>
    simp only [toNat_beq] <;>
    bv_decide

/-- out: all six primary outputs agree, symbolic except the pointer LSBs. -/
theorem primfifo_out_eq (s : ASt) (i : AIn) :
    sameOut (RTLLink.Spec.Gen.PrimFifoSyncIndep.out s i)
            (RTLLink.Spec.Gen.PrimFifoSync.out (toB s) (toIn i)) := by
  by_cases hw0 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 0#2 <;>
  by_cases hw1 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 1#2 <;>
  by_cases hw2 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 2#2 <;>
  by_cases hw3 : s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q = 3#2 <;>
  by_cases hr0 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 0#2 <;>
  by_cases hr1 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 1#2 <;>
  by_cases hr2 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 2#2 <;>
  by_cases hr3 : s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q = 3#2 <;>
    simp only [sameOut, toB, toIn,
          RTLLink.Spec.Gen.PrimFifoSyncIndep.out,
          RTLLink.Spec.Gen.PrimFifoSync.out,
          slang_ge_100, slang_lt_102,
          hw0, hw1, hw2, hw3, hr0, hr1, hr2, hr3] <;>
    simp only [cleanBV, ofBoolListLE_eq_cleanBV, concat_eq_append',
          BitVec.ofBoolListLE] <;>
    simp only [toNat_beq] <;>
    bv_decide

#print axioms primfifo_init_eq
#print axioms primfifo_step_eq
#print axioms primfifo_out_eq
end RTLLink.Spec.Gen.PrimFifoSyncFullEquiv
