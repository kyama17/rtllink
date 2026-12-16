import Std
/-!
  issue #156 Task 4 (second half): generic refinement/spec-transfer layer and
  a concrete connection from the legacy adapted-netlist `PrimFifoD2`
  functional specification (`primFifo_one_step` / `primFifo_out`) to the
  three unmodified `prim_fifo_sync` emitted models:
    - image B `RTLLink.Spec.Gen.PrimFifoSync`      (53 cells, slang 0.48)
    - image A `RTLLink.Spec.Gen.PrimFifoSyncIndep` (47 cells, slang 0.71 + rename)
    - image C `RTLLink.Spec.Gen.PrimFifoSyncSv2v`  (49 cells, sv2v + read_verilog)

  The adapted `PrimFifoD2` state/step/out/init formulas (from
  `lean/RTLLink/Spec/Gen/PrimFifoD2.lean`) and the three unmodified models are
  inlined below; only the top-level `import Std` lines are hoisted.  No model
  theorem file is edited; this file is additive.

  Connection scope (deliberately narrow and honest):
    * `clr_i = 0#1` and `rst_ni = 1#1` are required for the one-step
      connection (the adapted model has `clr_i` tied 0 and holds storage on
      reset while the unmodified models may still compute a write during
      reset).
    * the reachable-state invariant `syncInvX s := primFifoInv (decodeX s)`
      keeps `under_rst = 0` and excludes the invalid pointer pair
      `wptr = rptr + 3 (mod 4)`; output equality fails outside it because the
      unmodified `rvalid_o` is not gated by `under_rst`.
    * raw init agrees with `gPost` for slang images B/A; sv2v image C has
      `under_rst = 1#1` and reaches `gPost` after one reset-deasserted
      (warm-up) cycle.
    * no new axiom, no `bv_decide`, no `native_decide`, no `sorry`; proofs use
      finite pointer/input case splits, `simp`, and kernel-checked helper
      lemmas.  `#print axioms` is recorded below and in
      `examples/prim_fifo_sync/evidence/lean/spec_connection.json`.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace RTLLink.Spec.SpecTransfer

/-- A small deterministic Mealy transition system for the generic spec
transfer layer. -/
structure System (S I O : Type) where
  init : S
  step : S → I → S
  out : S → I → O

/-- State trajectory of a system under an input stream. -/
def System.run {S I O : Type} (T : System S I O) (inp : Nat → I) : Nat → S
  | 0 => T.init
  | t + 1 => T.step (T.run inp t) (inp t)

/-- Output trajectory (the input is sampled with the state at each cycle). -/
def System.eval {S I O : Type} (T : System S I O) (inp : Nat → I) (t : Nat) : O :=
  T.out (T.run inp t) (inp t)

/-- A one-step simulation/refinement relation between two systems. -/
structure Refinement {SA IA OA SB IB OB : Type}
    (A : System SA IA OA) (B : System SB IB OB)
    (R : SA → SB → Prop) (inMap : IA → IB) (outMap : OA → OB) : Prop where
  init : R A.init B.init
  step : ∀ a b ia, R a b → R (A.step a ia) (B.step b (inMap ia))
  out : ∀ a b ia, R a b → outMap (A.out a ia) = B.out b (inMap ia)

/-- The relation holds along the whole trajectory. -/
theorem Refinement.run {SA IA OA SB IB OB : Type}
    {A : System SA IA OA} {B : System SB IB OB}
    {R : SA → SB → Prop} {inMap : IA → IB} {outMap : OA → OB}
    (h : Refinement A B R inMap outMap) (inp : Nat → IA) :
    ∀ t : Nat, R (A.run inp t) (B.run (fun t => inMap (inp t)) t)
  | 0 => h.init
  | t + 1 => h.step _ _ _ (Refinement.run h inp t)

/-- Any state/output property of `A` transfers to `B` through `R`. -/
theorem Refinement.property_transfer {SA IA OA SB IB OB : Type}
    {A : System SA IA OA} {B : System SB IB OB}
    {R : SA → SB → Prop} {inMap : IA → IB} {outMap : OA → OB}
    (h : Refinement A B R inMap outMap) (inp : Nat → IA) (t : Nat)
    (P : SA → Prop) (Q : SB → Prop)
    (hmap : ∀ a b, R a b → P a → Q b)
    (hp : P (A.run inp t)) : Q (B.run (fun t => inMap (inp t)) t) :=
  hmap _ _ (h.run inp t) hp

/-- An invariant of `A` transfers to `B` along the whole trajectory. -/
theorem Refinement.invariant_transfer {SA IA OA SB IB OB : Type}
    {A : System SA IA OA} {B : System SB IB OB}
    {R : SA → SB → Prop} {inMap : IA → IB} {outMap : OA → OB}
    (h : Refinement A B R inMap outMap) (inp : Nat → IA)
    (InvA : SA → Prop) (InvB : SB → Prop)
    (hmap : ∀ a b, R a b → InvA a → InvB b)
    (hinv : ∀ t : Nat, InvA (A.run inp t)) :
    ∀ t : Nat, InvB (B.run (fun t => inMap (inp t)) t) :=
  fun t => hmap _ _ (h.run inp t) (hinv t)

/-- The mapped output trajectory agrees at every cycle. -/
theorem Refinement.eval_transfer {SA IA OA SB IB OB : Type}
    {A : System SA IA OA} {B : System SB IB OB}
    {R : SA → SB → Prop} {inMap : IA → IB} {outMap : OA → OB}
    (h : Refinement A B R inMap outMap) (inp : Nat → IA) (t : Nat) :
    outMap (A.eval inp t) = B.eval (fun t => inMap (inp t)) t :=
  h.out _ _ (inp t) (h.run inp t)

end RTLLink.Spec.SpecTransfer

namespace RTLLink.Spec.Gen.PrimFifoSyncSpecLink

/-! ## Standalone mirror of the legacy FIFO protocol and adapted model

The definitions below are the exact formulas used by the standalone proof;
`FifoInput`/`FifoOutput`/`rtlFifoStep`/`rtlFifoOut` mirror
`lean/RTLLink/Protocol/SyncFifo.lean` + `lean/RTLLink/Spec/RtlSyncFifo.lean`
at `N = 1`, and `D2State`/`d2Step`/`d2Out`/`d2Post`/`toRtl`/`primFifoInv`
mirror `lean/RTLLink/Spec/Gen/PrimFifoD2.lean` +
`lean/RTLLink/Spec/PrimFifoLink.lean`.  The only textual deviation is the
standard point update `upd` (equivalent to `Function.update` in Mathlib,
which is not imported by this bare-`Std` evidence file). -/

structure FifoInput (α : Type) where
  inValid : Bool
  inData : α
  outReady : Bool
  deriving Repr

structure FifoOutput (α : Type) where
  outValid : Bool
  outData : Option α
  inReady : Bool
  deriving Repr

def fifoDepth (N : Nat) : Nat := N + 1
theorem fifoDepth_pos (N : Nat) : 0 < fifoDepth N := by simp [fifoDepth]

structure RtlFifoState (α : Type) (N : Nat) where
  head : Nat
  tail : Nat
  count : Nat
  mem : Fin (fifoDepth N) → α

def rtlFifoWrap (N : Nat) (p : Nat) : Nat :=
  if p = fifoDepth N - 1 then 0 else p + 1

def rtlFifoPush {α : Type} (N : Nat) (s : RtlFifoState α N)
    (i : FifoInput α) : Bool :=
  i.inValid && decide (s.count < fifoDepth N)

def rtlFifoPop {α : Type} (N : Nat) (s : RtlFifoState α N)
    (i : FifoInput α) : Bool :=
  i.outReady && decide (0 < s.count)

def upd {α : Type} {n : Nat} (f : Fin n → α) (k : Fin n) (v : α) :
    Fin n → α :=
  fun j => if j = k then v else f j

def rtlFifoStep {α : Type} (N : Nat) (s : RtlFifoState α N)
    (i : FifoInput α) : RtlFifoState α N :=
  let push := rtlFifoPush N s i
  let pop := rtlFifoPop N s i
  { head := if pop then rtlFifoWrap N s.head else s.head
    tail := if push then rtlFifoWrap N s.tail else s.tail
    count := if push then (if pop then s.count else s.count + 1)
             else (if pop then s.count - 1 else s.count)
    mem := if push then
        upd s.mem ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩
          i.inData
      else s.mem }

def rtlFifoOut {α : Type} (N : Nat) (s : RtlFifoState α N)
    (_i : FifoInput α) : FifoOutput α where
  outValid := decide (0 < s.count)
  outData :=
    if 0 < s.count then
      some (s.mem ⟨s.head % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩)
    else none
  inReady := decide (s.count < fifoDepth N)

/-- Mirror of the adapted `PrimFifoD2` state. -/
structure D2State where
  wptr : BitVec 2
  rptr : BitVec 2
  underRst : Bool
  mem : Fin 2 → BitVec 8

def d2Step (s : D2State) (rst_n : Bool) (i : FifoInput (BitVec 8)) : D2State :=
  if !rst_n then
    { wptr := 0, rptr := 0, underRst := true, mem := s.mem }
  else
    let push := i.inValid && (!(s.wptr == s.rptr + 2)) && (!s.underRst)
    let pop := i.outReady && (!(s.wptr == s.rptr)) && (!s.underRst)
    { wptr := if push then s.wptr + 1 else s.wptr
      rptr := if pop then s.rptr + 1 else s.rptr
      underRst := false
      mem := if push then
          upd s.mem ⟨s.wptr.toNat % 2, Nat.mod_lt _ (by decide)⟩ i.inData
        else s.mem }

def d2Out (s : D2State) : FifoOutput (BitVec 8) :=
  { outValid := (!(s.wptr == s.rptr)) && (!s.underRst)
    outData := if (!(s.wptr == s.rptr)) && (!s.underRst) then
        some (s.mem ⟨s.rptr.toNat % 2, Nat.mod_lt _ (by decide)⟩)
      else none
    inReady := (!(s.wptr == s.rptr + 2)) && (!s.underRst) }

def d2Post : D2State :=
  { wptr := 0, rptr := 0, underRst := false, mem := fun _ => 0 }

def toRtl (s : D2State) : RtlFifoState (BitVec 8) 1 where
  head := s.rptr.toNat % 2
  tail := s.wptr.toNat % 2
  count := if s.wptr = s.rptr then 0
           else if s.wptr = s.rptr + 2 then 2
           else 1
  mem := s.mem

def primFifoInv (s : D2State) : Prop :=
  s.underRst = false ∧
    (s.wptr = s.rptr ∨ s.wptr = s.rptr + 1 ∨ s.wptr = s.rptr + 2)

theorem d2State_ext {a b : D2State}
    (hw : a.wptr = b.wptr) (hr : a.rptr = b.rptr)
    (hu : a.underRst = b.underRst) (hm : a.mem = b.mem) : a = b := by
  cases a; cases b; simp_all

end RTLLink.Spec.Gen.PrimFifoSyncSpecLink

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

-- Generated by cli/rtllink/emit_generic.py; DO NOT EDIT.
-- DO NOT EDIT: re-run the emitter instead.
--
-- image: prim_fifo_sync_sv2v_unmodified.json
-- image sha256: ba518a83a4f702f3b04da8ad329418b1597086362ff489497b2f2826aadb4497
-- module: prim_fifo_sync_sv2v
-- cells: 49 ($add 5, $adff 3, $and 7, $dff 1, $eq 3, $mul 2, $mux 11, $neg 2, $not 9, $or 1, $shift 2, $shiftx 1, $sub 2)
-- accepted cells: $add $adff $adffe $aldff $and $bmux $bwmux $demux $dff $dffe $eq $ge $gt $le $logic_and $logic_not $logic_or $lt $mul $mux $nand $ne $neg $nor $not $or $pmux $reduce_and $reduce_bool $reduce_or $reduce_xnor $reduce_xor $sdff $sdffe $shift $shiftx $shl $shr $sshl $sshr $sub $uge $ugt $ule $ult $xnor $xor
-- scope: one clock, two-valued nets, no X/Z, no delays, no hierarchy.
-- blackbox cells are abstract inputs; no combinational law is claimed.
-- src (module): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:129.1-285.10
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:238$not$98): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:238.19-238.29
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:240$and$101): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:240.22-240.42
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:240$not$100): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:240.32-240.42
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:240$not$99): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:240.22-240.29
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:258$and$102): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:258.28-258.47
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:259$and$103): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:259.29-259.48
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:259$and$105): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:259.28-259.62
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:259$not$104): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:259.52-259.62
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:262$add$107): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:262.34-262.60
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:262$mul$106): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:262.35-262.52
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:262$shiftx$108): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:262.34-262.60
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$add$116): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.13-265.39
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$and$120): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$mul$115): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.14-265.31
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$neg$117): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$neg$121): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$not$119): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$or$123): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$shift$118): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$shift$122): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:275$not$124): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:275.23-275.29
-- src (cell $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:278$ternary$125): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:278.23-278.68
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:115$add$173): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:115.25-115.72
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:124$add$176): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:124.25-124.72
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:51$and$141): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:51.25-51.77
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:52$and$143): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:52.25-52.77
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:53$not$144): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:53.30-53.44
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:54$not$145): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:54.30-54.44
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:55$eq$147): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:55.18-55.86
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:56$eq$148): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:56.19-56.53
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$add$152): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61.140-61.216
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$eq$149): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61.55-61.85
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$sub$150): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61.88-61.137
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$sub$151): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61.141-61.189
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$ternary$153): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61.55-61.216
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$ternary$154): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61.20-61.217
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$213): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:116.4-124.73
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$218): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:107.4-115.73
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$procmux$185): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:123.14-123.25|examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:123.10-124.73
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$procmux$188): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:121.14-121.27|examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:121.10-124.73
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$procmux$191): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:119.14-119.19|examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:119.10-124.73
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$procmux$193): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:114.14-114.25|examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:114.10-115.73
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$procmux$196): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:112.14-112.27|examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:112.10-115.73
-- src (cell $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$procmux$199): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:110.14-110.19|examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:110.10-115.73
-- src (cell $procdff$201): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:263.4-265.51
-- src (cell $procdff$208): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:234.4-238.30
-- src (cell $procmux$178): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:264.9-264.23|examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:264.5-265.51
-- src (cell $procmux$183): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:237.14-237.23|examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:237.10-238.30
-- src (net $0$lookahead\genblk1.gen_normal_fifo.storage$109[15:0]$112): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:263.4-265.51
-- src (net $0\genblk1.gen_normal_fifo.under_rst[0:0]): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:234.4-238.30
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:238$not$98_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:238.19-238.29
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:240$not$100_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:240.32-240.42
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:240$not$99_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:240.22-240.29
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:259$and$103_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:259.29-259.48
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:259$not$104_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:259.52-259.62
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:262$add$107_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:262.34-262.60
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:262$mul$106_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:262.35-262.52
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$add$116_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.13-265.39
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$and$120_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$mul$115_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.14-265.31
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$neg$117_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$neg$121_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$not$119_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$or$123_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$shift$118_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (net $examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265$shift$122_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:265.6-265.50
-- src (net $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$0\rptr_wrap_cnt_q[1:0]): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:116.4-124.73
-- src (net $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$0\wptr_wrap_cnt_q[1:0]): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:107.4-115.73
-- src (net $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:115$add$173_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:115.25-115.72
-- src (net $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:124$add$176_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:124.25-124.72
-- src (net $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$add$152_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61.140-61.216
-- src (net $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$eq$149_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61.55-61.85
-- src (net $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$sub$150_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61.88-61.137
-- src (net $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$sub$151_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61.141-61.189
-- src (net $flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$ternary$153_Y): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61.55-61.216
-- src (net clk_i): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:154.8-154.13
-- src (net clr_i): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:156.8-156.13
-- src (net depth_o): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:164.29-164.36
-- src (net err_o): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:165.14-165.19
-- src (net full_o): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:163.14-163.20
-- src (net genblk1.gen_normal_fifo.empty): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:239.9-239.14
-- src (net genblk1.gen_normal_fifo.fifo_empty): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:232.9-232.19
-- src (net genblk1.gen_normal_fifo.fifo_incr_rptr): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:231.9-231.23
-- src (net genblk1.gen_normal_fifo.fifo_incr_wptr): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:230.9-230.23
-- src (net genblk1.gen_normal_fifo.fifo_rptr): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:229.22-229.31
-- src (net genblk1.gen_normal_fifo.fifo_wptr): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:228.22-228.31
-- src (net genblk1.gen_normal_fifo.rdata_int): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:266.23-266.32
-- src (net genblk1.gen_normal_fifo.storage): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:260.32-260.39
-- src (net genblk1.gen_normal_fifo.storage_rdata): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:261.23-261.36
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.clk_i): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:23.8-23.13
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.clr_i): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:25.8-25.13
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.depth_o): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:32.29-32.36
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.empty_o): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:31.14-31.21
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.err_o): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:33.14-33.19
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.full_o): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:30.14-30.20
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.incr_rptr_i): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:27.8-27.19
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.incr_wptr_i): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:26.8-26.19
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.rptr_o): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:29.27-29.33
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:37.23-37.38
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.rptr_wrap_msb): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:42.7-42.20
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.rptr_wrap_set): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:46.7-46.20
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.rptr_wrap_set_cnt): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:38.24-38.41
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.rst_ni): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:24.8-24.14
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.sv2v_cast_2DA09$func$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$136.inp): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:58.28-58.31
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.sv2v_cast_2DA09$func$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$137.inp): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:58.28-58.31
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.sv2v_cast_2DA09$func$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$138.inp): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:58.28-58.31
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.sv2v_cast_2DA09$func$examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:61$139.inp): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:58.28-58.31
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.wptr_o): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:28.27-28.33
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:35.23-35.38
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.wptr_wrap_msb): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:41.7-41.20
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.wptr_wrap_set): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:45.7-45.20
-- src (net genblk1.gen_normal_fifo.u_fifo_cnt.wptr_wrap_set_cnt): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:36.24-36.41
-- src (net genblk1.gen_normal_fifo.under_rst): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:233.8-233.17
-- src (net rdata_o): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:162.28-162.35
-- src (net rready_i): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:161.8-161.16
-- src (net rst_ni): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:155.8-155.14
-- src (net rvalid_o): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:160.14-160.22
-- src (net wdata_i): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:159.22-159.29
-- src (net wready_o): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:158.14-158.22
-- src (net wvalid_i): examples/prim_fifo_sync/build/sv2v/prim_fifo_sync_sv2v.v:157.8-157.16
-- no bv_decide, no native_decide, no custom axiom.


set_option autoImplicit false
set_option linter.unusedVariables false

namespace RTLLink.Spec.Gen.PrimFifoSyncSv2v

/-- Netlist-derived state: one `BitVec` per register. -/
structure GState where
  r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q : BitVec 2
  r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q : BitVec 2
  r_genblk1_gen_normal_fifo_storage : BitVec 16
  r_genblk1_gen_normal_fifo_under_rst : BitVec 1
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
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_56_eq_148 : BitVec 1 := ((bif (((((s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == ((((s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))) then 1#1 else 0#1))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_275_not_124 : BitVec 1 := (~~~((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_56_eq_148)))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_259_and_103 : BitVec 1 := ((((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_275_not_124)))) &&& ((((i.rready_i))))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_259_not_104 : BitVec 1 := (~~~((((s.r_genblk1_gen_normal_fifo_under_rst)))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_259_and_105 : BitVec 1 := ((((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_259_and_103)))) &&& ((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_259_not_104))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_52_and_143 : BitVec 1 := ((((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_259_and_105)))) &&& ((((BitVec.extractLsb' 0 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_124_add_176 : BitVec 2 := ((((((s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))) + ((((1#2))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__procmux_185 : BitVec 2 := (bif ((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_259_and_105))) == 1#1) then (((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_124_add_176))) else (((s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_54_not_145 : BitVec 1 := (~~~((((BitVec.extractLsb' 1 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__procmux_188 : BitVec 2 := (bif ((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_52_and_143))) == 1#1) then ((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_54_not_145) ++ (0#1)))) else (((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__procmux_185))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__procmux_191 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__procmux_188))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__auto_opt_expr_cc_728_replace_const_cells_219 : BitVec 1 := (~~~((((BitVec.extractLsb' 1 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_55_eq_147 : BitVec 1 := ((bif (((((s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == (((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__auto_opt_expr_cc_728_replace_const_cells_219) ++ (BitVec.extractLsb' 0 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))) then 1#1 else 0#1))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_240_not_99 : BitVec 1 := (~~~((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_55_eq_147)))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_240_not_100 : BitVec 1 := (~~~((((s.r_genblk1_gen_normal_fifo_under_rst)))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_240_and_101 : BitVec 1 := ((((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_240_not_99)))) &&& ((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_240_not_100))))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_258_and_102 : BitVec 1 := ((((((i.wvalid_i)))) &&& ((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_240_and_101))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_51_and_141 : BitVec 1 := ((((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_258_and_102)))) &&& ((((BitVec.extractLsb' 0 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_115_add_173 : BitVec 2 := ((((((s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) + ((((1#2))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__procmux_193 : BitVec 2 := (bif ((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_258_and_102))) == 1#1) then (((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_115_add_173))) else (((s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_53_not_144 : BitVec 1 := (~~~((((BitVec.extractLsb' 1 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__procmux_196 : BitVec 2 := (bif ((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_51_and_141))) == 1#1) then ((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_53_not_144) ++ (0#1)))) else (((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__procmux_193))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__procmux_199 : BitVec 2 := (bif ((((i.clr_i))) == 1#1) then (((0#2))) else (((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__procmux_196))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_mul_115 : BitVec 32 := (((((((BitVec.extractLsb' 0 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))).setWidth 32)) * ((((8#32))))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_add_116 : BitVec 32 := ((((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_mul_115)))) + ((((0#32))))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_neg_117 : BitVec 33 := ((((0#33)) - (((((0#1) ++ (w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_add_116)))))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_shift_118 : BitVec 16 := ((bif ((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_neg_117))).getLsbD 32) then (((((255#8))).setWidth 16)) <<< (8589934592 - (((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_neg_117)))).toNat)) else (((((255#8))).setWidth 16)) >>> (((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_neg_117)))).toNat)))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_not_119 : BitVec 16 := (~~~((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_shift_118)))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_and_120 : BitVec 16 := ((((((s.r_genblk1_gen_normal_fifo_storage)))) &&& ((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_not_119))))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_neg_121 : BitVec 33 := ((((0#33)) - (((((0#1) ++ (w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_add_116)))))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_shift_122 : BitVec 16 := ((bif ((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_neg_121))).getLsbD 32) then (((((i.wdata_i))).setWidth 16)) <<< (8589934592 - (((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_neg_121)))).toNat)) else (((((i.wdata_i))).setWidth 16)) >>> (((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_neg_121)))).toNat)))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_or_123 : BitVec 16 := ((((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_and_120)))) ||| ((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_shift_122))))))
  let w_procmux_178 : BitVec 16 := (bif ((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_258_and_102))) == 1#1) then (((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_265_or_123))) else (((s.r_genblk1_gen_normal_fifo_storage))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_238_not_98 : BitVec 1 := (~~~((((s.r_genblk1_gen_normal_fifo_under_rst)))))
  let w_procmux_183 : BitVec 1 := (bif ((((s.r_genblk1_gen_normal_fifo_under_rst))) == 1#1) then (((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_238_not_98))) else (((s.r_genblk1_gen_normal_fifo_under_rst))))
  {
    r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := (bif (!(((i.rst_ni) == 1#1))) then (0#2) else (((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__procmux_191))))
    r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := (bif (!(((i.rst_ni) == 1#1))) then (0#2) else (((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__procmux_199))))
    r_genblk1_gen_normal_fifo_storage := (((w_procmux_178)))
    r_genblk1_gen_normal_fifo_under_rst := (bif (!(((i.rst_ni) == 1#1))) then (1#1) else (((w_procmux_183))))
  }

def out (s : GState) (i : Input) : Output :=
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_56_eq_148 : BitVec 1 := ((bif (((((s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == ((((s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))) then 1#1 else 0#1))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_275_not_124 : BitVec 1 := (~~~((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_56_eq_148)))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__auto_opt_expr_cc_728_replace_const_cells_219 : BitVec 1 := (~~~((((BitVec.extractLsb' 1 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_55_eq_147 : BitVec 1 := ((bif (((((s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))) == (((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__auto_opt_expr_cc_728_replace_const_cells_219) ++ (BitVec.extractLsb' 0 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))) then 1#1 else 0#1))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_240_not_99 : BitVec 1 := (~~~((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_55_eq_147)))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_240_not_100 : BitVec 1 := (~~~((((s.r_genblk1_gen_normal_fifo_under_rst)))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_240_and_101 : BitVec 1 := ((((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_240_not_99)))) &&& ((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_240_not_100))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_61_eq_149 : BitVec 1 := ((bif (((((BitVec.extractLsb' 1 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))) == ((((BitVec.extractLsb' 1 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))))) then 1#1 else 0#1))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_61_sub_151 : BitVec 2 := ((((((2#2)))) - (((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_61_add_152 : BitVec 2 := ((((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_61_sub_151)))) + (((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q))))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_61_sub_150 : BitVec 2 := (((((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q)))))) - (((((0#1) ++ (BitVec.extractLsb' 0 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q))))))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_61_ternary_153 : BitVec 2 := (bif ((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_61_eq_149))) == 1#1) then (((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_61_sub_150))) else (((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_61_add_152))))
  let w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_61_ternary_154 : BitVec 2 := (bif ((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_55_eq_147))) == 1#1) then (((2#2))) else (((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_61_ternary_153))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_262_mul_106 : BitVec 32 := (((((((BitVec.extractLsb' 0 1 (s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q)))).setWidth 32)) * ((((8#32))))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_262_add_107 : BitVec 32 := ((((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_262_mul_106)))) + ((((0#32))))))
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_262_shiftx_108 : BitVec 8 := (((bif ((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_262_add_107))).getLsbD 31) then (if (4294967296 - (((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_262_add_107)))).toNat)) < 16 then ((((s.r_genblk1_gen_normal_fifo_storage)))) <<< (4294967296 - (((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_262_add_107)))).toNat)) else (0#16)) else (if (((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_262_add_107)))).toNat) < 16 then ((((s.r_genblk1_gen_normal_fifo_storage)))) >>> (((((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_262_add_107)))).toNat) else (0#16)))).setWidth 8)
  let w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_278_ternary_125 : BitVec 8 := (bif ((((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_56_eq_148))) == 1#1) then (((0#8))) else (((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_262_shiftx_108))))
  {
    depth_o := ((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_61_ternary_154))
    err_o := ((0#1))
    full_o := ((w_flatten_genblk1_gen_normal_fifo_u_fifo_cnt__examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_55_eq_147))
    rdata_o := ((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_278_ternary_125))
    rvalid_o := ((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_275_not_124))
    wready_o := ((w_examples_prim_fifo_sync_build_sv2v_prim_fifo_sync_sv2v_v_240_and_101))
  }

def init : GState :=
  {
    r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q := (0#2)
    r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q := (0#2)
    r_genblk1_gen_normal_fifo_storage := (0#16)
    r_genblk1_gen_normal_fifo_under_rst := (1#1)
  }

/-- Flattened state/output values for the independent crosscheck. -/
def probe (s : GState) (i : Input) : List Nat :=
  let s' := step s i
  let o := out s i
  [s'.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q.toNat, s'.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q.toNat, s'.r_genblk1_gen_normal_fifo_storage.toNat, s'.r_genblk1_gen_normal_fifo_under_rst.toNat, o.depth_o.toNat, o.err_o.toNat, o.full_o.toNat, o.rdata_o.toNat, o.rvalid_o.toNat, o.wready_o.toNat]

def probeInit (i : Input) : List Nat := probe init i

end RTLLink.Spec.Gen.PrimFifoSyncSv2v

namespace RTLLink.Spec.Gen.PrimFifoSyncSpecLink

theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have hlt := BitVec.isLt b
  have h : b.toNat = 0 ∨ b.toNat = 1 := by simp at hlt; omega
  rcases h with h | h
  · left; apply BitVec.eq_of_toNat_eq; simpa using h
  · right; apply BitVec.eq_of_toNat_eq; simpa using h

theorem bit2_cases (b : BitVec 2) : b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by
  have hlt := BitVec.isLt b
  have h : b.toNat = 0 ∨ b.toNat = 1 ∨ b.toNat = 2 ∨ b.toNat = 3 := by simp at hlt; omega
  rcases h with h | h | h | h
  · left; apply BitVec.eq_of_toNat_eq; simpa using h
  · right; left; apply BitVec.eq_of_toNat_eq; simpa using h
  · right; right; left; apply BitVec.eq_of_toNat_eq; simpa using h
  · right; right; right; apply BitVec.eq_of_toNat_eq; simpa using h

theorem fin2_cases (k : Fin 2) : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ := by
  rcases k with ⟨n, hn⟩
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with h | h
  · left; subst h; rfl
  · right; subst h; rfl

@[simp] theorem bit1_and_one (x : BitVec 1) : x &&& 1#1 = x := by
  rcases bit1_cases x with h | h <;> subst h <;> decide

@[simp] theorem zeroExt8 (w : BitVec 8) : w.setWidth 16 = 0#8 ++ w := by
  apply BitVec.eq_of_toNat_eq
  have hw := BitVec.isLt w
  simp [BitVec.toNat_setWidth, BitVec.toNat_append, Nat.shiftLeft_eq]
  omega

@[simp] theorem shl8_8 (w : BitVec 8) : (w.setWidth 16) <<< 8 = w ++ 0#8 := by
  apply BitVec.eq_of_toNat_eq
  have hw := BitVec.isLt w
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_append,
    Nat.shiftLeft_eq]
  omega

@[simp] theorem shl8_zeroExt (w : BitVec 8) :
    ((0#8 ++ w) <<< 8) = w ++ 0#8 := by
  rw [← zeroExt8 w, shl8_8]

@[simp] theorem extract_0_8_append (x y : BitVec 8) :
    BitVec.extractLsb' 0 8 (x ++ y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  rw [BitVec.getLsbD_append]
  simp [hi, BitVec.getLsbD_eq_getElem]

@[simp] theorem extract_8_8_append (x y : BitVec 8) :
    BitVec.extractLsb' 8 8 (x ++ y) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  rw [BitVec.getLsbD_append]
  have hnot : ¬ (8 + i < 8) := by omega
  simp [hnot, Nat.add_sub_cancel_left, hi]

@[simp] theorem extract_0_8_ite {c : Prop} [Decidable c] (a b : BitVec 16) :
    BitVec.extractLsb' 0 8 (if c then a else b) =
    (if c then BitVec.extractLsb' 0 8 a else BitVec.extractLsb' 0 8 b) := by
  by_cases h : c <;> simp [h]

@[simp] theorem extract_8_8_ite {c : Prop} [Decidable c] (a b : BitVec 16) :
    BitVec.extractLsb' 8 8 (if c then a else b) =
    (if c then BitVec.extractLsb' 8 8 a else BitVec.extractLsb' 8 8 b) := by
  by_cases h : c <;> simp [h]

@[simp] theorem extract_0_8_and (x y : BitVec 16) :
    BitVec.extractLsb' 0 8 (x &&& y) =
      BitVec.extractLsb' 0 8 x &&& BitVec.extractLsb' 0 8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi]

@[simp] theorem extract_8_8_and (x y : BitVec 16) :
    BitVec.extractLsb' 8 8 (x &&& y) =
      BitVec.extractLsb' 8 8 x &&& BitVec.extractLsb' 8 8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi]

@[simp] theorem extract_0_8_or (x y : BitVec 16) :
    BitVec.extractLsb' 0 8 (x ||| y) =
      BitVec.extractLsb' 0 8 x ||| BitVec.extractLsb' 0 8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hi]

@[simp] theorem extract_8_8_or (x y : BitVec 16) :
    BitVec.extractLsb' 8 8 (x ||| y) =
      BitVec.extractLsb' 8 8 x ||| BitVec.extractLsb' 8 8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hi]

@[simp] theorem extract_0_8_zero : BitVec.extractLsb' 0 8 (0#16) = 0#8 := by decide
@[simp] theorem extract_8_8_zero : BitVec.extractLsb' 8 8 (0#16) = 0#8 := by decide
@[simp] theorem extract_0_8_ff00 : BitVec.extractLsb' 0 8 0xFF00#16 = 0#8 := by decide
@[simp] theorem extract_8_8_ff00 : BitVec.extractLsb' 8 8 0xFF00#16 = 0xFF#8 := by decide
@[simp] theorem extract_0_8_00ff : BitVec.extractLsb' 0 8 0x00FF#16 = 0xFF#8 := by decide
@[simp] theorem extract_8_8_00ff : BitVec.extractLsb' 8 8 0x00FF#16 = 0#8 := by decide

@[simp] theorem bv_and_ff8 (x : BitVec 8) : x &&& 255#8 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  have hff : (255#8).getLsbD i = true := by
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hff]
  simp

@[simp] theorem bv_and_zero8 (x : BitVec 8) : x &&& 0#8 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_and, BitVec.getLsbD_eq_getElem]

@[simp] theorem bv_or_zero8 (x : BitVec 8) : x ||| 0#8 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_or, BitVec.getLsbD_eq_getElem]

@[simp] theorem extract_0_8_ushr8 (x : BitVec 16) :
    BitVec.extractLsb' 0 8 (x >>> 8) = BitVec.extractLsb' 8 8 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hi]

theorem setWidth8_ushr8 (x : BitVec 16) :
    BitVec.setWidth 8 (x >>> 8) = BitVec.extractLsb' 8 8 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi]

theorem setWidth8_eq_extract0 (x : BitVec 16) :
    BitVec.setWidth 8 x = BitVec.extractLsb' 0 8 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi]

/-! ## Adapted `PrimFifoD2` mirror: invariant, spec step and output -/

theorem d2_inv_post : primFifoInv d2Post := by
  simp [primFifoInv, d2Post]

theorem d2_inv_step (s : D2State) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) : primFifoInv (d2Step s true i) := by
  obtain ⟨hw, hr, hu, hm⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  obtain ⟨hunder, hcase⟩ := h
  rcases bit2_cases hw with hw0 | hw1 | hw2 | hw3 <;>
  rcases bit2_cases hr with hr0 | hr1 | hr2 | hr3 <;>
  cases hu <;> cases iv <;> cases ory <;>
  simp_all [primFifoInv, d2Step, d2Post]

theorem d2_one_step (s : D2State) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    toRtl (d2Step s true i) = rtlFifoStep 1 (toRtl s) i := by
  obtain ⟨hw, hr, hu, hm⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  obtain ⟨hunder, hcase⟩ := h
  rcases bit2_cases hw with hw0 | hw1 | hw2 | hw3 <;>
  rcases bit2_cases hr with hr0 | hr1 | hr2 | hr3 <;>
  cases hu <;> cases iv <;> cases ory <;>
  simp_all [primFifoInv, d2Step, toRtl, rtlFifoStep, rtlFifoPush, rtlFifoPop,
    rtlFifoWrap, fifoDepth, upd]
  all_goals try (funext k; rcases fin2_cases k with hk | hk <;> subst hk <;> simp [upd])

theorem d2_out (s : D2State) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    d2Out s = rtlFifoOut 1 (toRtl s) i := by
  obtain ⟨hw, hr, hu, hm⟩ := s
  obtain ⟨hunder, hcase⟩ := h
  rcases bit2_cases hw with hw0 | hw1 | hw2 | hw3 <;>
  rcases bit2_cases hr with hr0 | hr1 | hr2 | hr3 <;>
  cases hu <;>
  simp_all [primFifoInv, d2Out, toRtl, rtlFifoOut, fifoDepth]

/-- Trajectory of the adapted model from the post-warm-up state. -/
def d2Run (inp : Nat → FifoInput (BitVec 8)) : Nat → D2State
  | 0 => d2Post
  | t + 1 => d2Step (d2Run inp t) true (inp t)

theorem d2Run_inv (inp : Nat → FifoInput (BitVec 8)) :
    ∀ t : Nat, primFifoInv (d2Run inp t)
  | 0 => d2_inv_post
  | t + 1 => d2_inv_step _ _ (d2Run_inv inp t)
/-! ## 53-cell slang image B (`PrimFifoSync`) -/

abbrev BSt := RTLLink.Spec.Gen.PrimFifoSync.GState
abbrev BIn := RTLLink.Spec.Gen.PrimFifoSync.Input
abbrev BOut := RTLLink.Spec.Gen.PrimFifoSync.Output

def decodeB (s : BSt) : D2State :=
  { wptr := s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q
    rptr := s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q
    underRst := (s.r_gen_normal_fifo_under_rst == 1#1)
    mem := fun k => if k = ⟨0, by decide⟩ then
        s.r__driver_gen_normal_fifo_storage_0
      else s.r__driver_gen_normal_fifo_storage_1 }

def mapInputB (i : BIn) : FifoInput (BitVec 8) :=
  { inValid := (i.wvalid_i == 1#1)
    inData := i.wdata_i
    outReady := (i.rready_i == 1#1) }

def mapOutputB (o : BOut) : FifoOutput (BitVec 8) :=
  { outValid := (o.rvalid_o == 1#1)
    outData := if o.rvalid_o == 1#1 then some o.rdata_o else none
    inReady := (o.wready_o == 1#1) }

def syncInvB (s : BSt) : Prop :=
  primFifoInv (decodeB s)

theorem primfifo_spec_step_B (s : BSt) (i : BIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvB s) :
    decodeB (RTLLink.Spec.Gen.PrimFifoSync.step s i) =
      d2Step (decodeB s) true (mapInputB i) := by
  obtain ⟨h0, h1, hrp, hwp, hur⟩ := s
  obtain ⟨icl, iclk, irr, irst, iwd, iwv⟩ := i
  simp only [syncInvB, primFifoInv, decodeB] at hinv
  obtain ⟨hunder, hcase⟩ := hinv
  simp only at hunder hclr hrst
  rcases bit2_cases hwp with hwp0 | hwp1 | hwp2 | hwp3 <;>
  rcases bit2_cases hrp with hrp0 | hrp1 | hrp2 | hrp3 <;>
  rcases bit1_cases hur with hur0 | hur1 <;>
  rcases bit1_cases iwv with iwv0 | iwv1 <;>
  rcases bit1_cases irr with irr0 | irr1 <;>
  subst iclk <;> subst irst <;> subst_vars
  all_goals
    simp_all [RTLLink.Spec.Gen.PrimFifoSync.step, d2Step, decodeB, mapInputB, upd,
      bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8]
  all_goals try (funext k; rcases fin2_cases k with hk | hk <;> subst hk <;> simp [upd])

theorem primfifo_spec_out_B (s : BSt) (i : BIn) (hinv : syncInvB s) :
    mapOutputB (RTLLink.Spec.Gen.PrimFifoSync.out s i) = d2Out (decodeB s) := by
  obtain ⟨h0, h1, hrp, hwp, hur⟩ := s
  simp only [syncInvB, primFifoInv, decodeB] at hinv
  obtain ⟨hunder, hcase⟩ := hinv
  rcases bit2_cases hwp with hwp0 | hwp1 | hwp2 | hwp3 <;>
  rcases bit2_cases hrp with hrp0 | hrp1 | hrp2 | hrp3 <;>
  rcases bit1_cases hur with hur0 | hur1 <;>
  subst_vars
  all_goals
    simp_all [RTLLink.Spec.Gen.PrimFifoSync.out, d2Out, decodeB, mapOutputB,
      bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8]

theorem primfifo_spec_inv_step_B (s : BSt) (i : BIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvB s) :
    syncInvB (RTLLink.Spec.Gen.PrimFifoSync.step s i) := by
  rw [syncInvB, primfifo_spec_step_B s i hclr hrst hinv]
  exact d2_inv_step (decodeB s) (mapInputB i) hinv

theorem primfifo_one_step_transfer_B (s : BSt) (i : BIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvB s) :
    toRtl (decodeB (RTLLink.Spec.Gen.PrimFifoSync.step s i)) =
      rtlFifoStep 1 (toRtl (decodeB s)) (mapInputB i) := by
  rw [primfifo_spec_step_B s i hclr hrst hinv]
  exact d2_one_step (decodeB s) (mapInputB i) hinv

theorem primfifo_out_transfer_B (s : BSt) (i : BIn) (hinv : syncInvB s) :
    mapOutputB (RTLLink.Spec.Gen.PrimFifoSync.out s i) =
      rtlFifoOut 1 (toRtl (decodeB s)) (mapInputB i) := by
  rw [primfifo_spec_out_B s i hinv]
  exact d2_out (decodeB s) (mapInputB i) hinv

theorem primfifo_spec_init_B :
    decodeB (RTLLink.Spec.Gen.PrimFifoSync.init : BSt) = d2Post := by
  simp only [decodeB, d2Post, RTLLink.Spec.Gen.PrimFifoSync.init]
  congr 1
  funext k
  rcases fin2_cases k with hk | hk <;> subst hk <;> rfl

def bRun (inp : Nat → BIn) : Nat → BSt
  | 0 => RTLLink.Spec.Gen.PrimFifoSync.init
  | t + 1 => RTLLink.Spec.Gen.PrimFifoSync.step (bRun inp t) (inp t)

theorem primfifo_spec_run_B (inp : Nat → BIn)
    (hvalid : ∀ t : Nat, (inp t).clr_i = 0#1 ∧ (inp t).rst_ni = 1#1) :
    ∀ t : Nat,
      decodeB (bRun inp t) = d2Run (fun t => mapInputB (inp t)) t
  | 0 => primfifo_spec_init_B
  | t + 1 => by
      have hdec := primfifo_spec_run_B inp hvalid t
      have hinv : syncInvB (bRun inp t) := by
        rw [syncInvB, hdec]
        exact d2Run_inv (fun t => mapInputB (inp t)) t
      calc
        decodeB (RTLLink.Spec.Gen.PrimFifoSync.step (bRun inp t) (inp t))
            = d2Step (decodeB (bRun inp t)) true (mapInputB (inp t)) :=
                primfifo_spec_step_B _ _ (hvalid t).1 (hvalid t).2 hinv
        _ = d2Step (d2Run (fun t => mapInputB (inp t)) t) true (mapInputB (inp t)) := by
              rw [hdec]

theorem primfifo_spec_eval_B (inp : Nat → BIn)
    (hvalid : ∀ t : Nat, (inp t).clr_i = 0#1 ∧ (inp t).rst_ni = 1#1)
    (t : Nat) :
    mapOutputB (RTLLink.Spec.Gen.PrimFifoSync.out (bRun inp t) (inp t)) =
      rtlFifoOut 1 (toRtl (d2Run (fun t => mapInputB (inp t)) t))
        (mapInputB (inp t)) := by
  have hdec := primfifo_spec_run_B inp hvalid t
  have hinv : syncInvB (bRun inp t) := by
    rw [syncInvB, hdec]
    exact d2Run_inv (fun t => mapInputB (inp t)) t
  rw [primfifo_out_transfer_B _ _ hinv, hdec]

/-! ## 47-cell slang image A (`PrimFifoSyncIndep`) -/

abbrev ASt := RTLLink.Spec.Gen.PrimFifoSyncIndep.GState
abbrev AIn := RTLLink.Spec.Gen.PrimFifoSyncIndep.Input
abbrev AOut := RTLLink.Spec.Gen.PrimFifoSyncIndep.Output

def decodeA (s : ASt) : D2State :=
  { wptr := s.r_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q
    rptr := s.r_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q
    underRst := (s.r_gen_normal_fifo_under_rst == 1#1)
    mem := fun k => if k = ⟨0, by decide⟩ then
        s.r__driver_gen_normal_fifo_storage_0
      else s.r__driver_gen_normal_fifo_storage_1 }

def mapInputA (i : AIn) : FifoInput (BitVec 8) :=
  { inValid := (i.wvalid_i == 1#1)
    inData := i.wdata_i
    outReady := (i.rready_i == 1#1) }

def mapOutputA (o : AOut) : FifoOutput (BitVec 8) :=
  { outValid := (o.rvalid_o == 1#1)
    outData := if o.rvalid_o == 1#1 then some o.rdata_o else none
    inReady := (o.wready_o == 1#1) }

def syncInvA (s : ASt) : Prop :=
  primFifoInv (decodeA s)

theorem primfifo_spec_step_A (s : ASt) (i : AIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvA s) :
    decodeA (RTLLink.Spec.Gen.PrimFifoSyncIndep.step s i) =
      d2Step (decodeA s) true (mapInputA i) := by
  obtain ⟨h0, h1, hrp, hwp, hur⟩ := s
  obtain ⟨icl, iclk, irr, irst, iwd, iwv⟩ := i
  simp only [syncInvA, primFifoInv, decodeA] at hinv
  obtain ⟨hunder, hcase⟩ := hinv
  simp only at hunder hclr hrst
  rcases bit2_cases hwp with hwp0 | hwp1 | hwp2 | hwp3 <;>
  rcases bit2_cases hrp with hrp0 | hrp1 | hrp2 | hrp3 <;>
  rcases bit1_cases hur with hur0 | hur1 <;>
  rcases bit1_cases iwv with iwv0 | iwv1 <;>
  rcases bit1_cases irr with irr0 | irr1 <;>
  subst iclk <;> subst irst <;> subst_vars
  all_goals
    simp_all [RTLLink.Spec.Gen.PrimFifoSyncIndep.step, d2Step, decodeA, mapInputA, upd,
      bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8]
  all_goals try (funext k; rcases fin2_cases k with hk | hk <;> subst hk <;> simp [upd])

theorem primfifo_spec_out_A (s : ASt) (i : AIn) (hinv : syncInvA s) :
    mapOutputA (RTLLink.Spec.Gen.PrimFifoSyncIndep.out s i) = d2Out (decodeA s) := by
  obtain ⟨h0, h1, hrp, hwp, hur⟩ := s
  simp only [syncInvA, primFifoInv, decodeA] at hinv
  obtain ⟨hunder, hcase⟩ := hinv
  rcases bit2_cases hwp with hwp0 | hwp1 | hwp2 | hwp3 <;>
  rcases bit2_cases hrp with hrp0 | hrp1 | hrp2 | hrp3 <;>
  rcases bit1_cases hur with hur0 | hur1 <;>
  subst_vars
  all_goals
    simp_all [RTLLink.Spec.Gen.PrimFifoSyncIndep.out, d2Out, decodeA, mapOutputA,
      bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8]

theorem primfifo_spec_inv_step_A (s : ASt) (i : AIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvA s) :
    syncInvA (RTLLink.Spec.Gen.PrimFifoSyncIndep.step s i) := by
  rw [syncInvA, primfifo_spec_step_A s i hclr hrst hinv]
  exact d2_inv_step (decodeA s) (mapInputA i) hinv

theorem primfifo_one_step_transfer_A (s : ASt) (i : AIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvA s) :
    toRtl (decodeA (RTLLink.Spec.Gen.PrimFifoSyncIndep.step s i)) =
      rtlFifoStep 1 (toRtl (decodeA s)) (mapInputA i) := by
  rw [primfifo_spec_step_A s i hclr hrst hinv]
  exact d2_one_step (decodeA s) (mapInputA i) hinv

theorem primfifo_out_transfer_A (s : ASt) (i : AIn) (hinv : syncInvA s) :
    mapOutputA (RTLLink.Spec.Gen.PrimFifoSyncIndep.out s i) =
      rtlFifoOut 1 (toRtl (decodeA s)) (mapInputA i) := by
  rw [primfifo_spec_out_A s i hinv]
  exact d2_out (decodeA s) (mapInputA i) hinv

theorem primfifo_spec_init_A :
    decodeA (RTLLink.Spec.Gen.PrimFifoSyncIndep.init : ASt) = d2Post := by
  simp only [decodeA, d2Post, RTLLink.Spec.Gen.PrimFifoSyncIndep.init]
  congr 1
  funext k
  rcases fin2_cases k with hk | hk <;> subst hk <;> rfl

def aRun (inp : Nat → AIn) : Nat → ASt
  | 0 => RTLLink.Spec.Gen.PrimFifoSyncIndep.init
  | t + 1 => RTLLink.Spec.Gen.PrimFifoSyncIndep.step (aRun inp t) (inp t)

theorem primfifo_spec_run_A (inp : Nat → AIn)
    (hvalid : ∀ t : Nat, (inp t).clr_i = 0#1 ∧ (inp t).rst_ni = 1#1) :
    ∀ t : Nat,
      decodeA (aRun inp t) = d2Run (fun t => mapInputA (inp t)) t
  | 0 => primfifo_spec_init_A
  | t + 1 => by
      have hdec := primfifo_spec_run_A inp hvalid t
      have hinv : syncInvA (aRun inp t) := by
        rw [syncInvA, hdec]
        exact d2Run_inv (fun t => mapInputA (inp t)) t
      calc
        decodeA (RTLLink.Spec.Gen.PrimFifoSyncIndep.step (aRun inp t) (inp t))
            = d2Step (decodeA (aRun inp t)) true (mapInputA (inp t)) :=
                primfifo_spec_step_A _ _ (hvalid t).1 (hvalid t).2 hinv
        _ = d2Step (d2Run (fun t => mapInputA (inp t)) t) true (mapInputA (inp t)) := by
              rw [hdec]

theorem primfifo_spec_eval_A (inp : Nat → AIn)
    (hvalid : ∀ t : Nat, (inp t).clr_i = 0#1 ∧ (inp t).rst_ni = 1#1)
    (t : Nat) :
    mapOutputA (RTLLink.Spec.Gen.PrimFifoSyncIndep.out (aRun inp t) (inp t)) =
      rtlFifoOut 1 (toRtl (d2Run (fun t => mapInputA (inp t)) t))
        (mapInputA (inp t)) := by
  have hdec := primfifo_spec_run_A inp hvalid t
  have hinv : syncInvA (aRun inp t) := by
    rw [syncInvA, hdec]
    exact d2Run_inv (fun t => mapInputA (inp t)) t
  rw [primfifo_out_transfer_A _ _ hinv, hdec]

/-! ## 49-cell sv2v image C (`PrimFifoSyncSv2v`) -/

abbrev CSt := RTLLink.Spec.Gen.PrimFifoSyncSv2v.GState
abbrev CIn := RTLLink.Spec.Gen.PrimFifoSyncSv2v.Input
abbrev COut := RTLLink.Spec.Gen.PrimFifoSyncSv2v.Output

def decodeC (s : CSt) : D2State :=
  { wptr := s.r_genblk1_gen_normal_fifo_u_fifo_cnt_wptr_wrap_cnt_q
    rptr := s.r_genblk1_gen_normal_fifo_u_fifo_cnt_rptr_wrap_cnt_q
    underRst := (s.r_genblk1_gen_normal_fifo_under_rst == 1#1)
    mem := fun k => if k = ⟨0, by decide⟩ then
        BitVec.extractLsb' 0 8 s.r_genblk1_gen_normal_fifo_storage
      else BitVec.extractLsb' 8 8 s.r_genblk1_gen_normal_fifo_storage }

def mapInputC (i : CIn) : FifoInput (BitVec 8) :=
  { inValid := (i.wvalid_i == 1#1)
    inData := i.wdata_i
    outReady := (i.rready_i == 1#1) }

def mapOutputC (o : COut) : FifoOutput (BitVec 8) :=
  { outValid := (o.rvalid_o == 1#1)
    outData := if o.rvalid_o == 1#1 then some o.rdata_o else none
    inReady := (o.wready_o == 1#1) }

def syncInvC (s : CSt) : Prop :=
  primFifoInv (decodeC s)

theorem primfifo_spec_step_C (s : CSt) (i : CIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvC s) :
    decodeC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step s i) =
      d2Step (decodeC s) true (mapInputC i) := by
  obtain ⟨hrp, hwp, hst, hur⟩ := s
  obtain ⟨icl, iclk, irr, irst, iwd, iwv⟩ := i
  simp only [syncInvC, primFifoInv, decodeC] at hinv
  obtain ⟨hunder, hcase⟩ := hinv
  simp only at hunder hclr hrst
  rcases bit2_cases hwp with hwp0 | hwp1 | hwp2 | hwp3 <;>
  rcases bit2_cases hrp with hrp0 | hrp1 | hrp2 | hrp3 <;>
  rcases bit1_cases hur with hur0 | hur1 <;>
  rcases bit1_cases iwv with iwv0 | iwv1 <;>
  rcases bit1_cases irr with irr0 | irr1 <;>
  subst iclk <;> subst irst <;> subst_vars
  all_goals
    simp_all [RTLLink.Spec.Gen.PrimFifoSyncSv2v.step, d2Step, decodeC, mapInputC, upd,
      bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8,
      extract_0_8_ushr8, setWidth8_ushr8, setWidth8_eq_extract0]
  all_goals try (funext k; rcases fin2_cases k with hk | hk <;> subst hk <;> simp [upd])

theorem primfifo_spec_out_C (s : CSt) (i : CIn) (hinv : syncInvC s) :
    mapOutputC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.out s i) = d2Out (decodeC s) := by
  obtain ⟨hrp, hwp, hst, hur⟩ := s
  simp only [syncInvC, primFifoInv, decodeC] at hinv
  obtain ⟨hunder, hcase⟩ := hinv
  rcases bit2_cases hwp with hwp0 | hwp1 | hwp2 | hwp3 <;>
  rcases bit2_cases hrp with hrp0 | hrp1 | hrp2 | hrp3 <;>
  rcases bit1_cases hur with hur0 | hur1 <;>
  subst_vars
  all_goals
    simp_all [RTLLink.Spec.Gen.PrimFifoSyncSv2v.out, d2Out, decodeC, mapOutputC,
      bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8,
      extract_0_8_ushr8, setWidth8_ushr8, setWidth8_eq_extract0]

theorem primfifo_spec_inv_step_C (s : CSt) (i : CIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvC s) :
    syncInvC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step s i) := by
  rw [syncInvC, primfifo_spec_step_C s i hclr hrst hinv]
  exact d2_inv_step (decodeC s) (mapInputC i) hinv

theorem primfifo_one_step_transfer_C (s : CSt) (i : CIn)
    (hclr : i.clr_i = 0#1) (hrst : i.rst_ni = 1#1) (hinv : syncInvC s) :
    toRtl (decodeC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step s i)) =
      rtlFifoStep 1 (toRtl (decodeC s)) (mapInputC i) := by
  rw [primfifo_spec_step_C s i hclr hrst hinv]
  exact d2_one_step (decodeC s) (mapInputC i) hinv

theorem primfifo_out_transfer_C (s : CSt) (i : CIn) (hinv : syncInvC s) :
    mapOutputC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.out s i) =
      rtlFifoOut 1 (toRtl (decodeC s)) (mapInputC i) := by
  rw [primfifo_spec_out_C s i hinv]
  exact d2_out (decodeC s) (mapInputC i) hinv

theorem primfifo_spec_init_C (i : CIn) (hrst : i.rst_ni = 1#1) :
    decodeC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step
      (RTLLink.Spec.Gen.PrimFifoSyncSv2v.init : CSt) i) = d2Post := by
  obtain ⟨icl, iclk, irr, irst, iwd, iwv⟩ := i
  simp only at hrst
  subst irst
  rcases bit1_cases iclk with iclk0 | iclk1 <;>
  rcases bit1_cases iwv with iwv0 | iwv1 <;>
  rcases bit1_cases irr with irr0 | irr1 <;>
  subst_vars
  all_goals
    apply d2State_ext <;>
    simp_all [RTLLink.Spec.Gen.PrimFifoSyncSv2v.step,
      RTLLink.Spec.Gen.PrimFifoSyncSv2v.init, decodeC, d2Post,
      upd, bit1_and_one, zeroExt8, shl8_8, shl8_zeroExt,
      extract_0_8_append, extract_8_8_append, extract_0_8_and, extract_8_8_and,
      extract_0_8_or, extract_8_8_or, extract_0_8_zero, extract_8_8_zero,
      extract_0_8_ff00, extract_8_8_ff00, extract_0_8_00ff, extract_8_8_00ff,
      extract_0_8_ite, extract_8_8_ite, bv_and_ff8, bv_and_zero8, bv_or_zero8,
      extract_0_8_ushr8, setWidth8_ushr8, setWidth8_eq_extract0]
  all_goals try (funext k; rcases fin2_cases k with hk | hk <;> subst hk <;> simp)

/-- Run of sv2v image C after one reset-deasserted warm-up cycle. -/
def cRun (inp : Nat → CIn) : Nat → CSt
  | 0 => RTLLink.Spec.Gen.PrimFifoSyncSv2v.init
  | t + 1 => RTLLink.Spec.Gen.PrimFifoSyncSv2v.step (cRun inp t) (inp t)

theorem primfifo_spec_run_C (inp : Nat → CIn)
    (hvalid : ∀ t : Nat, (inp t).clr_i = 0#1 ∧ (inp t).rst_ni = 1#1) :
    ∀ t : Nat,
      decodeC (cRun inp (t + 1)) =
        d2Run (fun t => mapInputC (inp (t + 1))) t
  | 0 => by
      show decodeC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step
        (RTLLink.Spec.Gen.PrimFifoSyncSv2v.init) (inp 0)) = d2Post
      exact primfifo_spec_init_C (inp 0) (hvalid 0).2
  | t + 1 => by
      have hdec := primfifo_spec_run_C inp hvalid t
      have hstep : decodeC (cRun inp (t + 2)) =
          d2Step (decodeC (cRun inp (t + 1))) true (mapInputC (inp (t + 1))) := by
        have hv := hvalid (t + 1)
        exact primfifo_spec_step_C _ _ hv.1 hv.2 (by
          rw [syncInvC, hdec]
          exact d2Run_inv (fun t => mapInputC (inp (t + 1))) t)
      change decodeC (cRun inp (t + 2)) =
        d2Step (d2Run (fun t => mapInputC (inp (t + 1))) t)
          true (mapInputC (inp (t + 1)))
      rw [hstep, hdec]

theorem primfifo_spec_eval_C (inp : Nat → CIn)
    (hvalid : ∀ t : Nat, (inp t).clr_i = 0#1 ∧ (inp t).rst_ni = 1#1)
    (t : Nat) :
    mapOutputC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.out
        (cRun inp (t + 1)) (inp (t + 1))) =
      rtlFifoOut 1 (toRtl (d2Run (fun t => mapInputC (inp (t + 1))) t))
        (mapInputC (inp (t + 1))) := by
  have hdec := primfifo_spec_run_C inp hvalid t
  have hinv : syncInvC (cRun inp (t + 1)) := by
    rw [syncInvC, hdec]
    exact d2Run_inv (fun t => mapInputC (inp (t + 1))) t
  rw [primfifo_out_transfer_C _ _ hinv, hdec]

/-! ## Generic refinement instances (SpecTransfer applied to the connections) -/

def d2System : RTLLink.Spec.SpecTransfer.System D2State
    (FifoInput (BitVec 8)) (FifoOutput (BitVec 8)) where
  init := d2Post
  step := fun s i => d2Step s true i
  out := fun s _ => d2Out s

abbrev BValidIn := { i : BIn // i.clr_i = 0#1 ∧ i.rst_ni = 1#1 }

def bSystem : RTLLink.Spec.SpecTransfer.System BSt BValidIn (FifoOutput (BitVec 8)) where
  init := RTLLink.Spec.Gen.PrimFifoSync.init
  step := fun s i => RTLLink.Spec.Gen.PrimFifoSync.step s i.val
  out := fun s i => mapOutputB (RTLLink.Spec.Gen.PrimFifoSync.out s i.val)

theorem primfifo_refinement_B :
    RTLLink.Spec.SpecTransfer.Refinement bSystem d2System
      (fun sx sd => decodeB sx = sd ∧ syncInvB sx)
      (fun i => mapInputB i.val) id where
  init := by
    constructor
    · exact primfifo_spec_init_B
    · change primFifoInv (decodeB RTLLink.Spec.Gen.PrimFifoSync.init)
      rw [primfifo_spec_init_B]; exact d2_inv_post
  step := by
    intro a b i h
    obtain ⟨hdec, hinv⟩ := h
    constructor
    · change decodeB (RTLLink.Spec.Gen.PrimFifoSync.step a i.val) =
        d2Step b true (mapInputB i.val)
      rw [primfifo_spec_step_B a i.val i.property.1 i.property.2 hinv, hdec]
    · exact primfifo_spec_inv_step_B a i.val i.property.1 i.property.2 hinv
  out := by
    intro a b i h
    obtain ⟨hdec, hinv⟩ := h
    show mapOutputB (RTLLink.Spec.Gen.PrimFifoSync.out a i.val) = d2Out b
    rw [← hdec]
    exact primfifo_spec_out_B a i.val hinv

abbrev AValidIn := { i : AIn // i.clr_i = 0#1 ∧ i.rst_ni = 1#1 }

def aSystem : RTLLink.Spec.SpecTransfer.System ASt AValidIn (FifoOutput (BitVec 8)) where
  init := RTLLink.Spec.Gen.PrimFifoSyncIndep.init
  step := fun s i => RTLLink.Spec.Gen.PrimFifoSyncIndep.step s i.val
  out := fun s i => mapOutputA (RTLLink.Spec.Gen.PrimFifoSyncIndep.out s i.val)

theorem primfifo_refinement_A :
    RTLLink.Spec.SpecTransfer.Refinement aSystem d2System
      (fun sx sd => decodeA sx = sd ∧ syncInvA sx)
      (fun i => mapInputA i.val) id where
  init := by
    constructor
    · exact primfifo_spec_init_A
    · change primFifoInv (decodeA RTLLink.Spec.Gen.PrimFifoSyncIndep.init)
      rw [primfifo_spec_init_A]; exact d2_inv_post
  step := by
    intro a b i h
    obtain ⟨hdec, hinv⟩ := h
    constructor
    · change decodeA (RTLLink.Spec.Gen.PrimFifoSyncIndep.step a i.val) =
        d2Step b true (mapInputA i.val)
      rw [primfifo_spec_step_A a i.val i.property.1 i.property.2 hinv, hdec]
    · exact primfifo_spec_inv_step_A a i.val i.property.1 i.property.2 hinv
  out := by
    intro a b i h
    obtain ⟨hdec, hinv⟩ := h
    show mapOutputA (RTLLink.Spec.Gen.PrimFifoSyncIndep.out a i.val) = d2Out b
    rw [← hdec]
    exact primfifo_spec_out_A a i.val hinv

abbrev CValidIn := { i : CIn // i.clr_i = 0#1 ∧ i.rst_ni = 1#1 }

def cWarmupInput : CIn :=
  { clk_i := 0#1, clr_i := 0#1, rready_i := 0#1, rst_ni := 1#1,
    wdata_i := 0#8, wvalid_i := 0#1 }

def cSystem : RTLLink.Spec.SpecTransfer.System CSt CValidIn (FifoOutput (BitVec 8)) where
  init := RTLLink.Spec.Gen.PrimFifoSyncSv2v.step
    RTLLink.Spec.Gen.PrimFifoSyncSv2v.init cWarmupInput
  step := fun s i => RTLLink.Spec.Gen.PrimFifoSyncSv2v.step s i.val
  out := fun s i => mapOutputC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.out s i.val)

theorem primfifo_refinement_C :
    RTLLink.Spec.SpecTransfer.Refinement cSystem d2System
      (fun sx sd => decodeC sx = sd ∧ syncInvC sx)
      (fun i => mapInputC i.val) id where
  init := by
    constructor
    · exact primfifo_spec_init_C cWarmupInput rfl
    · change primFifoInv (decodeC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step
        RTLLink.Spec.Gen.PrimFifoSyncSv2v.init cWarmupInput))
      rw [primfifo_spec_init_C cWarmupInput rfl]; exact d2_inv_post
  step := by
    intro a b i h
    obtain ⟨hdec, hinv⟩ := h
    constructor
    · change decodeC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.step a i.val) =
        d2Step b true (mapInputC i.val)
      rw [primfifo_spec_step_C a i.val i.property.1 i.property.2 hinv, hdec]
    · exact primfifo_spec_inv_step_C a i.val i.property.1 i.property.2 hinv
  out := by
    intro a b i h
    obtain ⟨hdec, hinv⟩ := h
    show mapOutputC (RTLLink.Spec.Gen.PrimFifoSyncSv2v.out a i.val) = d2Out b
    rw [← hdec]
    exact primfifo_spec_out_C a i.val hinv

/-! ## Measured `#print axioms` (all in [propext, Classical.choice, Quot.sound]) -/

#print axioms RTLLink.Spec.SpecTransfer.Refinement.run
#print axioms RTLLink.Spec.SpecTransfer.Refinement.property_transfer
#print axioms RTLLink.Spec.SpecTransfer.Refinement.invariant_transfer
#print axioms RTLLink.Spec.SpecTransfer.Refinement.eval_transfer
#print axioms d2_inv_post
#print axioms d2_inv_step
#print axioms d2_one_step
#print axioms d2_out
#print axioms d2Run_inv
#print axioms primfifo_spec_step_B
#print axioms primfifo_spec_out_B
#print axioms primfifo_spec_inv_step_B
#print axioms primfifo_one_step_transfer_B
#print axioms primfifo_out_transfer_B
#print axioms primfifo_spec_init_B
#print axioms primfifo_spec_run_B
#print axioms primfifo_spec_eval_B
#print axioms primfifo_spec_step_A
#print axioms primfifo_spec_out_A
#print axioms primfifo_spec_inv_step_A
#print axioms primfifo_one_step_transfer_A
#print axioms primfifo_out_transfer_A
#print axioms primfifo_spec_init_A
#print axioms primfifo_spec_run_A
#print axioms primfifo_spec_eval_A
#print axioms primfifo_spec_step_C
#print axioms primfifo_spec_out_C
#print axioms primfifo_spec_inv_step_C
#print axioms primfifo_one_step_transfer_C
#print axioms primfifo_out_transfer_C
#print axioms primfifo_spec_init_C
#print axioms primfifo_spec_run_C
#print axioms primfifo_spec_eval_C
#print axioms primfifo_refinement_B
#print axioms primfifo_refinement_A
#print axioms primfifo_refinement_C

end RTLLink.Spec.Gen.PrimFifoSyncSpecLink
