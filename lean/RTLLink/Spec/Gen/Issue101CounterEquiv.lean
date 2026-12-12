import RTLLink.Spec.Gen.CounterYosys
import RTLLink.Spec.Gen.CounterSlang

/-!
  issue #101: `Gen_slang.step ~ Gen_yosys.step` for one unmodified SV block.

  The two input images are independent Yosys JSON images of the *same*
  `examples/issue101_counter/rtl/counter.sv`: image A was produced by yosys'
  `read_verilog -sv` frontend, image B by the yosys-slang `read_slang`
  plugin.  Both were lowered by the generic emitter, without hand edits, into
  `CounterYosys` and `CounterSlang` respectively.  This file compares the
  observable boundary only (init / step / out); it does not claim that Yosys,
  yosys-slang, the emitter or the SV semantics are correct.
-/

set_option autoImplicit false

namespace RTLLink.Spec.Gen.Issue101CounterEquiv

/-- The emitted structures are distinct Lean types; this is their field-wise
bridge.  It changes no bits (both images expose the same four ports). -/
def toSlangState (s : Counter.GState) : CounterSlang.GState :=
  ⟨s.r_q⟩

def toSlangInput (i : Counter.Input) : CounterSlang.Input :=
  { clk := i.clk, en := i.en, rst_n := i.rst_n }

/-- Both images reset the register to zero. -/
theorem issue101_counter_init_eq :
    toSlangState Counter.init = CounterSlang.init := by
  decide

/-- The next state agrees for every concrete state and every concrete input
(16 states x 2 en x 2 rst_n x 2 clk; `clk` is carried but unused by `step`).
`decide` evaluates the two emitted expressions in the kernel; no new axiom and
no `native_decide` is used. -/
theorem issue101_counter_step_eq (s : Counter.GState)
    (i : Counter.Input) :
    toSlangState (Counter.step s i) =
      CounterSlang.step (toSlangState s) (toSlangInput i) := by
  cases s
  cases i
  decide +revert

/-- The output boundary agrees: `q` is the register in both models. -/
theorem issue101_counter_out_eq (s : Counter.GState)
    (i : Counter.Input) :
    (Counter.out s i).q = (CounterSlang.out (toSlangState s)
      (toSlangInput i)).q := by
  cases s
  cases i
  decide +revert

end RTLLink.Spec.Gen.Issue101CounterEquiv
