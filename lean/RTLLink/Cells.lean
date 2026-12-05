namespace RTLLink.Core

/-- Generic synchronous sequential circuit (Mealy/Moore transition system). -/
structure SeqCircuit (State Input Output : Type) where
  init : State
  next : State → Input → State
  out : State → Output

namespace SeqCircuit

/-- State trajectory of `c` at cycle `t` under input stream `inp`. -/
def run {S I O : Type} (c : SeqCircuit S I O) (inp : Nat → I) : Nat → S
  | 0 => c.init
  | t + 1 => c.next (c.run inp t) (inp t)

/-- Output trajectory of `c` at cycle `t` under input stream `inp`. -/
def eval {S I O : Type} (c : SeqCircuit S I O) (inp : Nat → I) (t : Nat) : O :=
  c.out (c.run inp t)

@[simp]
theorem run_zero {S I O : Type} (c : SeqCircuit S I O) (inp : Nat → I) :
    c.run inp 0 = c.init := rfl

@[simp]
theorem run_succ {S I O : Type} (c : SeqCircuit S I O) (inp : Nat → I) (t : Nat) :
    c.run inp (t + 1) = c.next (c.run inp t) (inp t) := rfl

/-- Temporal induction principle for proving state invariants across arbitrary cycles. -/
theorem invariant_holds {S I O : Type} (c : SeqCircuit S I O) (P : S → Prop)
    (hInit : P c.init)
    (hStep : ∀ s i, P s → P (c.next s i)) :
    ∀ inp t, P (c.run inp t) := by
  intro inp t
  induction t with
  | zero => exact hInit
  | succ t ih => exact hStep (c.run inp t) (inp t) ih

end SeqCircuit

end RTLLink.Core
