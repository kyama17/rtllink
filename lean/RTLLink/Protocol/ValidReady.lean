namespace RTLLink.Protocol

/-- Handshake fire condition: both `valid` and `ready` are asserted. -/
def fire (valid ready : Bool) : Bool :=
  valid && ready

/-- Backpressure stability: when `valid` is high and `ready` is low,
    `valid` must remain high and `data` must remain unchanged on the next cycle. -/
def StableUnderBackpressure {α : Type}
    (valid : Nat → Bool) (ready : Nat → Bool) (data : Nat → Option α) : Prop :=
  ∀ t, valid t = true → ready t = false → valid (t + 1) = true ∧ data (t + 1) = data t

/-- Reset safety: `valid` must be deasserted immediately after reset (cycle 0). -/
def ResetInactive (valid : Nat → Bool) : Prop :=
  valid 0 = false

theorem fire_true_iff (v r : Bool) :
    fire v r = true ↔ v = true ∧ r = true := by
  cases v <;> cases r <;> decide

end RTLLink.Protocol
