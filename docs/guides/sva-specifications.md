# SVA Specifications (`spec --sva`)

`rtllink spec --sva` lets you write SystemVerilog Assertions (`assume`, `assert`, `cover`) as your primary specification and automatically lower them into Lean 4 + `bv_decide` theorems, vacuity witnesses, and mutants.

---

## Quick example

Given a file `spec.sva`:

```systemverilog
// Assumptions on inputs
assume_no_overflow: assume property (!(push_i && full_o));

// Safety invariant
assert_empty_not_full: assert property (!(empty_o && full_o));

// Temporal property with next-cycle implication and $past
assert_ack_after_req: assert property (req_i |=> ack_o);
assert_stable_data: assert property (hold_i |-> $stable(data_o));

// Reachability witness (prevents vacuous specs)
cover_handshake: cover property (push_i && pop_i);
```

Run `rtllink spec`:

```bash
rtllink spec --sva spec.sva --config design.toml
```

### What gets generated

All outputs are written into the design directory (or `--out DIR`):

| File | Description |
| --- | --- |
| `Spec.lean` | One `bv_decide` theorem per `assume` / `assert` property |
| `audit/vacuity.lean` | Reachability witnesses derived from `cover` properties (must typecheck `OK`) |
| `audit/mutants/sva_*.lean` | Consequent-negation mutants (each must `FAIL` typechecking during `audit`) |
| `audit/sva.json` | Machine-readable, canonical-hash-bound SVA manifest |

When `--config design.toml` is passed, `rtllink` automatically updates `[lean] backend = "bv_decide"` in `design.toml` (pass `--no-update-config` to leave `design.toml` untouched).

### Immediate verification (`--verify`)

Pass `--verify` to typecheck the generated `Spec.lean` immediately with Lean:

```bash
rtllink spec --sva spec.sva --config design.toml --verify
```

If `bv_decide` finds a counterexample, `rtllink` writes the failing trace to `counterexample.vcd`.

---

## Supported SVA subset

`spec --sva` targets a **single-clock, two-valued** SVA subset:

- **Directives**: `assume property (...)`, `assert property (...)`, `cover property (...)` (with optional labels)
- **Implications**:
  - `p |-> q` (overlapping implication)
  - `p |=> q` (non-overlapping next-cycle implication)
  - `p |-> ##1 q` (fixed one-cycle delay; variable delays are non-goals, see below)
- **Temporal & edge operators**:
  - `$past(sig)` and `$past(sig, 1)` / `$past(sig, 2)` (up to 2 cycles)
  - `$rose(sig)`
  - `$fell(sig)`
  - `$stable(sig)`
- **Boolean / BitVec expressions**: Standard bitwise, logical (negation `!` and disjunction `||`), equality, and comparison expressions over RTL ports/signals mapped through the emitter signal map.

!!! warning "Non-goals of the SVA subset"
    Multi-clock properties, four-valued (`X`/`Z`) SVA semantics, `$past` beyond 2 cycles, and unbounded or variable-delay sequences (`##[1:$]`, `##N`) are outside the supported subset.
