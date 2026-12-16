# Stateful X Checking (`xcheck`)

`rtllink xcheck` handles the four-valued (`0`, `1`, `X`, `Z`) stateful-X side of
rtllink. Unknown (`X`) values—for example from uninitialized registers before
reset or `X` propagation through multiplexers—must not optimistically disappear.

## Role and limits (read this first)

- **Owner of X/Z triage**: `xcheck` is the place for four-valued stateful-X
  checks, conservative X-optimism witnesses, VCD export and `--triage`
  integration with `signoff`. The normal two-valued Lean model / equivalence
  proofs (`gen`, `crosscheck`, `audit`, `--lean-equiv`, ...) deliberately stay
  two-valued and **do not** model X/Z; X/Z is not silently approximated as 0/1.
- **Bounded scope today**: `xcheck` is not a general-purpose RTL X/Z model
  checker. In the current M2 release it independently re-implements and
  exhaustively checks the frozen `stateful-x-detector` contract used by
  `examples/skid_buffer_x` (7,344 checks), and attaches RTL `src` locations from
  the pinned netlist. General netlist extraction of stateful-X cones and broad
  CDC exploration remain future work.
- **Non-claim**: `xcheck` PASS does not prove that arbitrary RTL is X-free, and
  it does not cover timing/synthesis. Timing/STA is outside rtllink's Lean and
  `check` scope and is run with an external STA tool; see
  [`docs/SIGNOFF.md`](../SIGNOFF.md) for the role split and the fact that no
  timing-specific evidence schema exists yet.

---

## How Stateful X checking works

The Lean library implements four-valued (`0`, `1`, `X`, `Z`) abstract interpretation and stateful X tracking in:

- `RTLLink.XFreeRefinement` — four-valued cell tables and scoped `XFree` refinement
- `RTLLink.XOptimismCheck` — 4-point domain `Dom`/`gamma` and optimistic `muxA` analysis
- `RTLLink.XVal` — stateful `XState`, sticky `xStep`/`xRun`, `xDet`, and `xMux`

When you run:

```bash
rtllink xcheck examples/skid_buffer_x/design.toml
```

`rtllink` enumerates the finite four-valued state space (7,344 checks on
`skid_buffer_x`) and emits `xcheck_counterexample.vcd` when the conservative
detector flags an X-propagation path. The normal run prints
`xcheck skid_buffer_x: PASS (7344 checks)` and exits `0`; the recorded
conservative witness is reviewed through `signoff --triage`, not treated as a
failed check.

---

## Conservative over-approximation & false positives

In `skid_buffer_x`:

- Reset initializes the register to `X`, and one step clears `underRst`.
- When an `X` select drives a multiplexer whose two data branches happen to be equal and known, the concrete circuit is `X`-free, while the abstract detector conservatively reports `top`.

That false positive is an **expected conservative over-approximation**, not a bug in `xcheck`.

---

## Proving sensitivity with `--sabotage`

To prove that `xcheck` is not vacuously passing, run with `--sabotage`:

```bash
rtllink xcheck examples/skid_buffer_x/design.toml --sabotage
```

`--sabotage` flips the `mux4` X/Z-select behaviour and **must fail with exit
code `1`** (19 failures out of 7,344 checks in the current `skid_buffer_x`
contract), writing `counterexample.vcd`. This proves the checker is not
vacuously passing; it is a sensitivity self-test, not a claim about other RTL.

---

## Triaging counterexamples for `signoff`

Because `rtllink signoff --gate` is **fail-closed**, any recorded X/CDC counterexample keeps the sign-off status **UNRESOLVED (exit `3`)** until a reviewer attaches an explicit triage record:

```bash
./rtllink check examples/skid_buffer_x/design.toml --json --no-report \
  | ./rtllink signoff examples/skid_buffer_x/design.toml \
      --from - --triage docs/evidence/triage/skid_buffer_x.json --gate
```

Stale triage records (whose counterexample ID or input hashes no longer match) are automatically rejected by `signoff` and `verify-signoff`.
