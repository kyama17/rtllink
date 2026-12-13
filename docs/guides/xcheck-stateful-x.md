# Stateful X Checking (`xcheck`)

`rtllink xcheck` verifies that unknown (`X`) values—for example from uninitialized registers before reset or `X` propagation through multiplexers—cannot optimistically disappear in your RTL.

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

`rtllink` enumerates the finite four-valued state space (e.g. 7,344 checks on `skid_buffer_x`) and emits `xcheck_counterexample.vcd` when the conservative detector flags an X-propagation path.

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

`--sabotage` flips one `mux4` table entry and **must fail with exit code `1`**, writing `counterexample.vcd`.

---

## Triaging counterexamples for `signoff`

Because `rtllink signoff --gate` is **fail-closed**, any recorded X/CDC counterexample keeps the sign-off status **UNRESOLVED (exit `3`)** until a reviewer attaches an explicit triage record:

```bash
./rtllink check examples/skid_buffer_x/design.toml --json --no-report \
  | ./rtllink signoff examples/skid_buffer_x/design.toml \
      --from - --triage docs/evidence/triage/skid_buffer_x.json --gate
```

Stale triage records (whose counterexample ID or input hashes no longer match) are automatically rejected by `signoff` and `verify-signoff`.
