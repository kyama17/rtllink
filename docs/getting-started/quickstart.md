# Quickstart

This guide walks through running the bundled verification examples and onboarding your own Verilog/SystemVerilog module.

## 1. Run a bundled example

From a source checkout, run the full pipeline on the OpenTitan synchronous FIFO example:

```bash
./rtllink check examples/prim_fifo_sync/design.toml
```

This runs `inventory → gen → crosscheck → audit` and writes `report.json` and `report.md` into `examples/prim_fifo_sync/`.

You can also run each stage individually:

```bash
./rtllink inventory examples/prim_fifo_sync/design.toml
./rtllink gen examples/prim_fifo_sync/design.toml --check
./rtllink crosscheck examples/prim_fifo_sync/design.toml
./rtllink audit examples/prim_fifo_sync/design.toml
```

### Run all bundled examples

```bash
make check-all
```

### JSON output for scripts

Pass `--json` to print a single JSON object on stdout. Add `--no-report` if you do not want `report.json` or `report.md` written to disk:

```bash
./rtllink check examples/prim_fifo_sync/design.toml --json --no-report | jq .exit_code
```

---

## 2. Run Stateful X checking (`xcheck`)

The `skid_buffer_x` example exercises four-valued Stateful X analysis and emits a VCD counterexample:

```bash
./rtllink xcheck examples/skid_buffer_x/design.toml
```

To verify that the checker is not vacuous, `--sabotage` flips one `mux4` table entry and is expected to exit `1` with a counterexample waveform:

```bash
./rtllink xcheck examples/skid_buffer_x/design.toml --sabotage
```

---

## 3. Onboard your own RTL block

For the full decision tree (single-clock/two-valued scope, fixture vs
independent-image vs external SBY `--sva-evidence`, common failures and
`--no-report`/`--no-write` pitfalls), see
[Custom RTL Onboarding](../guides/custom-rtl-onboarding.md).

You can scaffold a new verification project outside (or inside) the repository using `rtllink init`:

```bash
rtllink init my_counter --top counter
cd my_counter
```

`init` creates:

- `design.toml` — project configuration (`emitter = "none"` by default, `sha256 = "unpinned"`)
- `Spec.lean` — Lean specification stub
- `rtl/`, `data/`, `gen/`, `audit/mutants/` — directory layout

### Step-by-step workflow for new RTL

1. **Place your RTL** in `rtl/counter.sv` (or update `sources` / `filelist` in `design.toml`).
2. **Select the generic emitter** in `design.toml` if you want automatic Lean model generation:
   ```toml
   [design]
   emitter = "generic"
   ```
3. **Synthesize and pin the netlist** (requires Yosys):
   ```bash
   rtllink synth design.toml
   ```
   This writes the Yosys JSON netlist to `data/` and updates `[netlist]` (`sha256`, `yosys`, `pipeline`) in `design.toml` in place.
4. **Add SVA properties (optional)** in `spec.sva` and lower them to Lean + `bv_decide`:
   ```bash
   rtllink spec --sva spec.sva --config design.toml
   ```
   Using `--config` automatically sets `[lean] backend = "bv_decide"` in `design.toml` and generates `Spec.lean`, `audit/vacuity.lean`, and `audit/mutants/sva_*.lean`.
5. **Run the verification pipeline**:
   ```bash
   # Optionally generate automatic netlist mutants first
   rtllink audit design.toml --auto-mutants

   # Run the full check
   rtllink check design.toml
   ```
6. **Generate and verify sign-off** (requires a Lean-built checkout):
   ```bash
   rtllink signoff design.toml --gate
   rtllink verify-signoff signoff.json
   ```
