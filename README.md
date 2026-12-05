# rtllink

Unmodified Verilog/SystemVerilog → Lean 4 transition models, with
cross-check, vacuity / mutation audit and (planned) Stateful X checks driven
by a single `design.toml`.

This is the **M0 vertical slice**: one benchmark (`examples/prim_fifo_sync`,
the adapted OpenTitan `prim_fifo_sync` at `Depth = 2, Width = 8`) runs
`inventory → gen → crosscheck → audit → check` with exit code 0.  See
[`docs/DESIGN.md`](docs/DESIGN.md) for the full design.

## Requirements

* Python 3.11+ (stdlib only; no pip install needed for the in-tree launcher)
* Lean 4.36.0 + Lake, with mathlib v4.36.0
* `yosys` / `iverilog` / `verilator` are **optional in M0**: the example
  ships a pinned Yosys 0.71 JSON image and a pure-Python independent
  netlist simulator.

On a fresh checkout, resolve the Lean dependencies once:

```bash
lake update
lake exe cache get   # optional: download prebuilt mathlib oleans
```

Any local `.lake` setup is machine-specific and gitignored.

## Quick start

```bash
# environment check
./rtllink doctor

# one-shot pipeline (writes report.json and report.md into the example dir)
./rtllink check examples/prim_fifo_sync/design.toml

# individual steps
./rtllink inventory examples/prim_fifo_sync/design.toml
./rtllink gen examples/prim_fifo_sync/design.toml --check
./rtllink crosscheck examples/prim_fifo_sync/design.toml
./rtllink audit examples/prim_fifo_sync/design.toml

# full JSON report on stdout
./rtllink check examples/prim_fifo_sync/design.toml --json
```

Install as a package if preferred:

```bash
pip install -e .
rtllink check examples/prim_fifo_sync/design.toml
```

Exit codes: `0` all steps PASS/SKIP, `1` at least one FAIL/ERROR,
`2` configuration or argument error.

## What M0 actually proves

The generated model `RTLLink.Spec.Gen.PrimFifoD2.GState/step/out/init` is
checked against all 128 concrete control assignments of the pinned netlist
(the payload and storage are symbolic).  The Lean link
`RTLLink.Spec.PrimFifoLink` proves, under the reachability invariant
`primFifoInv`, that the generated step and output equal the hand-written
shallow FIFO model, whose trajectory abstracts to the list-based
`RTLLink.Protocol.fifoCircuit`.

`audit` runs the vacuity witness (empty / full / both-handshakes / wrap
states), requires every checked-in mutant to fail typechecking, verifies the
netlist against an independently written simulator in exact arithmetic, and
checks that no `axiom` / `native_decide` / `bv_decide` leaked into the model.

Non-claims: the claim is about the **adapted** netlist (flat storage array +
`vbits` shim), not a byte-identical upstream compile; `clr_i = 1`,
`Pass = 1`, symbolic `Depth`/`Width`, the first `under_rst` cycle,
timing/synthesis and X/Z are out of scope.

## Repository layout

```
lean/RTLLink/       Lean library (machine, cells, protocol, FIFO link, generated model)
cli/rtllink/        Python CLI package
examples/           design.toml + RTL + pinned netlist + audit files per block
tests/              stdlib unittest / pytest-compatible regression tests
docs/DESIGN.md      design and milestone notes
scripts/            netlist image regeneration (requires Yosys 0.71)
```

Milestones: M0 (this slice) → M1 (arbiter, async FIFO, `yosys-slang`) →
M2 (`xcheck` + VCD) → M3 (`BitVec` / `bv_decide` scale-up).

Licensed under Apache-2.0 (`LICENSE`). Ported SilicaMine code retains its MIT
notice in `NOTICE`; OpenTitan RTL under `external/opentitan/upstream/` is
Apache-2.0.
