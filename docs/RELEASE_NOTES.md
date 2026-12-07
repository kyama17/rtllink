# rtllink v0.1.0

> Snapshot as of v0.1.0 (five examples). See README.md for the current status.

First public release: the full M0–M3 vertical slice is complete and green in
CI. Five examples run `rtllink check` end-to-end with exit code 0.

## What's included

| Milestone | Delivered |
| --- | --- |
| **M0** | Repository skeleton, `design.toml` schema and CLI (`doctor`, `init`, `inventory`, `gen`, `crosscheck`, `audit`, `check`), pinned Yosys JSON flow, `prim_fifo_sync` example |
| **M1** | `prim_arbiter_ppc` + liveness, `prim_fifo_async` + CDC, `frontend = "slang"` driver (`read_slang`, plugin detection) |
| **M2** | Paper 8 Stateful X modules (`RTLLink.XFreeRefinement`, `XOptimismCheck`, `XVal`), `rtllink xcheck` with VCD counterexample output and `--sabotage` sensitivity check |
| **M3** | Word-level `BitVec` emitter for two wide arbiter images, delayed cone expansion (`RTLLink.Reduce`), `bv_decide` backend and audit handling of its generated LRAT axioms |

## Verification

| Example | Cells | Emitter checks | Crosscheck | Mutants |
| --- | ---: | ---: | ---: | ---: |
| `prim_fifo_sync` | 49 | 128 | 3,884 | 5/5 |
| `prim_arbiter_ppc` | 18 | 56,320 | 38,270 | 5/5 |
| `prim_fifo_async` | 59 | 5,392 | 598 | 4/4 |
| `skid_buffer_x` | 32 | — (`gen` SKIP) | 7,344 (`xcheck`) | 6/6 |
| `prim_arbiter_wide` | 22 / 26 | 190,464 / 19,922,944 | 62,744 | 3/3 |

* All five `rtllink check` runs exit 0 (4 PASS + 1 SKIP).
* `lake build`: success. `unittest discover`: 31 tests OK.
* Exit codes: `0` = all PASS/SKIP, `1` = FAIL/ERROR, `2` = config/argument error.

## Quick start

```bash
./rtllink doctor
./rtllink check examples/prim_fifo_sync/design.toml
make check-all                       # all five examples
./rtllink xcheck examples/skid_buffer_x/design.toml
```

Python 3.9+ (stdlib only) and Lean 4.36 + mathlib are required. Yosys /
Icarus / Verilator are optional: every example ships a pinned Yosys 0.71 JSON
image and a pure-Python independent netlist simulator.

## Known limitations

* The pinned images come from the documented Yosys 0.71 shim flow. A
  slang-generated netlist is a different image and must be re-pinned;
  `chparam` after `read_slang` needs case-by-case verification.
* The M2 skid example has no netlist-to-Lean emitter, so `gen` validates the
  pin and reports SKIP; the model is the checked-in `RTLLink.XVal`.
* M3 demonstrates scale at 22/26-cell word-level images. Hundreds-to-thousands
  of cells need further cell semantics and cone-expansion tuning.
* No synthesis, timing, X/Z-strength or SystemVerilog conformance claim.

## License

Apache-2.0 (`LICENSE`). Ported SilicaMine code retains its MIT notice in
`NOTICE`; OpenTitan RTL under `external/opentitan/upstream/` is Apache-2.0.
