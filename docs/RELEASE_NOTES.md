# rtllink v0.3.0 (current)

> Snapshot as of v0.1.0 (five examples). See README.md for the current status.

## Read this first: what "5/5 green" means

The v0.3.0 release body said "5/5 bundled examples: `check --no-write` →
`signoff --gate` green". On a clean checkout that is only true with one
qualification:

- **`skid_buffer_x` requires a reviewed triage record.** It records one
  conservative Stateful X/CDC counterexample. Without `--triage` its gate is
  `triage_unreviewed:cx-48d1443d094c8bfa` and **UNRESOLVED (exit 3)** — normal
  fail-closed behaviour, not a regression. With the checked-in review record
  `docs/evidence/triage/skid_buffer_x.json` it is PASS and `verify-signoff`
  also passes. The other four examples are green without extra evidence:

  ```bash
  ./rtllink check examples/skid_buffer_x/design.toml --json --no-report \
    | ./rtllink signoff examples/skid_buffer_x/design.toml \
        --from - --triage docs/evidence/triage/skid_buffer_x.json --gate
  ```

- **The proof-evidence gates are narrower than their names.** Lean equivalence
  (#62) is a **fixture**: no second independent same-configuration image is
  checked in, so real image equivalence is a non-goal pending a re-pin. The
  `bv_decide` proof (#63) is a small **fixture**; the real hundreds-to-thousands
  of cells scale bench is opt-in/benchmark-only and not a sign-off gate. The
  direct SVA→Lean lowering (#58) is a single-clock, two-valued **subset
  fixture**, not a proof of real RTL assertions (multi-clock, 4-valued,
  `$past`/`$stable`/`$rose`/`$fell`, variable delays remain non-goals). These
  are the same non-goals listed at the end of this release note and in
  `docs/SIGNOFF.md`; they are stated here first, not only in the appendix.
- **Evidence strength differs per example.** All five examples are
  signoff-v1 gateable, but the independent-mutant requirement is 2 / 1 / 2 /
  2 / 3 (`prim_fifo_sync`, `prim_fifo_async`, `prim_arbiter_ppc`,
  `prim_arbiter_wide`, `skid_buffer_x`). The wide arbiter previously declared
  0 independent mutants; issue #70 added two reviewer-authored `indep_*.lean`
  mutants (each killed by a concrete `decide` counterexample) and raised the
  requirement to 2. `prim_fifo_async` and `prim_arbiter_wide` may still return
  exit 3 from a slow Lean audit timeout; exit 3 is never a PASS.

## Historical v0.1.0 snapshot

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
