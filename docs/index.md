# rtllink

**Unmodified Verilog/SystemVerilog → Lean 4 transition models**, with independent netlist cross-checking, vacuity & mutation auditing, Stateful X verification, and deterministic sign-off driven by a single `design.toml`.

---

## How it works

```mermaid
flowchart LR
    RTL["Verilog / SystemVerilog<br/>(unmodified RTL)"] -->|"rtllink synth<br/>(Yosys / yosys-slang)"| JSON["Pinned Netlist JSON<br/>(SHA-256 bound)"]
    JSON -->|"rtllink inventory"| INV["Cell & Clock Census"]
    JSON -->|"rtllink gen"| LEAN["Lean 4 Transition Model<br/>(GState / init / step / out)"]
    SVA["SVA Properties<br/>(.sv / .sva)"] -->|"rtllink spec --sva"| SPEC["Spec.lean + Vacuity + Mutants"]
    LEAN -->|"rtllink crosscheck"| XCHECK["Independent Python<br/>Netlist Simulator"]
    LEAN -->|"rtllink audit"| AUDIT["Lean Kernel Proof<br/>+ Mutant Killing + Axiom Scan"]
    SPEC --> AUDIT
    JSON -->|"rtllink xcheck"| XVAL["4-Valued Stateful X<br/>(xcheck_counterexample.vcd)"]
    XCHECK --> SIGN["rtllink signoff --gate<br/>(signoff-v1)"]
    AUDIT --> SIGN
    XVAL --> SIGN
```

## Key capabilities

- **Single `design.toml` configuration**: Declare RTL sources, clocks, resets, parameters, frontends (`yosys` or `slang`), Lean backend (`decide` or `bv_decide`), and audit contracts in one place.
- **Pinned netlist trust boundary**: `rtllink synth` synthesizes RTL via Yosys or `yosys-slang` and pins the JSON netlist with its SHA-256 digest. Bundled examples ship pre-pinned Yosys JSON images so you can verify them without installing Yosys.
- **Independent cross-checking**: `rtllink crosscheck` compares the generated Lean transition model against a pure-Python netlist evaluator, writing a standard `counterexample.vcd` waveform (compatible with GTKWave and Surfer) on any mismatch.
- **Fail-closed vacuity & mutation audit**: `rtllink audit` checks reachability witnesses, requires every mutant (hand-written, independent-author, or `--auto-mutants`) to fail typechecking, and scans for disallowed axioms (`native_decide` or custom axioms).
- **SVA-first specification (`spec --sva`)**: Lower a single-clock, two-valued SVA subset (`assume`, `assert`, `cover`, `|->`, `|=>`, `$past`, `$rose`, `$fell`, `$stable`) directly into Lean + `bv_decide` theorems, vacuity witnesses, and mutants.
- **Stateful X verification (`xcheck`)**: Enumerates the four-valued state space to detect reset/control X-optimism and emits VCD counterexamples, with `--sabotage` sensitivity verification.
- **Deterministic sign-off (`signoff-v1`)**: Projects `report.json` and pinned inputs into an independently verifiable `signoff.json` manifest (`verify-signoff` requires no Lean installation).

---

## Bundled verification overview

All five core bundled examples exit `0` under `rtllink check` on a Lean-built checkout (`4 PASS + 1 SKIP` for `skid_buffer_x`, which uses `RTLLink.XVal` instead of a generated netlist model), plus `issue101_counter` demonstrating kernel-checked equivalence across two independent frontends:

| Example | Cells | Emitter checks | Cross-check | Mutants killed | Sign-off notes |
| --- | ---: | ---: | ---: | ---: | --- |
| [`prim_fifo_sync`](examples/bundled-examples.md#prim_fifo_sync) | 49 | 128 | 3,884 | 5/5 | Green out of the box |
| [`prim_arbiter_ppc`](examples/bundled-examples.md#prim_arbiter_ppc) | 18 | 56,320 | 38,270 | 5/5 | Green out of the box |
| [`prim_fifo_async`](examples/bundled-examples.md#prim_fifo_async) | 59 | 5,392 | 598 | 4/4 | May return exit `3` (TIMEOUT) on slow Lean hosts |
| [`skid_buffer_x`](examples/bundled-examples.md#skid_buffer_x) | 32 | — (`gen` SKIP) | 7,344 (`xcheck`) | 6/6 | Requires `--triage` record for `signoff --gate` |
| [`prim_arbiter_wide`](examples/bundled-examples.md#prim_arbiter_wide) | 22 / 26 | Word-level bit checks | 62,744 | 5/5 | Two `BitVec` images + `bv_decide` |
| [`issue101_counter`](examples/bundled-examples.md#two-image-kernel-equivalence-issue101_counter) | — | Two-image equiv | — | 2/2 | Kernel equivalence of `yosys` vs `slang` images |

!!! note "Exit codes & fail-closed semantics"
    `rtllink` uses four exit codes: `0` (all steps PASS or SKIP, no unresolved results), `1` (at least one FAIL or ERROR), `2` (configuration or argument error), and `3` (no failure, but at least one TIMEOUT or UNKNOWN — **never** treated as PASS).

---

## Where to go next

- **[Installation](getting-started/installation.md)** — Choose between PyPI wheel, source checkout with Lean 4, or the prebuilt GHCR container.
- **[Quickstart](getting-started/quickstart.md)** — Run the bundled examples or onboard your own Verilog/SystemVerilog block in minutes.
- **[CLI Reference](reference/cli.md)** — Complete reference for every `rtllink` subcommand and flag.
- **[design.toml Schema](reference/design-toml.md)** — Full configuration reference.
