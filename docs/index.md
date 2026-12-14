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

!!! note "`prim_fifo_sync` stage 3+4 is still not graduated (issue #130/#141)"
    The plan to replace the adapted netlist (patch + vbits shim) with two
    independently built images of **unmodified** OpenTitan SV made partial
    progress in issue #141. Yosys 0.48/0.71 `read_verilog -sv` still cannot
    parse the `return` in unmodified `prim_util_pkg.sv`; the fallback found a
    second image by running `read_slang` under a different Yosys release and
    slang build on the same unmodified RTL. Two distinct images are pinned
    (`prim_fifo_sync_slang_unmodified.json`, 53 cells, `3329472a…c9cea`;
    `prim_fifo_sync_indep_unmodified.json`, 47 cells, `041a735c…b26968`) and
    both pass `gen --check` / `check --no-write` plus the independent
    crosscheck. Only ONE control-fixed case of the 21-bit `step` equivalence
    is kernel-checked (`bv_decide`, no new axiom); the full forall-state
    `init`/`step`/`out` proof and the signoff gate upgrade are **not achieved**.
    `prim_fifo_sync` therefore keeps its `fixture` Lean-equivalence evidence
    (no `lean_equivalence_required`), the frozen `prim_fifo_d2_w8.json` image
    and all existing digests are unchanged. See
    `examples/prim_fifo_sync/evidence/lean/independent_partial.json`,
    `scripts/build-prim-fifo-sync-two-images.sh` and
    `tests/test_issue141.py` (the earlier `read_verilog` blocker is still
    fixed by `tests/test_issue130_grad.py` and the
    [issue #130 design comment](https://github.com/kyama17/rtllink/issues/130#issuecomment-7688196205)).

!!! note "Exit codes & fail-closed semantics"
    `rtllink` uses four exit codes: `0` (all steps PASS or SKIP, no unresolved results), `1` (at least one FAIL or ERROR), `2` (configuration or argument error), and `3` (no failure, but at least one TIMEOUT or UNKNOWN — **never** treated as PASS).

---

## Where to go next

- **[Installation](getting-started/installation.md)** — Choose between PyPI wheel, source checkout with Lean 4, or the prebuilt GHCR container.
- **[Quickstart](getting-started/quickstart.md)** — Run the bundled examples or onboard your own Verilog/SystemVerilog block in minutes.
- **[CLI Reference](reference/cli.md)** — Complete reference for every `rtllink` subcommand and flag.
- **[design.toml Schema](reference/design-toml.md)** — Full configuration reference.
