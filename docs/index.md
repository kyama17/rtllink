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

All five core bundled examples exit `0` under `rtllink check` on a Lean-built checkout (`4 PASS + 1 SKIP` for `skid_buffer_x`, which uses `RTLLink.XVal` instead of a generated netlist model). Four examples (`issue101_counter`, `prim_fifo_sync`, `prim_arbiter_ppc`, `prim_arbiter_wide`) carry real two-image `independent-image` kernel equivalence evidence; the other two bundled examples (`prim_fifo_async`, `skid_buffer_x`) remain fixture evidence:

| Example | Cells | Emitter checks | Cross-check | Mutants killed | Sign-off notes |
| --- | ---: | ---: | ---: | ---: | --- |
| [`prim_fifo_sync`](examples/bundled-examples.md#prim_fifo_sync) | 49 | 128 | 3,884 | 5/5 | Green out of the box |
| [`prim_arbiter_ppc`](examples/bundled-examples.md#prim_arbiter_ppc) | 18 | 56,320 | 38,270 | 5/5 | Green out of the box |
| [`prim_fifo_async`](examples/bundled-examples.md#prim_fifo_async) | 59 | 5,392 | 598 | 4/4 | May return exit `3` (TIMEOUT) on slow Lean hosts |
| [`skid_buffer_x`](examples/bundled-examples.md#skid_buffer_x) | 32 | — (`gen` SKIP) | 7,344 (`xcheck`) | 6/6 | Requires `--triage` record for `signoff --gate` |
| [`prim_arbiter_wide`](examples/bundled-examples.md#prim_arbiter_wide) | 22 / 26 / 23 / 23 | Word-level bit checks | 62,744 | 5/5 | Two legacy `BitVec` images + `bv_decide`; additive two-image independent-image graduation (23/23 cells) |
| [`issue101_counter`](examples/bundled-examples.md#two-image-kernel-equivalence-issue101_counter) | — | Two-image equiv | — | 2/2 | Kernel equivalence of `yosys` vs `slang` images |

!!! note "`prim_fifo_sync` stage 3+4 is graduated for unmodified two-image equivalence (issue #145, #141)"
    The generic emitter now emits BVDecide-native pure BitVec AST (no
    `ofBoolListLE`, no `toNat`/`toInt` comparisons), and the two
    byte-unmodified `read_slang` images
    (`prim_fifo_sync_slang_unmodified.json`, 53 cells, `3329472a…c9cea`;
    `prim_fifo_sync_indep_unmodified.json`, 47 cells, `041a735c…b26968`) have
    a full 21-bit `init`/`step`/`out` kernel proof in
    `lean/RTLLink/Spec/Gen/PrimFifoSyncEquiv.lean`. The
    `proof_kind: "independent-image"` evidence is gated by `contract.json`
    and verified in CI (`lean-proof` + stage 2 `verify-signoff`); axioms stay
    in `[propext, Classical.choice, Quot.sound]`. Non-claims: the two images
    are flow-level independent (different Yosys/slang builds, not different
    SV parsers), Yosys/slang/emitter/JSON are trusted base, and
    `Pass=1`/`Secure=1`/X/Z/timing remain out of scope. The #145 and Task 2
    `step`/`out` equivalences quantify over all inputs including `clr_i`;
    issue #156 Task 3 separately proves the exact `clr_i=1` one-step behavior
    on the three unmodified emitted models (`clr_condition.json`, pointers
    zero, storage not flushed, `under_rst`/outputs independent of `clr_i`).
    The older adapted-netlist `primFifo_one_step` theorem (its `PrimFifoD2`
    model has `clr_i` tied 0) remains a separate legacy claim with its own
    `clr_i=1` non-goal. Issue #156 Task 4 adds a generic
    refinement/spec-transfer layer and connects that legacy functional-spec
    statement shape to all three unmodified emitted models under `clr_i=0`,
    `rst_ni=1` and the reachable-state invariant (`spec_connection.json`);
    it does not transfer `clr_i=1` or reset-asserted storage behavior. See
    `docs/SIGNOFF.md` and
    `examples/prim_fifo_sync/evidence/lean/{independent,clr_condition,spec_connection}.json`.

!!! note "`prim_arbiter_ppc` graduated to two unmodified images + kernel proof (issue #156 Task 4)"
    The additive generic-emitter configs `design.slang.toml` /
    `design.independent.toml` pin two 19-cell byte-unmodified upstream
    `prim_arbiter_ppc` (`N=4, EnDataPort=0, DW=32`) images from Yosys 0.48 and
    0.71 `read_slang` flows (`28ad1eb4…9ab6` / `11c9c5fc…b02`). The legacy
    adapted 18-cell `design.toml`, custom `arbiter_ppc_n4` model, `Spec.lean`
    and frozen hashes are untouched. `lean/RTLLink/Spec/Gen/PrimArbiterPpcEquiv.lean`
    proves all-mask/all-input `primarbiterppc_init_eq` / `_step_eq` /
    `_out_eq` with measured axioms inside `[propext, Classical.choice,
    Quot.sound]` and no `bv_decide` / `native_decide` / `sorry` / custom
    axiom. Evidence `examples/prim_arbiter_ppc/evidence/lean/independent.json`
    has `proof_kind: "independent-image"` and is required by the contract with
    an explicit first-image pin. Non-claims: flow-level independence only
    (both images use slang), Yosys/slang/emitter/JSON/Lean are trusted base,
    and other parameters/X/Z/timing/assertion semantics and the legacy adapted
    theorem are out of scope. The remaining two bundled examples
    (`prim_fifo_async`, `skid_buffer_x`) still carry fixture equivalence
    evidence.

!!! note "`prim_arbiter_wide` graduated to two unmodified images + kernel proof (issue #156 Task 4)"
    The additive generic-emitter configs `design.slang.toml` /
    `design.independent.toml` pin two 23-cell byte-unmodified upstream
    `prim_arbiter_ppc` (`N=4, EnDataPort=1, DW=8`) images from Yosys 0.48 and
    0.71 `read_slang` flows (`497726d0…4b7ec` / `7e21df6f…b12c`). The legacy
    adapted 22/26-cell `design.toml`, custom `arbiter_wide` model, `Spec.lean`
    and frozen hashes are untouched.
    `lean/RTLLink/Spec/Gen/PrimArbiterWideEquiv.lean` proves all-mask/all-input
    (including the 32-bit `data_i` / 8-bit `data_o` datapath)
    `primarbiterwide_init_eq` / `_step_eq` / `_out_eq` with measured axioms
    inside `[propext, Classical.choice, Quot.sound]` and no `bv_decide` /
    `native_decide` / `sorry` / custom axiom. Evidence
    `examples/prim_arbiter_wide/evidence/lean/independent.json` has
    `proof_kind: "independent-image"` and is required by the contract with an
    explicit first-image pin. Non-claims: flow-level independence only (both
    images use slang), Yosys/slang/emitter/JSON/Lean are trusted base, and
    other parameters/X/Z/timing/assertion semantics and the legacy adapted
    theorem are out of scope.

!!! note "Exit codes & fail-closed semantics"
    `rtllink` uses four exit codes: `0` (all steps PASS or SKIP, no unresolved results), `1` (at least one FAIL or ERROR), `2` (configuration or argument error), and `3` (no failure, but at least one TIMEOUT or UNKNOWN — **never** treated as PASS).

---

## Where to go next

- **[Installation](getting-started/installation.md)** — Choose between PyPI wheel, source checkout with Lean 4, or the prebuilt GHCR container.
- **[Quickstart](getting-started/quickstart.md)** — Run the bundled examples or onboard your own Verilog/SystemVerilog block in minutes.
- **[CLI Reference](reference/cli.md)** — Complete reference for every `rtllink` subcommand and flag.
- **[design.toml Schema](reference/design-toml.md)** — Full configuration reference.
