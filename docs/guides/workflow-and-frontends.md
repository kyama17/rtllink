# Workflow & Frontends

This guide explains how `rtllink` synthesizes RTL, emits Lean 4 transition models, and diagnoses failures with VCD waveforms.

---

## Frontends: `yosys` vs. `slang`

`rtllink` supports two SystemVerilog frontends configured via `[design] frontend` in `design.toml`:

=== "`frontend = "yosys"`"

    Uses Yosys's built-in `read_verilog -sv` command.

    - Works out of the box with standard Yosys installations.
    - Complex SystemVerilog constructs (such as certain package functions like `vbits` or multi-dimensional arrays) may require small shims listed in `[design] shims`.

=== "`frontend = "slang"`"

    Loads the `yosys-slang` plugin (`slang.so`) and invokes `read_slang --std 1800-2017`.

    - Parses unmodified SystemVerilog without shims such as `prim_util_pkg` `vbits` or storage-flattening patches.
    - Requires `slang.so` (configurable via `YOSYS_SLANG_PLUGIN` in `cli/rtllink/yosys.py`).
    - **Different netlist image**: A `slang`-generated netlist produces a different JSON graph than `read_verilog -sv`, so its `[netlist] sha256` must be re-pinned before replacing a reference image.
    - Verify `chparam` parameter elaboration carefully when onboarding a new block with `slang`.

---

## Handling filelists, blackboxes, and undefined values

### Filelists (`[design] filelist`)

Instead of listing every RTL file in `sources`, you can reference one or more `.f` filelists:

```toml
[design]
filelist = "rtl/files.f"
# or multiple filelists:
# filelist = ["rtl/pkg.f", "rtl/core.f"]
```

`rtllink` expands the filelist paths and warns on ignored directives.

### Blackbox modules (`[design] blackbox`)

When your top-level controller wraps an external macro or memory (such as an SRAM), declare it as a blackbox so `rtllink` models its port boundary abstractly:

```toml
[design]
blackbox = ["sram_1rw"]
```

### Yosys memory cells (`[design] memory_blackbox`)

If Yosys lowers a storage array to `$memrd` / `$memwr` / `$mem` cells, declare
them as abstract port bundles instead of rewriting the RTL:

```toml
[design]
memory_blackbox = ["mem"]      # or ["memrd"], ["memwr"], ["$memrd_v2"]
```

Read data becomes an external `Input` word.  **Held-value equivalence is not
claimed**: no read-after-write, `MEMID` sharing or initialisation law is
generated.  Undeclared memory is refused; see `docs/cell_coverage.md` for the
full boundary.

### Undefined / X initialization (`setundef`)

If Yosys leaves `$undef` constants in the netlist, you can normalize them to `0` during synthesis:

```bash
rtllink synth design.toml --setundef-zero
```

Or persist it in `design.toml`:

```toml
[design]
setundef = "zero"
```

---

## Emitters & Lean backends

### Emitters (`[design] emitter`)

| Emitter | Purpose |
| --- | --- |
| `"generic"` | Mechanical, law-free Lean emitter for arbitrary single-clock, two-valued netlists built from standard Yosys cells. |
| `"none"` | Skips Lean model generation (`gen` reports `SKIP`). Used when verifying a hand-written Lean model such as `RTLLink.XVal`. |
| Specialized emitters | `"fifo_d2"`, `"arbiter_ppc_n4"`, `"fifo_async_d4_w8"`, `"arbiter_wide"`, `"skid_x"` for the bundled reference blocks. |

### Lean backends (`[lean] backend`)

- **`"decide"`** (default): Kernel reduction via `decide`. Used for bit-level and small/medium models. Rejects `native_decide`, `bv_decide`, and custom axioms.
- **`"bv_decide"`**: Uses Lean 4.36's `bv_decide` SAT-backed bitvector solver via `RTLLink.BVDecideBridge` and delayed cone expansion (`RTLLink.Reduce`). The audit allows `bv_decide`'s generated LRAT axioms while still rejecting `native_decide` and hand-written custom axioms.

---

## Counterexample VCD waveforms

Whenever a check fails (`xcheck` sabotage, a `crosscheck` vector mismatch, or a `bv_decide` SAT counterexample), `rtllink` writes a standard VCD waveform to:

```text
<design_dir>/counterexample.vcd
```

This file is compatible with **GTKWave** and **Surfer**.

- Yosys cell `src` attributes are normalized to `file:line` in error messages and VCD `$comment` lines.
- When `bv_decide` fails with a SAT assignment (`The prover found a counterexample...`), `rtllink` parses the counterexample signals directly from Lean's diagnostics into `counterexample.vcd`.
- If a `bv_decide` failure has no parseable assignment, `rtllink` reports **`UNKNOWN`** (exit `3`) rather than fabricating a witness.
- The VCD path and SHA-256 are recorded in `report.json` (under `counterexample`) and `signoff.json` (under `body.counterexample_vcd`).
