# `design.toml` Schema Reference

Every path in `design.toml` is resolved relative to the directory containing `design.toml`. Unknown keys or tables produce a visible warning rather than failing silently.

---

## `[design]`

| Key | Type | Description |
| --- | --- | --- |
| `name` | `string` | Display label for the block (hyphens allowed). Never used to select an emitter. |
| `emitter` | `string` | Lean emitter: `"generic"`, `"none"`, or a specialized emitter (`"fifo_d2"`, `"arbiter_ppc_n4"`, `"fifo_async_d4_w8"`, `"arbiter_wide"`, `"skid_x"`). |
| `top` | `string` | Top-level SystemVerilog module identifier. |
| `sources` | `list[string]` | RTL source file paths relative to the design directory. |
| `include_dirs` | `list[string]` | Include search directories passed to the frontend. |
| `defines` | `table` | Preprocessor macro definitions (`{ KEY = "VALUE" }`). |
| `params` | `table` | Top-level module parameter overrides (`{ Depth = 2, Width = 8 }`). |
| `frontend` | `string` | `"yosys"` (uses `read_verilog -sv`) or `"slang"` (uses `yosys-slang` `read_slang`). |
| `setundef` | `string` | `"none"` (default) or `"zero"` (runs `setundef -zero; opt_clean` during `synth`). |
| `shims` | `list[string]` | Compatibility shim files (typically empty under `frontend = "slang"`). |
| `filelist` | `string \| list[string]` | One or more `.f` filelist paths to expand into sources/includes. |
| `blackbox` | `list[string]` | Submodule names treated as abstract blackboxes. |
| `memory_blackbox` | `list[string]` | Yosys memory cells / families (`mem`, `memrd`, `memwr`, or an exact `$memrd_v2` type) declared as abstract port bundles; default empty, so undeclared memory is refused (issue #130). Held-value equivalence is never claimed. |

---

## `[clock]` & `[reset]`

```toml
[clock]
ports = ["clk_i"]

[reset]
port = "rst_ni"
active_low = true
```

---

## `[lean]`

| Key | Type | Description |
| --- | --- | --- |
| `spec` | `string` | Path to the Lean specification file (e.g. `"Spec.lean"`). |
| `model` | `string` | Path to the reference Lean model file. |
| `backend` | `string` | `"decide"` (default) or `"bv_decide"`. |
| `allowed_axioms` | `list[string]` | Allowed Lean axioms (default: `["propext", "Classical.choice", "Quot.sound"]`). |

---

## `[netlist]`

Pinned by `rtllink synth`. Before synthesis, `sha256` may be `"unpinned"` (accepted by `doctor`, refused by `inventory`/`gen`/`crosscheck`).

| Key | Type | Description |
| --- | --- | --- |
| `image` | `string` | Path to the pinned Yosys JSON netlist (e.g. `"data/block.json"`). |
| `module` | `string` | Module name inside the JSON netlist. |
| `sha256` | `string` | 64-hex-char SHA-256 digest of `image`, or `"unpinned"`. |
| `yosys` | `string` | Recorded Yosys version string. |
| `pipeline` | `string` | Recorded Yosys synthesis command pipeline. |

---

## `[gen]`

| Key | Type | Description |
| --- | --- | --- |
| `out` | `string` | Output path for the emitted Lean transition model (must stay inside the design directory, e.g. `"gen/Model.lean"`). |

---

## `[crosscheck]`

| Key | Type | Description |
| --- | --- | --- |
| `simulator` | `string` | Independent simulator backend (`"python"`). |
| `vectors` | `integer` | Number of random/probe vectors (default: `2000`). |
| `seed` | `integer` | PRNG seed for deterministic vector generation (default: `1`). |
| `target` | `string` | Optional crosscheck target selector (`"generic"`, `"none"`, etc.). |
| `exhaustive_limit` | `integer` | Opt-in exhaustive enumeration threshold for hybrid crosscheck. |
| `words_per_probe` | `integer` | Word-level probe count per step on the generic path. |
| `max_heartbeats` | `integer` | Optional heartbeat cap for long crosscheck runs. |

---

## `[audit]`

| Key | Type | Description |
| --- | --- | --- |
| `enabled` | `boolean` | Enable or disable the `audit` step. |
| `max_mutants` | `integer` | Maximum number of mutants to evaluate (default: `64`). |
| `vacuity_traces` | `integer` | Number of vacuity traces (default: `3`). |
| `emit_templates` | `boolean` | Legacy key: parsed and ignored (audit writes no template files); bundled designs may still carry it without a warning. New designs should omit it. |
| `contract` | `string` | Path to `contract.json` governing required evidence for `signoff`. |
| `vacuity` | `string` | Path to the vacuity witness Lean file (e.g. `"audit/vacuity.lean"`). |
| `mutants_dir` | `string` | Directory containing mutant `.lean` files (e.g. `"audit/mutants"`). |
| `lean_timeout_s` | `integer` | Per-call Lean timeout in seconds (`1..3600`, default `300`). |
| `jobs` | `integer` | Parallel Lean workers (`1..32`). |

---

## `[xcheck]`

| Key | Type | Description |
| --- | --- | --- |
| `enabled` | `boolean` | Enable Stateful X checking during `rtllink check`. |
| `emit_vcd` | `boolean` | Write `xcheck_counterexample.vcd` when a counterexample is found. |

---

## `[sva]`

Optional declarations for `rtllink spec --sva` (issue #165 item 3). The table and keys are additive; omitting them keeps existing generated files and manifest digests unchanged.

| Key | Type | Description |
| --- | --- | --- |
| `assume_templates` | `list[string]` | Ordered list of built-in boundary assumption template instantiations of the form `NAME(ARGS)` (`stall_stable`, `bounded_response`, `fault_recovery_bounded`). Each expands to one fixed `assume property` in the current single-clock, two-valued SVA subset and is validated fail-closed (exit 2). Unknown templates, arguments or ports, and unbounded liveness/fairness names are rejected. CLI `--assume-template` values are appended after these declarations. See [`docs/guides/sva-specifications.md`](../guides/sva-specifications.md). |

---

## `[signoff]` & `[matrix]`

```toml
[signoff]
inputs_root = "."   # relative root hashed as signoff inputs

[[matrix.configs]]
id = "d2_w8"
image = "data/d2_w8.json"
report = "matrix/d2_w8/report.json"
model = "models/PrimFifoSyncD2.lean"
gen_out = "models/PrimFifoSyncD2.lean"
```

| Key | Type | Description |
| --- | --- | --- |
| `configs` | array of tables | Non-empty list of swept configurations. Each entry overrides only the base design for that configuration; unknown keys are rejected. |
| `id` | `string` | Unique label matching `[A-Za-z0-9_-]+`; used as the output directory name and in `matrix.json`. |
| `params` | `table` | Non-empty integer parameter overrides merged over `[design].params` (e.g. `Depth`, `Width`, `Pass`, `Secure`). |
| `image` | `string` | Optional netlist image override, relative to the design directory and contained inside it. |
| `sha256` | `string` | Optional 64-hex SHA-256 pin paired with `image`; defaults to the base `[netlist].sha256`. |
| `module` | `string` | Optional netlist module name override paired with `image`. |
| `model` | `string` | Optional per-config generated Lean model path (`[lean].model` override), relative to the design directory and contained inside it (issue #156 Task 3). |
| `gen_out` | `string` | Optional per-config generator output path (`[gen].out` override), relative to the design directory and contained inside it (issue #156 Task 3). |
| `report` | `string` | Optional precomputed `check --json` report, relative to the design directory; omit to run `check` live for that configuration. |
| `triage` | `string` | Optional per-config X/CDC triage evidence path. |

`model` and `gen_out` are optional and additive: declarations that omit them
keep the historical `Matrix.sha256` projection and derivation byte-for-byte.
They let a parameter sweep emit and crosscheck one generated Lean model per
configuration (normally with a distinct netlist `module` namespace).
