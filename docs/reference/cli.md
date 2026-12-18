# CLI Reference

```text
rtllink <command> [options]
```

## Global exit codes

| Code | Meaning |
| :---: | --- |
| `0` | All steps `PASS` or `SKIP` with no unresolved results |
| `1` | At least one `FAIL` or `ERROR` |
| `2` | Configuration or argument error (`design.toml`, missing files, bad CLI flags) |
| `3` | No failure, but at least one `TIMEOUT`, `UNKNOWN`, or unreviewed/unresolved sign-off gate |

---

## Setup & synthesis commands

### `rtllink doctor`

Check the toolchain (Python, Lean, Lake, optional Yosys / `yosys-slang`) and pinned netlist status.

```bash
rtllink doctor [CONFIG] [--config CONFIG] [--json]
```

For custom-RTL onboarding, doctor adds display-only `next:` lines (human) and
additive `next_steps` / `boundary_hints` lists (JSON) while the design is
unpinned, uses `emitter = "none"`, has an RTL stub, or carries TODO contract
entries / required evidence gates. Pinned images with an unsupported cell,
multiple clocks, an undeclared memory/blackbox or X/Z constants get
`boundary:` hints pointing at `docs/cell_coverage.md` and the alternative
(external SBY + `--sva-evidence`, `memory_blackbox`, `setundef-zero`, ...).
Existing JSON keys, exit codes and complete bundled-example output are
unchanged (the lists stay empty for a fully configured design).

### `rtllink init`

Generate a new `design.toml` and `Spec.lean` skeleton in `DIR`.

```bash
rtllink init DIR [--top MODULE] [--force]
```

- `--top MODULE`: Top SystemVerilog module name (defaults to an identifier derived from `DIR`).
- `--force`: Overwrite generated templates (`Spec.lean` user-owned scaffold is never overwritten).

### `rtllink synth`

Synthesize the RTL via Yosys (or `yosys-slang` when `frontend = "slang"`) and pin `[netlist]` (`sha256`, `yosys`, `pipeline`) in `design.toml`.

```bash
rtllink synth CONFIG [--setundef-zero] [--json]
```

- `--setundef-zero`: Normalize `$undef` constants with `setundef -zero; opt_clean` for this run (or persist `[design] setundef = "zero"`).

### `rtllink spec`

Lower a `.sv` / `.sva` file containing `assume`, `assert`, and `cover` properties into Lean 4 + `bv_decide` theorems, vacuity witnesses, and mutants.

```bash
rtllink spec --sva FILE [--out DIR] [--config DESIGN_TOML] [--no-update-config] [--module NAMESPACE] [--assume-template "NAME(ARGS)"] [--verify] [--json]
```

- `--sva FILE`: Input SystemVerilog/SVA file (single-clock, two-valued subset: `!p || q`, `p |-> q`, `p |=> q`, `$past` up to 2 cycles, `$rose`/`$fell`/`$stable`, and bounded delays `##N` with `0..8` and `##[m:n]` with `0 <= m <= n <= 8`; unbounded/variable delays, multi-clock, four-valued and `disable iff` fail closed with exit 2). Complex SVA / large BMC/PDR belong on the SBY + `--sva-evidence` path.
- `--config DESIGN_TOML`: Target `design.toml` directory; updates `[lean] backend = "bv_decide"` unless `--no-update-config` is passed. Optional `[sva] assume_templates` declarations in `design.toml` are expanded before CLI templates.
- `--assume-template "NAME(ARGS)"`: Repeatable built-in boundary assumption template (`stall_stable(hold, ready)`, `bounded_response(request, response, cycles)`, `fault_recovery_bounded(fault, recovered, cycles)`; `cycles` in `0..8`). Each expands to one fixed `assume property` in the current subset; malformed/unknown/liveness template names fail closed with exit 2, and unbounded liveness goes to SBY + `--sva-evidence`. When used, `audit/sva.json` records the ordered `templates`; without templates outputs and digests are unchanged.
- `--module NAMESPACE`: Lean namespace (default: `RTLLink.Spec.SvaSpec`).
- `--verify`: Immediately typecheck the generated `Spec.lean` with Lean; writes `counterexample.vcd` on `bv_decide` failure.

---

## Verification pipeline commands

### `rtllink check`

Run the full verification pipeline (`inventory → gen → crosscheck → audit`, plus `xcheck` when `[xcheck] enabled = true`) and write `report.json` and `report.md`.

```bash
rtllink check [CONFIG] [--json] [--no-write] [--no-report] [--skip-crosscheck] \
              [--audit-backend NAME] [--lean-timeout SECONDS] [--audit-jobs JOBS]
```

- `--json`: Print the full report as a single JSON object on stdout (errors remain on stderr).
- `--no-write`: Run `gen` in `--check` mode without modifying the generated Lean file.
- `--no-report`: Suppress writing `report.json` and `report.md`.
- `--skip-crosscheck`: Skip `crosscheck` (including inside `audit`); recorded as `SKIP`.
- `--audit-backend NAME`: `'process'` (default) or `'lean-meta'`.
- `--lean-timeout SECONDS`: Per-call Lean timeout in seconds (`1..3600`, default `300`).
- `--audit-jobs JOBS`: Parallel Lean workers (`1..32`).

On failure/unresolved steps the report (and `--json` stdout) includes an
additive top-level `"diagnostics"` array for external agents: each entry has
`schema_version: 1`, `kind` (`crosscheck_fail`, `bv_decide_fail`,
`vacuity_fail`, `mutant_survived`, `mutant_unknown`, `xcheck_fail`,
`contract_error`, `axiom_error`, `config_error`, `runtime_error`, `unresolved`,
or fallback `step_fail`), `severity`, `status`, `step`, `message`, optional
`target` / `failures` / `reason` / `sources` (`[{"name", "src"}]` RTL
`file:line`) / `signals` / `counterexample` (`path`, `sha256`, `kind`, `step`)
/ `mutant` / `vacuity`, and deterministic `hints`. A PASS report has no
`diagnostics` key (existing PASS reports stay byte-identical). Diagnostics are
not included in `signoff.canonical_report()` or `signoff-v1` gate inputs;
however a file-sourced manifest still binds the raw `report.json` bytes in
`report_ref.sha256` as before, so a failing report's file SHA / manifest digest
can change when diagnostics are added. `report.md` adds a `## Diagnostics`
section only when present. Optional keys with empty strings are omitted; hints
are breadcrumbs, not a guarantee that a proposed fix is correct. `--no-report`
still writes no report files.

`report.md` also includes a display-only `## Assurance summary` section
(issue #165 item 5) projecting the existing steps into human-readable
categories: netlist pin/model generation, independent Python crosscheck,
Lean/model audit (vacuity, mutants, axiom policy), X / 4-valued behavior, and
explicit `NOT CHECKED` rows for safety-property enumeration and SVA / Frame /
Liveness / external evidence (which are outside `rtllink check`). It uses the
exact step statuses; SKIP/absent/FAIL/ERROR/TIMEOUT/UNKNOWN are described as
not verified or unresolved, never promoted to PASS. When available,
`contract.json` `required_steps` / `skipped_steps` / `non_claims` and design
scope are shown verbatim for reference. The section is not part of
`report.json` / `check --json`, sign-off canonical projections, gate inputs or
frozen digests, and it does not prove correctness, safety, X-free behavior,
frame conditions or liveness.

### Individual step commands

| Command | Synopsis | Key flags |
| --- | --- | --- |
| `inventory` | `rtllink inventory [CONFIG] [--json]` | Diagnoses cells, unsupported syntax, and clocks |
| `gen` | `rtllink gen [CONFIG] [--check] [--json]` | Emits the Lean transition model from the pinned JSON (`--check` diffs without writing) |
| `crosscheck` | `rtllink crosscheck [CONFIG] [--json]` | Compares the emitted model against an independent Python netlist simulator |
| `audit` | `rtllink audit [CONFIG] [--auto-mutants] [--audit-backend NAME] [--lean-timeout S] [--audit-jobs N] [--json]` | Runs vacuity witness checks, mutant killing, and axiom scans (`--auto-mutants` generates mux/comparison/mask/reset mutants from the netlist) |
| `xcheck` | `rtllink xcheck [CONFIG] [--sabotage] [--json]` | Runs the 4-valued Stateful X check for the `skid_buffer_x` stateful-x-detector contract (7,344 checks; conservative false-positive witness + VCD; `--sabotage` flips the `mux4` X/Z-select behaviour and must fail with exit 1). X/Z is outside the two-valued Lean model/equivalence proofs; this is not a general RTL X/Z checker. |

---

## Sign-off & reporting commands

### `rtllink signoff`

Project `report.json` (or `--from -` stdin) and pinned inputs into a deterministic `signoff.json` (`signoff-v1`).

```bash
rtllink signoff [CONFIG] [--gate] [--from REPORT] [--lake-build-exit N] \
                [--equivalence JSON] [--lean-equiv JSON] [--frontend-equiv JSON] \
                [--clr-condition JSON] [--spec-connection JSON] [--bv-decide-proof JSON] \
                [--triage JSON] [--sva-lean JSON] [--sva-evidence JSON] [--sva-waiver JSON] \
                [--allow-input-change] [--json]
```

- `--gate`: Exit with the `signoff-v1` verdict (`0`, `1`, `2`, or `3`).
- `--from REPORT`: Read the check report from a file or `-` (stdin).
- `--frontend-equiv JSON`: Attach additive `rtllink.frontend-equivalence` evidence (e.g. sv2v/`read_verilog` vs `read_slang` emitted-model kernel equivalence): the Lean file/theorem declarations, all three image hashes and the axiom whitelist are SHA-256 bound; verified whenever present and gated only when contract declares it required.
- `--clr-condition JSON`: Attach additive `rtllink.clr-condition` evidence (explicit `clr_i=1` one-step theorem for the three unmodified emitted models): the Lean file/theorem declarations, all three image and model hashes and the axiom whitelist are SHA-256 bound; verified whenever present and gated only when contract declares it required.
- `--spec-connection JSON`: Attach additive `rtllink.spec-connection` evidence (generic refinement/spec-transfer layer plus the connection from the legacy adapted-netlist functional spec to all three unmodified emitted models): the Lean file/theorem declarations, all three image and model hashes, the pinned legacy `PrimFifoD2`/`PrimFifoLink` files and the axiom whitelist are SHA-256 bound; verified whenever present and gated only when contract declares it required.
- `--sva-lean JSON`: Attach the direct SVA→Lean subset fixture proof (kind `rtllink.sva-lean-proof`, single-clock/two-valued #58 subset) with emitter signal map, theorem/Lean hashes and an antecedent-reach witness; missing/vacuous witnesses are UNRESOLVED when `contract.signoff.sva_lean_required` is true. This is a subset fixture, not a proof of real RTL assertions.
- `--sva-evidence JSON`: Attach hash-bound external SVA evidence (kind `rtllink.sva-evidence`), e.g. SBY results for complex SVA, multi-clock/four-valued properties or large BMC/PDR on real RTL; the result JSON, log and coverage files are SHA-256 bound and gated when `contract.signoff.sva_evidence_required` is true. rtllink binds the exact bytes and does not directly prove the assertions. This flag is SVA-only; timing/STA is external to rtllink and has no timing evidence schema or flag yet (do not pass STA results here).
- `--triage JSON`: Attach reviewer triage for conservative X/CDC counterexamples from `xcheck`; unreviewed or stale witnesses keep the gate UNRESOLVED (exit 3). This is X/CDC triage, not timing/STA evidence.
- `--allow-input-change`: Allow re-signing after a reviewed re-synth or input change when `signoff.json` already exists.

X/Z, SVA and timing have separate responsibilities: X/Z is `xcheck` + `--triage`, SVA is the direct bounded `spec --sva` subset or `--sva-evidence`, and timing/synthesis is outside rtllink (external STA; no timing evidence schema/binding is implemented yet).

### `rtllink verify-signoff`

Verify an existing `signoff.json` manifest without Lean installed.

```bash
rtllink verify-signoff SIGNOFF_JSON [--json]
```

### `rtllink signoff-matrix` & `rtllink verify-matrix`

Run `check` and `signoff` across every configuration declared in `[matrix].configs`, or re-verify an existing matrix output directory without Lean. Matrix entries may additively override `model` and `gen_out` (relative to the design directory) so each swept configuration has its own generated Lean model:

```bash
rtllink signoff-matrix CONFIG --out-dir DIR [--audit-backend NAME] [--lean-timeout S] [--audit-jobs N] [--allow-input-change] [--json]
rtllink verify-matrix CONFIG --out-dir DIR [--json]
```

The committed workflow example is `tests/fixtures/prim_fifo_sync_matrix/design.toml` (three real unmodified-RTL images and generated models; audit/xcheck explicitly skipped, gate limited to inventory/gen/crosscheck).

### `rtllink equivalence`

Opt-in boundary difference check against a second independently synthesized netlist JSON:

```bash
rtllink equivalence [CONFIG] [--against NETLIST_JSON] [--json]
```

### `rtllink report`

Project `report.json` / `signoff.json` into advisory JUnit XML and SARIF 2.1.0 for CI dashboards:

```bash
rtllink report [CONFIG] [--from REPORT] [--signoff MANIFEST] [--junit PATH] [--sarif PATH] [--json]
```
