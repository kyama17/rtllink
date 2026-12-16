# Sign-off & CI Integration

`rtllink` separates operational run logs (`report.json`) from deterministic, auditable release gates (`signoff.json`, schema `signoff-v1`).

---

## Why `signoff.json` exists

`report.json` is an operational log rewritten on every run. An `exit_code == 0` alone is not sufficient for release sign-off (for instance, skipping every step still exits `0`).

`rtllink signoff` projects:

- Your committed `design.toml`, `contract.json`, RTL sources, and pinned netlist image
- Toolchain pins (`lean-toolchain`, `lake-manifest.json`, CLI version)
- The `check` results (`report.json` or `--from -` stdin)
- Any attached evidence (`--triage`, `--equivalence`, `--lean-equiv`, `--frontend-equiv`, `--clr-condition`, `--bv-decide-proof`, `--sva-evidence`, `--sva-waiver`, `--sva-lean`)

into a single deterministic `signoff.json` manifest.

### Independent verification without Lean

Once `signoff.json` is produced, downstream reviewers or release jobs can verify its integrity and gate verdict **without Lean installed**:

```bash
rtllink verify-signoff path/to/signoff.json
```

---

## CI pipeline usage

### Recommended one-pass CI invocation

Stream `check --json --no-report` directly into `signoff --from - --gate`:

```bash
./rtllink check examples/prim_fifo_sync/design.toml --json --no-report \
  | ./rtllink signoff examples/prim_fifo_sync/design.toml --from - --gate \
      --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json
```

### Exit code contract

| Exit code | Meaning |
| :---: | --- |
| `0` | All steps `PASS` or `SKIP`, no unresolved results, and (with `--gate`) all sign-off gates satisfied |
| `1` | At least one `FAIL` or `ERROR` |
| `2` | Configuration or argument error (`design.toml`, missing files, CLI flags) |
| `3` | No failure, but at least one `TIMEOUT`, `UNKNOWN`, or unreviewed/unresolved gate (`triage_unreviewed`, missing required evidence) |

!!! warning "Exit `3` is never a PASS"
    `signoff --gate` requires `exit == 0 && summary.TIMEOUT == 0 && summary.UNKNOWN == 0`.

### Re-signing after re-synthesis (`--allow-input-change`)

If you re-run `rtllink synth` or modify RTL inputs on a project that already has a `signoff.json`, `signoff` refuses to overwrite it silently. Pass `--allow-input-change` after reviewing the new pin:

```bash
rtllink signoff design.toml --from - --allow-input-change --gate
```

---

## Attaching additional evidence

Depending on your `contract.json` requirements, `signoff` accepts:

- `--triage TRIAGE_JSON` — Reviewer sign-off for a conservative Stateful X / CDC counterexample.
- `--equivalence EQ_JSON` — Differential observation boundary report from `rtllink equivalence`.
- `--lean-equiv RESULT_JSON` — Kernel-checked Lean equivalence proof across two independent images (e.g., `examples/issue101_counter`).
- `--bv-decide-proof RESULT_JSON` — Large-block `bv_decide` proof record.
- `--sva-evidence RESULT_JSON` — External SVA tool evidence (e.g. SymbiYosys). This is SVA-only (`rtllink.sva-evidence`); timing/STA has no evidence schema or flag in rtllink yet and must be handled as a separate external artifact. X/Z counterexamples use `xcheck` + `--triage`.
- `--sva-waiver WAIVER_JSON` — Machine-readable SVA non-goal declaration (cannot waive a contract that sets `sva_evidence_required = true`).
- `--sva-lean RESULT_JSON` — Direct SVA-to-Lean subset proof record.

---

## Parameter matrix sign-off

For parameterized blocks configured with `[matrix].configs` in `design.toml`, run the entire matrix and verify its aggregate output:

```bash
rtllink signoff-matrix examples/prim_fifo_sync/design.toml --out-dir /tmp/matrix-out
rtllink verify-matrix examples/prim_fifo_sync/design.toml --out-dir /tmp/matrix-out
```
