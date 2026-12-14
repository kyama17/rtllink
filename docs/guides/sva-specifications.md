# SVA Specifications (`spec --sva`)

`rtllink spec --sva` lets you write SystemVerilog Assertions (`assume`, `assert`, `cover`) as your primary specification and automatically lower them into Lean 4 + `bv_decide` theorems, vacuity witnesses, and mutants.

---

## Quick example

Given a file `spec.sva`:

```systemverilog
// Assumptions on inputs
assume_no_overflow: assume property (!(push_i && full_o));

// Safety invariant
assert_empty_not_full: assert property (!(empty_o && full_o));

// Temporal property with next-cycle implication and $past
assert_ack_after_req: assert property (req_i |=> ack_o);
assert_stable_data: assert property (hold_i |-> $stable(data_o));

// Reachability witness (prevents vacuous specs)
cover_handshake: cover property (push_i && pop_i);
```

Run `rtllink spec`:

```bash
rtllink spec --sva spec.sva --config design.toml
```

### What gets generated

All outputs are written into the design directory (or `--out DIR`):

| File | Description |
| --- | --- |
| `Spec.lean` | One `bv_decide` theorem per `assume` / `assert` property |
| `audit/vacuity.lean` | Reachability witnesses derived from `cover` properties (must typecheck `OK`) |
| `audit/mutants/sva_*.lean` | Consequent-negation mutants (each must `FAIL` typechecking during `audit`) |
| `audit/sva.json` | Machine-readable, canonical-hash-bound SVA manifest |

When `--config design.toml` is passed, `rtllink` automatically updates `[lean] backend = "bv_decide"` in `design.toml` (pass `--no-update-config` to leave `design.toml` untouched).

### Immediate verification (`--verify`)

Pass `--verify` to typecheck the generated `Spec.lean` immediately with Lean:

```bash
rtllink spec --sva spec.sva --config design.toml --verify
```

If `bv_decide` finds a counterexample, `rtllink` writes the failing trace to `counterexample.vcd`.

---

## Supported SVA subset

`spec --sva` targets a **single-clock, two-valued** SVA subset:

- **Directives**: `assume property (...)`, `assert property (...)`, `cover property (...)` (with optional labels)
- **Implications**:
  - `p |-> q` (overlapping implication)
  - `p |=> q` (non-overlapping next-cycle implication)
  - `p |-> ##1 q` (fixed one-cycle delay; variable delays are non-goals, see below)
- **Temporal & edge operators**:
  - `$past(sig)` and `$past(sig, 1)` / `$past(sig, 2)` (up to 2 cycles)
  - `$rose(sig)`
  - `$fell(sig)`
  - `$stable(sig)`
- **Boolean / BitVec expressions**: Standard bitwise, logical (negation `!` and disjunction `||`), equality, and comparison expressions over RTL ports/signals mapped through the emitter signal map.

!!! warning "Non-goals of the SVA subset"
    Multi-clock properties, four-valued (`X`/`Z`) SVA semantics, `$past` beyond 2 cycles, and unbounded or variable-delay sequences (`##[1:$]`, `##N`) are outside the supported subset.

---

## Proving real RTL assertions: the external-evidence path

`spec --sva` and `signoff --sva-lean` lower a **subset** of SVA into Lean
theorems with the emitter's signal map. That lowering is a **fixture**, not a
proof of the assertions in a real RTL block. To bring real RTL assertions into
sign-off, run an external formal tool (for example SymbiYosys / `sby`) on the
same RTL and parameters, then attach its result to the gate as **hash-bound
external evidence** (issue #59):

| Path | What it establishes | Gate |
| --- | --- | --- |
| Direct SVA → Lean (`spec --sva`, `--sva-lean`) | Single-clock, two-valued subset theorem + witness — a **fixture**, with `TCB-SVA-LEAN` | `--sva-lean` when `contract.signoff.sva_lean_required` is true |
| External proof → evidence (`--sva-evidence`) | An external tool's PASS result and log for the **real RTL** assertions; rtllink binds the bytes, it does not re-prove them | `--sva-evidence` when `contract.signoff.sva_evidence_required` is true |

The two paths are independent fields and can be used together. Neither changes
the `signoff-v1` digest, the gate policy, or the exit vocabulary (`0/1/2/3`).

### 1. Generate the SBY log and result

Run the external tool on the **same modified RTL and parameters** pinned by
`design.toml`, and keep its log and (optional) coverage DB next to a small
result JSON:

```bash
sby -f evidence/sva/sby_d2_w8/prim_fifo_sync.sby   # writes sby.log, coverage.dat
```

The result JSON has kind `rtllink.sva-evidence`; `log` is relative to the JSON
file's directory and both files must live inside the repository:

```jsonc
{
  "schema_version": 1,
  "kind": "rtllink.sva-evidence",
  "design": "prim_fifo_sync", "top": "prim_fifo_sync",  // checked against design.toml
  "tool": "sby", "version": "1.1", "command": "sby -f prim_fifo_sync.sby",
  "result": "PASS",                            // PASS|FAIL|UNKNOWN|TIMEOUT|ERROR
  "generated_at": "2026-12-08T00:00:00Z",      // ISO-8601, digest-bound
  "log": "sby.log",                            // required, relative to this JSON
  "coverage": "coverage.dat"                   // optional
}
```

A small, self-contained example lives in
[`tests/fixtures/issue130_sby/`](../../tests/fixtures/issue130_sby/) (SBY config,
SVA file, log and result JSON). The tests read that log directly — no SBY or
Sci binary is needed.

### 2. Declare the evidence as required

Make the gate demand the evidence by adding the strict boolean to `contract.json`:

```jsonc
{
  "signoff": {
    "sva_evidence_required": true
  }
}
```

When the key is absent or `false` (the historical default), evidence is
**additive**: it is bound into the manifest but does not decide the gate. A
block that genuinely excludes SVA must use `--sva-waiver` with a reviewer,
reason and machine-readable alternative procedure; a bare `OUT_OF_SCOPE` never
passes a required gate.

### 3. Attach it at sign-off

```bash
rtllink signoff examples/prim_fifo_sync/design.toml --gate \
  --sva-evidence examples/prim_fifo_sync/evidence/sva/sby_d2_w8/sva.json
```

`signoff` records the result JSON's bytes SHA-256, each referenced file's
SHA-256, the tool/result/generated_at and a self-hash of the record in
`body.coverage.sva.evidence`. With `sva_evidence_required: true`, `PASS` exits 0,
`FAIL` exits 1, `UNKNOWN`/`TIMEOUT`/`ERROR` exit 3, and missing evidence exits 1
(`sva_evidence_missing`, with a hint naming `--sva-evidence`). The `--json`
output is always one JSON object, and `--gate` is the only switch that applies
the verdict to the exit code.

### 4. Re-hash at verification

```bash
rtllink verify-signoff examples/prim_fifo_sync/signoff.json
```

`verify-signoff` does **not** trust the manifest as a second source of truth.
It re-projects from the sibling `design.toml` / `contract.json`, re-reads the
recorded result JSON and log/coverage files from their repo-relative paths, and
recomputes the file hashes, the self-hash, the design/top origin and the gate
verdict. A modified log or document, a forged record with a recomputed digest,
or a stale waiver is rejected with a `config:sva_evidence_*` reason (exit 2).

!!! warning "What this does and does not claim"
    The gate asserts that an external tool produced a PASS result for the real
    RTL assertions and that those bytes are unchanged. It does **not** run SBY
    at verify time, and it does not lower real RTL assertions into Lean. The
    direct SVA → Lean path remains the single-clock, two-valued **subset
    fixture** described above, and the emitter / patch / shim / external tool
    themselves are part of the trusted base.
