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
  - `p |-> q` (overlapping implication, delay 0)
  - `p |=> q` (non-overlapping next-cycle implication, delay 1)
  - `p |-> ##1 q` (fixed one-cycle delay, kept for compatibility)
  - `p |-> ##N q` (bounded fixed delay, `N` in `0..8`) and `p |-> ##[m:n] q` (bounded range delay, `0 <= m <= n <= 8`)
  - `p |=> ##N q` / `p |=> ##[m:n] q` (adds the `|=>` base delay 1 to the RHS delay: total `1+N` or `[1+m, 1+n]`)
- **Delay semantics (bounded only)**: a fixed delay `d` evaluates the consequent at `t + d` (`p(t) = false ∨ q(t+d) = true`). A range `[m:n]` is the bounded disjunction `∃ k ∈ [m, n], q(t+k) = true`; it is **not** an unbounded eventually operator and adds no liveness or unrestricted timing meaning. Delays apply to the consequent cycle only, and compose with the existing `$past`/`$rose`/`$fell`/`$stable` operands at that delayed cycle.
- **Temporal & edge operators**:
  - `$past(sig)` and `$past(sig, 1)` / `$past(sig, 2)` (up to 2 cycles)
  - `$rose(sig)`
  - `$fell(sig)`
  - `$stable(sig)`
- **Boolean / BitVec expressions**: Standard bitwise, logical (negation `!` and disjunction `||`), equality, and comparison expressions over RTL ports/signals mapped through the emitter signal map.

!!! warning "Non-goals of the SVA subset"
    Multi-clock properties, four-valued (`X`/`Z`) SVA semantics, `$past` beyond 2 cycles, unbounded or variable-delay sequences (`##[1:$]`, `##[*]`, `##[+]`, identifier delays), reversed or over-limit ranges (`m > n` or any bound above 8), nested/multiple `##` delays (`##1 ##2`), delay on the antecedent or after `||`, sequence/gathering operators (`and`, `or`, `intersect`, `throughout`, `within`), and `disable iff` are outside the supported subset and are rejected with a clear error (exit 2), never silently approximated.

The #58 fixture path (`signoff.emit_sva_lean` / `--sva-lean`) remains the
smaller fixture subset (`!p || q`, `p |-> q`, `p |-> ##1 q`); the bounded delays
above apply only to `spec --sva`.

### Reusable boundary assumption templates (issue #165 item 3)

Boundary environment assumptions can be declared once with named built-in
templates and reused without pasting the same `assume property` text. A
template expands to one **fixed** `assume property (...)` string and is then
lowered by the same parser/lowering as a file directive, so it produces normal
`Spec.lean` assumptions, vacuities and mutants, with the same four single-bit
fixture ports (`req_i`, `ready_i`, `sel_i`, `req_chk_i`).

```bash
# CLI: repeatable, added after any [sva] declarations (config first, then CLI)
rtllink spec --sva spec.sva --config design.toml \
  --assume-template "stall_stable(req_i, ready_i)" \
  --assume-template "bounded_response(req_i, ready_i, 2)"
```

```toml
# design.toml: optional additive declaration, default is no templates
[sva]
assume_templates = [
  "stall_stable(req_i, ready_i)",
  "fault_recovery_bounded(req_i, ready_i, 1)",
]
```

Available templates (all are exact single-clock, two-valued forms in the
subset above; `cycles` is a decimal integer in `0..8`):

| Template | Expands to | Exact semantics |
| --- | --- | --- |
| `stall_stable(hold, ready)` | `!ready || $stable(hold)` | For every cycle `t`: if `ready(t) = false` then `hold(t) = hold(t-1)`. At `t = 0` the existing `$stable` saturated history makes the check trivially true (`hold(0) = hold(0)`). Permits arbitrarily long stalls (including `ready` forever false); it is a safety hold, **not** a bounded-stall or fairness/liveness assumption, and it is the subset's single-signal form (no compound `valid && !ready` guard — the parser has no unary `!` implication antecedent). Arguments must be two distinct ports. |
| `bounded_response(request, response, cycles)` | `request |-> ##cycles response` | For every cycle `t`: `request(t) = true` implies `response(t+cycles) = true`. This is an **exact fixed delay** `cycles` in `0..8`, not "`<= cycles`" and not unbounded eventually. Arguments: two distinct ports, then `cycles`. |
| `fault_recovery_bounded(fault, recovered, cycles)` | `$rose(fault) |-> ##cycles recovered` | For every cycle `t` where `fault` rises (using the existing `$rose` history semantics: `t` compared with `max(0, t-1)`, so `t = 0` cannot rise), `recovered(t+cycles) = true` with fixed `cycles` in `0..8`. It allows faults to occur and bounds only the recovery indication. Arguments: two distinct ports, then `cycles`. |

Argument/syntax validation is fail-closed before any generated file or
`design.toml` rewrite is written: an unknown template, wrong arity, duplicate
port, non-identifier or unsupported port (for example `valid_i`, `data_i`, a
bus expression or any name outside the four fixture ports), malformed
`NAME(ARGS)` syntax, non-decimal/negative/over-limit `cycles`, or a theorem-name
collision with an existing property raises `ConfigError` (CLI exit 2).

When templates are used, `audit/sva.json` additionally records a top-level
`templates` list (`name`, `args`, `instantiation`, `expanded`, `directive`,
`theorem` in declaration order) and a `template` object on each expanded
property record. When no template is used, those keys are absent and the
generated files and canonical manifest digest are unchanged. Expanded
properties participate in `Spec.lean`, vacuity and mutants exactly like
hand-written `assume` properties.

#### What the current subset cannot express (and where it goes)

- **Unbounded eventually / liveness / fairness**: there is no unbounded
  eventually operator, so templates cannot express "response eventually
  happens", "ready is eventually high" or "stall is fair". Template names
  such as `eventually_response`, `eventually_ready`, `eventually_ack`,
  `fair_ready`, `liveness_response` and `stall_fair` (and liveness-like names)
  are intentionally **refused** with exit 2, never approximated by a finite
  range. Run SBY (BMC/PDR) on the same RTL/parameters and attach the result
  through `--sva-evidence` (`rtllink.sva-evidence`); see the external-evidence
  section below.
- **Conjunction / compound guards / multi-signal antecedents**: the current
  parser accepts single port operands (optionally wrapped in
  `$past`/`$rose`/`$fell`/`$stable`) and `!p || q`, not forms like
  `valid && !ready |-> ...` or `(request && !fault) |-> ...`. In particular,
  "ignore or mask a fault flag" guarded properties are not expressible by a
  template and are not faked; use SBY + `--sva-evidence` (or assert the subset
  form directly if the semantics only need one signal).
- **Multi-bit buses, arbitrary port widths/names, `$past` beyond 2 cycles,
  ranges wider than 8, multi-clock, four-valued X/Z, `disable iff`**: out of
  subset and rejected. There is no width/type inference for template
  arguments today: an accepted argument is only a single-bit fixture port.

#### `design.blackbox` and template reuse

`[design] blackbox = [...]` declares non-`$` cell types whose outputs the
`generic` emitter treats as abstract (unconstrained) two-valued inputs; the
emitter claims no combinational law for them and does not generate assertions
about them. The supported reuse pattern is:

1. Declare the blackbox cell type(s) in `design.toml` as before (this schema is
   unchanged).
2. For boundary properties whose signals are among the supported fixture
   ports, declare the reusable assumptions in `[sva] assume_templates` or pass
   `--assume-template`, and keep the resulting `audit/sva.json` `templates`
   record as the reviewable manifest of which environment assumptions were
   instantiated.
3. For buses or arbitrary blackbox ports (names outside the fixture port
   list), or for unbounded stalls/fairness/fault tolerance, do **not** expect
   the direct subset to bind those names: write the property in the SBY setup
   for the same RTL and attach `--sva-evidence` instead.

This is a declaration/expansion and documentation pattern only: rtllink does
not derive ports or widths from `design.blackbox`, does not read blackbox
internals to prove assumptions, and does not claim that the generated Lean
theorems prove real RTL or arbitrary memory/bus behavior. The direct
`spec --sva` artifacts remain the single-clock, two-valued bounded subset
fixture with its `TCB-SVA-LEAN` trust base.

### SVA labels in the opt-in Lean/SMT2 split manifest (issue #165 item 1)

`scripts/issue165_ir_split.py` can read one supported SVA file (`--sva FILE`
or `[ir_split].sva`) and map its `assume` / `assert` labels to the direct
Lean theorem names (`kind: "sva_theorem"`) inside the additive
`rtllink.ir-split` manifest. For example, `assume_no_req: assume property
(...)` and `assert_req_ready: assert property (...)` become obligations with
`source: "sva"` (or link to an explicit contract/design obligation through
`sva_label`) and are checked for label/directive/theorem existence (including
an explicit `lean.sva_theorem` whose directive must match `assume`/`assert`). The SVA
subset is still the single-clock, two-valued fixture-port subset above (it is
not a general RTL SVA path), and this PoC does **not** translate SVA entries
into SMT2/SBY obligations yet: the SMT2 side is recorded as an explicit
`none`. See
[`docs/plans/issue-165-ir-split.md`](../plans/issue-165-ir-split.md).

---

## Proving real RTL assertions: the external-evidence path (hybrid policy)

The direct SVA → Lean path and the external-proof path are deliberately **hybrid**:

- **Direct `spec --sva` / `--sva-lean`**: use for the single-clock, two-valued
  subset fixture and its small bounded delays up to 8 cycles. It is not a proof
  of real RTL assertions and is not intended to absorb complex SVA.
- **SBY + `--sva-evidence`**: use for complex SVA (unbounded sequences,
  multi-clock/CDC crossings, four-valued semantics, deep BMC/PDR, real RTL
  assertion assets). Run an external formal tool (for example SymbiYosys / `sby`)
  on the same RTL and parameters, then attach its result to the gate as
  **hash-bound external evidence** (issues #59/#131/#137/#138).

| Path | What it establishes | Gate |
| --- | --- | --- |
| Direct SVA → Lean (`spec --sva`, `--sva-lean`) | Single-clock, two-valued subset theorem + witness (bounded delay `N <= 8`) — a **fixture**, with `TCB-SVA-LEAN` | `--sva-lean` when `contract.signoff.sva_lean_required` is true |
| External proof → evidence (`--sva-evidence`) | An external tool's PASS result and log for the **real RTL** assertions; rtllink binds the bytes, it does not re-prove them | `--sva-evidence` when `contract.signoff.sva_evidence_required` is true |

The two paths are independent fields and can be used together. Neither changes
the `signoff-v1` digest, the gate policy, or the exit vocabulary (`0/1/2/3`).
The external-evidence path is **hash-bound, not a direct proof by rtllink**:
rtllink does not run SBY at verify time and does not lower the real RTL
assertions into Lean; the external tool, its configuration/inputs, and its
trusted base remain assumptions of that evidence route.

### Role split: X/Z, SVA and timing

- **X/Z (four-valued stateful X)**: handled by `xcheck` (finite
  `stateful-x-detector` contract for `skid_buffer_x`, conservative false
  positive, `--sabotage`, VCD) and reviewed through `signoff --triage`. X/Z is
  outside the two-valued Lean model/equivalence proofs and outside the direct
  SVA → Lean subset. A four-valued SVA property is not lowered to Lean; use the
  external-evidence route for the assertion and `xcheck`/`--triage` for the
  stateful-X side.
- **SVA assertions**: direct `spec --sva` / `--sva-lean` for the bounded
  single-clock, two-valued subset, or SBY + `--sva-evidence` for complex SVA /
  real RTL assertions.
- **timing / synthesis**: outside rtllink's Lean and `check` scope. Run an
  external STA/synthesis tool separately. There is **no** timing-specific
  evidence kind, schema, CLI flag or contract gate in `signoff` today, and
  `--sva-evidence` is strictly SVA evidence (`rtllink.sva-evidence`) and must
  not be used for STA results. Keep external STA results/logs/constraints and
  tool/netlist hashes as separate reviewed artifacts (or hash-pin them outside
  the signoff gate); adding a dedicated additive evidence schema such as
  `rtllink.sta-evidence` is future work, not a current claim.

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
  --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json \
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

### 5. Opt-in real SBY E2E (issue #137)

The checked-in
[`tests/fixtures/issue130_sby/`](../../tests/fixtures/issue130_sby/) fixture
proves that the gate accepts and tamper-rejects external evidence, but it uses
recorded bytes. To check the whole plumbing with **real tool output once**, run
the opt-in script and test below. They are environment-dependent:

!!! warning "CI では実行しません / not run in CI"
    `tests/test_issue137_sby_e2e.py` is skipped unless `RTLLINK_SBY_E2E=1` is
    set explicitly, and it skips again when no usable SBY binary is found or
    when the real run does not return `PASS`. CI never sets the opt-in variable,
    so this test does not run there. Do not add it to a CI workflow.

```bash
# Optional: point at a specific SBY binary (otherwise PATH, then
# /tmp/opencode/oss-cad-suite/oss-cad-suite/bin/sby is tried).
export RTLLINK_SBY=/tmp/opencode/oss-cad-suite/oss-cad-suite/bin/sby

# 1. Run a real SBY proof and write log / coverage / result JSON.
bash scripts/run-sby-e2e.sh \
  --out examples/prim_fifo_sync/evidence/sva/issue137 \
  --design prim_fifo_sync --top prim_fifo_sync

# 2. Exercise signoff --gate -> verify-signoff with those real artifacts.
RTLLINK_SBY_E2E=1 PYTHONPATH=cli python3 -m unittest \
  tests.test_issue137_sby_e2e -v
```

`scripts/run-sby-e2e.sh` runs `sby -f` on the small self-contained SV/SVA
fixture in [`tests/fixtures/issue137_sby/`](../../tests/fixtures/issue137_sby/)
and writes three artifacts under `--out`:

| File | Origin |
| --- | --- |
| `sby.log` | SBY's own `logfile.txt`, verbatim |
| `coverage.xml` | SBY's JUnit XML property / coverage inventory, verbatim |
| `sva.json` | A `kind=rtllink.sva-evidence` result JSON whose `result` comes from SBY's `status` file and whose `generated_at` is the run clock |

The generated directory is a scratch artifact: do **not** commit it. The test
copies it into a temporary committed checkout, sets
`contract.signoff.sva_evidence_required = true`, and checks that
`signoff --gate --sva-evidence` reports `PASS` and that `verify-signoff` returns
0 with real, hash-bound bytes.

The fixture uses only the boolean subset of inline SVA that the bundled Yosys
accepts; it is a deliberately small FIFO model, **not** a replacement for the
real-RTL evidence claim in #131. This E2E check validates the
tool → evidence → gate → verify plumbing only: it does not extend the direct
SVA → Lean subset, and it does not change the #59/#131 evidence schema, gate
policy, digest computation, frozen hashes or version strings. Tamper rejection
and the full `PASS`/`FAIL`/`UNKNOWN` truth table remain covered by the
checked-in fixture test `tests/test_issue130_sby.py`.
