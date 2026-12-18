# Custom RTL Onboarding

This guide is the onboarding path for your own single-clock, two-valued
Verilog/SystemVerilog block.  The CLI (`rtllink doctor`, `init`, `synth`,
`inventory`, `gen`, `crosscheck`, `audit`, `signoff`) and
[`docs/cell_coverage.md`](../cell_coverage.md) are the sources of truth; this
page explains how to choose the right scope and evidence level without
silently weakening a claim.

---

## 1. Check the applicability boundary first

Use this table before writing any spec or contract.  If a row says "out of
scope", report the boundary and use the listed alternative instead of
approximating it.

| Question | Accepted generic path | If not accepted |
| --- | --- | --- |
| Clocking | One rising-edge clock, listed in `[clock] ports` | Multi-clock, second clock domain or non-rising edge: split the block by clock domain, or run an external formal tool (for example SymbiYosys/`sby`) and attach SVA results through `--sva-evidence`. |
| Values | Two-valued (`0`/`1`) netlist | X/Z in a connection is refused fail-closed.  If Yosys `$undef` should mean zero, re-synth with `rtllink synth --setundef-zero` or `[design] setundef = "zero"` and document the choice; otherwise X/Z is out of scope (`xcheck` is a bounded stateful-X checker, not a general X/Z prover). |
| Cells | Standard Yosys cells in `cli/rtllink/cell_semantics.py` (see [`cell_coverage.md`](../cell_coverage.md)) | Unknown `$` cell: add table + test + corpus in a separate change, or move the property to external SBY/`--sva-evidence` or another tool. |
| Memories | Undeclared `$mem*` is refused.  Declare `[design] memory_blackbox = ["mem"]` (or `memrd`/`memwr`/exact type) to abstract the read-data port | Abstraction claims only the attached logic and port bundle; held values, read-after-write, `MEMID` sharing, initialisation and timing are **not** claimed. |
| Blackboxes | Non-`$` module declared in `[design] blackbox = ["sram_1rw"]` | Undeclared non-`$` cell is refused.  Declare it to abstract its outputs as inputs, or use an external tool. |
| SVA / assertions | Single-clock, two-valued bounded subset via `rtllink spec --sva` (see [`sva-specifications.md`](sva-specifications.md)) | Complex SVA, unbounded sequences, multi-clock, four-valued assertions or real RTL assertion assets: run external SBY on the same RTL/parameters and attach hash-bound `--sva-evidence`. |
| Timing / synthesis / STA | Not covered by rtllink's Lean model, `check`, or `signoff` gate | Use an external STA/synthesis tool and keep its logs/constraints as separate reviewed artifacts.  `--sva-evidence` is SVA-only; there is no timing evidence schema or flag yet. |
| Reset / initial state | Explicit reset port in `[reset]`; model starts from the emitter's `init` | Power-on/raw reset state, first-cycle behaviour, X-initialised registers and clock-domain crossings must be stated as non-claims unless separately checked. |

Minimal happy-path flow from an empty directory:

```bash
rtllink init my_counter --top counter
cd my_counter
# put your RTL in rtl/counter.sv and set emitter = "generic" in design.toml
rtllink doctor design.toml
rtllink synth design.toml
rtllink inventory design.toml
rtllink gen design.toml
rtllink check --no-report --no-write design.toml
```

`doctor` prints additive `next:` lines while the design is still unpinned,
uses `emitter = "none"`, has an RTL stub, or has TODO contract entries.  It
also prints `boundary:` lines when a pinned image contains an unsupported
cell, multiple clocks, an undeclared memory/blackbox or X/Z constants, naming
the [`cell_coverage.md`](../cell_coverage.md) boundary and the alternative.

`--no-report` keeps `report.json`/`report.md` untouched (important for
committed examples and clean review diffs); `--no-write` runs `gen` in
`--check` mode so an existing `gen/*.lean` must already match the pinned
image and is never rewritten.  Drop `--no-write` when you intentionally want
to generate the Lean model, then commit it and keep `gen --check` or
`check --no-write` as the regression gate.

---

## 2. Choose the evidence strength (decision tree)

Ask what you can honestly prove, and do not promote a weaker proof by
renaming it.

```text
Do you have a kernel-checked Lean proof relating two independently built
images of the same unmodified RTL and parameters?
  ├─ yes → independent-image evidence (`proof_kind: "independent-image"`,
  │        `--lean-equiv`; flow-level independence is not frontend independence)
  └─ no
      ├─ Do you only need model/crosscheck/audit for one pinned netlist and
      │  hand-written/emitted fixture mutation checks?
      │    → fixture evidence (normal `check` + `signoff --gate`, no
      │      independent-image claim)
      └─ Are the properties real RTL assertions, unbounded/multi-clock/
         four-valued SVA, or deep BMC/PDR?
           → external SBY evidence (`rtllink.sva-evidence`, `--sva-evidence`;
             the gate binds bytes, it does not re-prove the assertions)
```

### A. Fixture / single-image onboarding (start here)

Use this for a new custom block: the pinned image is the trusted input, the
generic emitter produces the Lean transition model, and `check`/`audit`
establish crosscheck, vacuity, mutant killing and axioms on that model.

Files: `design.toml`, `rtl/<top>.sv` (or `sources`/`filelist`), pinned
`data/<top>.json` via `rtllink synth`, `Spec.lean`, `audit/vacuity.lean`,
`audit/mutants/*.lean`, `contract.json`.

Minimal complete `contract.json` (includes the keys required by
`audit.lint_contract` — `task_id`, `title`, `nl_spec`, `formal`,
`acceptance`, `budget` — plus the onboarding `signoff` and `non_claims`
fields; replace the claim text with your block's actual statement):

```json
{
  "task_id": "my_counter",
  "title": "4-bit counter onboarding claim",
  "nl_spec": "A single-clock, two-valued 4-bit counter with an enable and an asynchronous active-low reset; the claim is limited to the pinned netlist image.",
  "formal": {
    "statement": "theorem my_counter_step_consistent : the emitted step and the independent Python netlist evaluator agree on every sampled beat"
  },
  "acceptance": {
    "build": true,
    "no_sorry": true,
    "no_custom_axiom": true
  },
  "budget": {
    "max_rounds": 8,
    "max_wall_min": 240
  },
  "signoff": {
    "required_steps": ["inventory", "gen", "crosscheck", "audit"],
    "skipped_steps": [
      {"step": "xcheck", "status": "SKIP", "reason": "one-clock two-valued block; X/CDC is out of scope"}
    ],
    "required_independent_mutants": 1
  },
  "non_claims": [
    "Yosys/JSON/generic emitter are trusted inputs; no translator correctness claim.",
    "No multi-clock, X/Z, timing or SVA assertion claim for this block."
  ]
}
```

Commands (stream the report into signoff so `--no-report` leaves
`report.json`/`report.md` untouched; `--no-report` on `check` is required when
`signoff` is expected to read `--from -` rather than a sibling file):

```bash
rtllink check my_counter/design.toml --json --no-report \
  | rtllink signoff my_counter/design.toml --from - --gate
rtllink verify-signoff my_counter/signoff.json
```

Do not write `proof_kind: "independent-image"` or set
`lean_equivalence_required: true` until a kernel proof actually exists.

### B. Independent-image evidence

Use this only when the same byte-unmodified RTL/parameters are synthesized
twice by distinct flows (for example `read_verilog -sv` vs `yosys-slang`'s
`read_slang`, or two pinned Yosys/slang releases as in
`examples/issue101_counter` and `examples/prim_arbiter_ppc`), both images are
emitted by the generic emitter, and a Lean theorem checked by the kernel
proves the `init`/`step`/`out` boundary equivalence with no new axiom, no
`sorry` and no `native_decide`.

Required files: both image JSONs, both emitted models, the Lean proof module
(and any helper lemmas), and an `rtllink.lean-equivalence` evidence JSON.
Required evidence JSON fields:

- `schema_version: 1` and `kind: "rtllink.lean-equivalence"`.
- `design` and `top`: must equal `design.name` and `design.top` from
  `design.toml` exactly (`load_lean_equivalence` rejects an origin mismatch).
- `proof_kind: "independent-image"` and `kernel_checked: true`.
- `theorem`: a Lean identifier declared in the proof file.
- `module`: the Lean module name resolved **under the repository's `lean/`
  directory** as `lean/<module parts>.lean` (for example
  `RTLLink.Spec.Gen.MyBlockEquiv` resolves to
  `lean/RTLLink/Spec/Gen/MyBlockEquiv.lean`, and `MyBlockEquiv` resolves to
  `lean/MyBlockEquiv.lean`).  `lean_sha256` must match that file's SHA-256.
- `images`: exactly two objects with `path` (repo-relative or absolute) and
  `sha256`; the two sha256 values must differ, and the first image must match
  the `design.toml` pin unless the contract declares
  `lean_equivalence_first_image`.
- non-empty `non_claims` strings.

Contract keys:

```json
{
  "signoff": {
    "lean_equivalence_required": true,
    "lean_equivalence_theorem": "myblock_step_eq",
    "lean_equivalence_module": "MyBlockEquiv",
    "lean_equivalence_independent_image_required": true
  }
}
```

CLI:

```bash
rtllink check my_counter/design.toml --json --no-report --no-write \
  | rtllink signoff my_counter/design.toml --from - --gate \
      --lean-equiv my_counter/evidence/lean/independent.json
rtllink verify-signoff my_counter/signoff.json
```

Keep the non-claims explicit: Yosys/slang/JSON/emitter/Lean are trusted base;
two flows using the same SV parser are **flow-level** independence, not
frontend-independent proof; other parameters, X/Z, timing and assertion macros
remain out of scope unless separately proven.

### C. External SVA evidence (SBY and `--sva-evidence`)

Use this when the property is real RTL SVA, complex/unbounded, multi-clock or
four-valued, or when a direct Lean lowering would be dishonest.  Run the
external tool on the same RTL and parameters, then record a hash-bound
`rtllink.sva-evidence` result JSON with its log (and optional coverage file)
next to the design.  Contract key:

```json
{
  "signoff": {
    "sva_evidence_required": true
  }
}
```

Result JSON shape (see [`sva-specifications.md`](sva-specifications.md) for
the full example and `tests/fixtures/issue130_sby/`):

```json
{
  "schema_version": 1,
  "kind": "rtllink.sva-evidence",
  "design": "my_counter",
  "top": "counter",
  "tool": "sby",
  "version": "1.1",
  "command": "sby -f my_counter.sby",
  "result": "PASS",
  "generated_at": "2026-12-08T00:00:00Z",
  "log": "sby.log"
}
```

CLI:

```bash
rtllink check my_counter/design.toml --json --no-report \
  | rtllink signoff my_counter/design.toml --from - --gate \
      --sva-evidence my_counter/evidence/sva/sva.json
rtllink verify-signoff my_counter/signoff.json
```

The gate checks the external result bytes and log hash; it does not run SBY
at verify time and does not prove the external tool.  A required gate cannot
be waived with a bare SKIP; use a reviewed `--sva-waiver` only when the
contract does not require evidence.  Timing/STA is not SVA evidence.

---

## 3. Common failures and next actions

| Failure | What it means | Next action |
| --- | --- | --- |
| `unsupported cell` / `unsupported cell type` | A `$` cell is outside the declared two-state cell table (or an undeclared memory cell). | Check [`cell_coverage.md`](../cell_coverage.md); declare `memory_blackbox` if it is memory (abstract port only), extend `cell_semantics.py` with table + test + corpus, or move the assertion to external SBY/`--sva-evidence`. Never approximate silently. |
| `multiple clock domains are out of scope` | Registers are clocked by more than one clock net. | Split by clock domain, or use external SBY/`--sva-evidence`; keep the boundary in `non_claims`. |
| `x/z ... connection constant` | The netlist is not two-valued. | If zero is intended, re-synth with `rtllink synth --setundef-zero` (or `[design] setundef = "zero"`) and document it; otherwise X/Z is out of scope for the Lean path. Use `xcheck`/`--triage` only for the bounded stateful-X contract. |
| `netlist image not found` | The `[netlist] sha256` is not `unpinned` but the image file is missing or path differs. | Run `rtllink synth design.toml` to write the image and pin it, or restore the checked-in image at the path in `design.toml`; `rtllink doctor design.toml` reports the pin state. |
| `vacuity FAIL` | The proof antecedent/reachability witness could not be reached. | Inspect the witness and fix the antecedent/reachability or add an explicit `cover`/vacuity witness; never weaken the proof obligation to make vacuity pass. |
| `crosscheck FAIL` | The emitted Lean model and the independent Python netlist evaluator disagree. | Read `failures[]` and RTL `sources[].src` (`report.json` diagnostics / `check` output); fix RTL, emitted model input or the crosscheck target/model, then rerun with `--no-report --no-write`. |
| `audit TIMEOUT` / `UNKNOWN` (exit `3`) | A vacuity or mutant Lean call was not decided; it is not PASS and has no counterexample. | Re-run with `--lean-timeout SECONDS` (or `[audit] lean_timeout_s`) or inspect the Lean/lake environment; `--audit-jobs` controls workers. Do not treat exit 3 as PASS. |
| `signoff: lean_equivalence_missing` (exit `1`) | The contract requires independent-image evidence but none was attached. | Attach a kernel-checked `rtllink.lean-equivalence` result with `--lean-equiv RESULT_JSON`; do not change `proof_kind` or weaken the gate to fixture. |
| `gen --check` diff | The checked-in generated Lean file is not byte-identical to the current emitter output for the pinned image. | Run `rtllink gen design.toml` intentionally, review the diff (emitter change, new accepted cell header, or edited pin), commit it, and re-pin any affected frozen hashes / evidence digests. |
| `signoff` rejects an existing manifest | Inputs, pins or report bytes changed after the manifest was built. | Review the change, re-run `check`, then re-sign with `rtllink signoff design.toml --from - --allow-input-change --gate`; `verify-signoff` must still pass. |

---

## 4. Practical pitfalls: report, write, frozen hashes and digests

- **`--no-report`**: `check` normally overwrites `report.json` and
  `report.md` in the design directory even when `--no-write` is used.  Use
  `--no-report` for smoke checks, CI verification of committed artifacts and
  any run that should not dirty the working tree.  For a one-pass CI gate,
  stream stdout instead: `rtllink check ... --json --no-report | rtllink
  signoff ... --from - --gate`.
- **`--no-write`**: passes `--check` to `gen`, so an existing generated Lean
  model must match the pinned image exactly; no file is written.  Use
  `rtllink gen` once when intentionally regenerating, then keep `--no-write`
  in verification commands.
- **`report.json` is an operational log**: it includes timestamps/elapsed
  fields and is rewritten on every run.  `signoff --from -` projects the
  canonical report into the manifest without needing a sibling
  `report.json`; `verify-signoff` does not require a `report.json` for
  stdin-sourced manifests, while file-sourced manifests bind the raw
  `report.json` bytes in `report_ref.sha256`.
- **`frozen_hashes` and manifest digest**: when a contract declares
  `frozen_hashes`, `signoff` and `verify-signoff` re-hash those files and
  reject drift (`config:input_hash_mismatch`, exit `2`).  After an intentional
  RTL/emitter/pin change, update the affected `frozen_hashes` entry and any
  evidence JSON `sha256` fields as part of the same reviewed change; never
  edit hashes just to silence an unexplained diff.  The manifest `digest` is
  `sha256(canonical(body))`; it is recomputed by `signoff`, not hand-edited,
  and `verify-signoff` rejects a stale or forged digest.  `assessment` and
  `generated_at` are outside the digest.
- **Do not mutate generated evidence by hand**: rerun the producing command
  (`synth`, `gen`, `check`, the proof builder, or the external tool) and
  commit its output; `spec --sva --verify` may write `counterexample.vcd` on a
  genuine SAT failure, but a PASS/TIMEOUT/UNKNOWN never fabricates a witness.
- **Re-signing**: an existing `signoff.json` is protected against silent
  input/pin changes.  Review the new pin, then pass `--allow-input-change`
  explicitly (or remove the old manifest in a scratch directory).

---

## Related

- [Quickstart](../getting-started/quickstart.md)
- [Cell coverage](../cell_coverage.md)
- [Workflow & frontends](workflow-and-frontends.md)
- [SVA specifications and `--sva-evidence`](sva-specifications.md)
- [Sign-off & CI integration](signoff-and-ci.md)
- [Stateful X checking](xcheck-stateful-x.md)
- [Sign-off reference](../SIGNOFF.md)
