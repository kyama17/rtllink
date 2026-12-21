# AGENTS.md

Guidance for AI coding agents working in `rtllink`. Keep this file concise;
the CLI (`./rtllink doctor`, `--help`) and the docs listed below are the source
of truth.

## Start here

* Custom RTL onboarding: [`docs/guides/custom-rtl-onboarding.md`](docs/guides/custom-rtl-onboarding.md)
* Cell / boundary coverage: [`docs/cell_coverage.md`](docs/cell_coverage.md)
* SVA specifications & external evidence: [`docs/guides/sva-specifications.md`](docs/guides/sva-specifications.md)
* Sign-off & CI gates: [`docs/guides/signoff-and-ci.md`](docs/guides/signoff-and-ci.md), [`docs/SIGNOFF.md`](docs/SIGNOFF.md)
* Agent onboarding playbook (skill): [`.opencode/skills/rtllink-onboarding/SKILL.md`](.opencode/skills/rtllink-onboarding/SKILL.md)

## Repository layout

* `cli/rtllink/` — Python CLI package (`doctor`, `init`, `inventory`, `gen`, `crosscheck`, `audit`, `xcheck`, `spec`, `synth`, `check`, `report`, `equivalence`, `signoff`, `verify-signoff`, `signoff-matrix`, `verify-matrix`)
* `lean/RTLLink/` — Lean 4 library
  * `Spec/Gen/` — bundled generated netlist transition models are read-only reference copies (do not hand-edit; `rtllink gen` writes only to the design directory's `[gen] out`, e.g. `examples/<name>/gen/*.lean`). Hand-written Link/Equiv proofs also live here (`Spec/Gen/*Equiv.lean`, `Spec/Gen/*Link.lean`, `Spec/Gen/LeanEquivFixture.lean`); they are not emitter output.
  * `Spec/*Link.lean` — hand-written proofs linking generated or hand-written models to hand-written models or another pinned image
  * `Protocol/*` — abstract protocol / specification definitions
* `examples/` — bundled benchmarks (`design.toml`, `Spec.lean`, `contract.json`, `audit/vacuity.lean`, `audit/mutants/*.lean`, pinned netlists)
* `tests/` — stdlib `unittest` suite

## Common commands

```bash
# Python unit & regression tests
make test

# Build Lean library
lake build

# Check a design without dirtying report.json or rewriting generated Lean files
./rtllink check --no-report --no-write <path/to/design.toml>

# Onboarding a new single-clock, two-valued RTL block
./rtllink init my_block --top my_block
# put RTL in my_block/rtl/my_block.sv, set [design] emitter = "generic" in my_block/design.toml
./rtllink doctor my_block/design.toml
./rtllink synth my_block/design.toml
./rtllink inventory my_block/design.toml
./rtllink gen my_block/design.toml
./rtllink check --no-report --no-write my_block/design.toml

# Sign-off gate & verification
./rtllink check my_block/design.toml --json --no-report | ./rtllink signoff my_block/design.toml --from - --gate
./rtllink verify-signoff my_block/signoff.json
```

Exit codes: `0` all steps PASS/SKIP, `1` FAIL/ERROR, `2` config/argument error,
`3` TIMEOUT/UNKNOWN/unresolved gate (**never** treat exit `3` as PASS).

## Guardrails

* **No proof holes or forbidden axioms**: do not introduce `sorry`, `admit`, `native_decide`, or hand-written `axiom`s (`bv_decide` LRAT axioms are only allowed when configured by `[lean] backend = "bv_decide"`).
* **Honest boundaries & evidence**: report unsupported cells, multi-clock domains, X/Z, memories, blackboxes, timing, and out-of-subset SVA explicitly. Do not silently approximate a boundary, promote `SKIP` to `PASS`, or fabricate logs/evidence/witnesses.
* **Preserve contracts and frozen assets**: do not weaken or delete `contract.json` `non_claims` to pass a gate, and do not modify bundled examples, evidence, or frozen digests unless the task explicitly asks for it.
* **Keep diffs clean**: prefer `--no-report` and `--no-write` for verification checks so `report.json`, `report.md`, and generated `gen/*.lean` files are not churned unintentionally.
* **Evidence strength**: do not set `proof_kind: "independent-image"` without two distinct pinned images of the same unmodified RTL/parameters and a kernel-checked Lean equivalence proof. Do not describe flow-level independence (two Yosys/slang builds) as frontend independence.
