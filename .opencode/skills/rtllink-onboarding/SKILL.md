---
name: rtllink-onboarding
description: Use when onboarding custom Verilog/SystemVerilog RTL into rtllink (init/scaffold, synth pin, inventory/gen/crosscheck/audit, evidence strength selection, signoff --gate and verify-signoff). Enforces truthful evidence boundaries and guards against fabricated proofs or weakened non_claims.
---

# rtllink onboarding playbook

This is a thin playbook.  The CLI output (`rtllink doctor`, `--help`) and the
checked-in docs are the source of truth: start with
`docs/guides/custom-rtl-onboarding.md`, `docs/cell_coverage.md`,
`docs/guides/sva-specifications.md`, `docs/guides/signoff-and-ci.md` and
`docs/SIGNOFF.md`.  Do not duplicate or invent contract rules here.

## 1. Confirm scope before scaffolding

- Single rising-edge clock, two-valued netlist, standard cells in
  `cli/rtllink/cell_semantics.py` (`docs/cell_coverage.md`).
- Check memory (`design.memory_blackbox` = abstract read-data port only),
  blackboxes (`design.blackbox`), multi-clock, X/Z and timing boundaries.
- If the block is outside the boundary, say so explicitly and report the
  alternative (external SBY + `--sva-evidence`, another tool, external STA).
  Never silently approximate a boundary.

## 2. Scaffold and pin

```bash
rtllink init my_counter --top counter
cd my_counter
rtllink doctor design.toml
```

Put the real RTL in `rtl/counter.sv`, set `[design] emitter = "generic"` for
automatic Lean model generation, pin RTL/parameters/frontend/toolchain
(`sources`, `params`, `frontend`, `shims`, `setundef`), then:

```bash
rtllink synth design.toml
rtllink inventory design.toml
rtllink gen design.toml
rtllink crosscheck design.toml
rtllink audit design.toml
rtllink check --no-report --no-write design.toml
```

Use `--no-report` to avoid dirtying `report.json`/`report.md`; use
`--no-write` so `gen` checks instead of rewriting.  For a verification-only
run of an existing pinned project, skip `synth` and keep `--no-write`.

## 3. Choose evidence strength honestly

- **Fixture / single-image** (default onboarding): follow the normal
  `check` + contract `required_steps`/`skipped_steps`/`non_claims` path.
- **Independent-image**: only with two distinct pinned images of the same
  unmodified RTL/parameters, a kernel-checked Lean equivalence theorem with
  no `sorry`/`native_decide`/new axiom, and a matching
  `rtllink.lean-equivalence` result JSON.  Attach with
  `rtllink signoff design.toml --gate --lean-equiv RESULT_JSON`.
- **External SVA evidence**: for real RTL / complex / multi-clock /
  four-valued assertions, run SBY (or another external tool) on the same RTL
  and parameters, commit the `rtllink.sva-evidence` result JSON + log, and
  attach with
  `rtllink signoff design.toml --gate --sva-evidence RESULT_JSON`.
  For a direct bounded single-clock SVA subset, see `rtllink spec --sva`.
- Timing/STA is external and has no rtllink evidence schema or flag; do not
  pass STA results as SVA evidence.

## 4. Gate, verify and CI

```bash
rtllink check design.toml --json --no-report \
  | rtllink signoff design.toml --from - --gate
rtllink verify-signoff signoff.json
```

Re-sign an existing manifest only after review with
`rtllink signoff design.toml --from - --gate --allow-input-change`
when inputs/pins changed.  Exit `3` (TIMEOUT/UNKNOWN/unresolved gate) is
never a PASS.

## Mandatory guardrails

- Never fabricate evidence, logs, axioms, counterexample witnesses or test
  results.
- Never set `proof_kind: "independent-image"`, a required gate, or
  `lean_equivalence_required` without an actual kernel-checked proof.
- Never delete or rewrite `contract.json` `non_claims` to make a gate pass.
- Never describe flow-level independence (e.g. two Yosys/slang releases) as
  frontend-independent proof; name the trusted base and remaining TCB.
- Report any unsupported cell, multi-clock, X/Z, memory, timing or SVA
  boundary explicitly; do not silently approximate it or promote SKIP to
  PASS.
- Keep bundled examples/evidence/frozen digests untouched unless the task
  explicitly asks to change them; make additive changes in new files/tests.
- Do not commit `report.json` churn from smoke checks; prefer
  `--no-report` and `check --json --no-report | signoff --from -`.
