# rtllink

Unmodified Verilog/SystemVerilog → Lean 4 transition models, with
cross-check, vacuity / mutation audit and Stateful X checks driven
by a single `design.toml`.

**M3 status**: all five examples exit 0 in CI (4 PASS + 1 SKIP). In environments
with slow Lean execution, `prim_fifo_async` / `prim_arbiter_wide` may remain
unresolved (exit 3, audit TIMEOUT) until #1 / #4 / #5 land; exit 3 is never a PASS.

**Read this before the "5/5 green" claim.** `skid_buffer_x` records a
conservative Stateful-X counterexample: on a clean checkout its sign-off gate
is **UNRESOLVED (exit 3)** until a reviewed `--triage` record is attached. That
is normal fail-closed behaviour, not a regression. The repository ships a
review record at
[`docs/evidence/triage/skid_buffer_x.json`](docs/evidence/triage/skid_buffer_x.json)
and the command below. The optional proof-evidence gates are also narrower
than their names suggest: for two of the five bundled examples Lean
equivalence (#62) is a **fixture** (no second independent same-config image is
checked in). The remaining bundled examples, `prim_fifo_sync`,
`prim_arbiter_ppc` and `prim_arbiter_wide`, and the separate
`examples/issue101_counter` use **independent-image** evidence: each pins two
independently built images and proves their boundary in the Lean kernel,
recorded as `proof_kind: "independent-image"` (`issue101_counter` pins Yosys
`read_verilog -sv` and yosys-slang `read_slang` images of one unmodified 4-bit
counter and proves `init` / `step` / `out`; `prim_fifo_sync`,
`prim_arbiter_ppc` and `prim_arbiter_wide` are described below). Large `bv_decide` (#63, #130 stage 5) has a small **fixture** for CI
plus an **opt-in real-evidence script** (`scripts/bvdecide_large.py`, run
manually with `--execute`; CI stays on the lightweight fixture), and
direct SVA→Lean (#58/#100/#156) is a single-clock, two-valued **subset
fixture** (including bounded fixed/range delays); the direct lowering is not a
proof of real RTL assertions. Complex SVA, multi-clock, four-valued, and
large BMC/PDR are delegated to SBY + `--sva-evidence` as hash-bound external
proof evidence, which is also not a direct proof by rtllink.
These are the same non-goals listed in the v0.5.14 release notes and
[`docs/SIGNOFF.md`](docs/SIGNOFF.md); evidence strength differs per example
(see the gate table there).

**`prim_fifo_sync` stage 3+4 is now graduated (issue #145, building on #141).**
Two byte-unmodified images from different Yosys/slang flows are pinned:
`examples/prim_fifo_sync/data/prim_fifo_sync_slang_unmodified.json` (53 cells,
`3329472a…c9cea`) and
`examples/prim_fifo_sync/data/prim_fifo_sync_indep_unmodified.json` (47 cells,
`041a735c…b26968`). The generic emitter was made BVDecide-native (pure BitVec
AST, no `ofBoolListLE`, no `toNat`/`toInt` comparison lowering), and
`lean/RTLLink/Spec/Gen/PrimFifoSyncEquiv.lean` proves the full 21-bit
`init`/`step`/`out` equivalence for every state and input with kernel-checked
`simp`/helper lemmas (`#print axioms` stays inside
`[propext, Classical.choice, Quot.sound]`, no `bv_decide`/`native_decide`
axiom). The evidence is
`examples/prim_fifo_sync/evidence/lean/independent.json`
(`proof_kind: "independent-image"`), the contract now requires it, and CI has a
dedicated `lean-proof` job plus stage-2 `verify-signoff`. Non-claims remain:
image independence is **flow-level** (Yosys 0.48 vs 0.71 `read_slang`, not two
different SystemVerilog parsers), Yosys/slang/emitter/JSON/Lean are trusted
inputs, and `Pass=1`/`Secure=1`/X/Z/timing are out of scope. (The #145
`step`/`out` equality itself quantifies over all inputs including `clr_i`;
`clr_i=1` is characterized separately by the additive Task 3 theorem below,
while the legacy adapted-netlist `primFifo_one_step` model has `clr_i` tied
0 and keeps `clr_i=1` as a non-goal.) The
earlier `read_verilog` blocker remains documented in
`scripts/build-prim-fifo-sync-independent.sh` and `tests/test_issue130_grad.py`;
the adapted-netlist `primFifo_one_step` claim stays as a separate legacy
theorem in `PrimFifoLink.lean`. See `docs/SIGNOFF.md` and
`tests/test_issue141.py` / `tests/test_issue145.py`.

**`prim_arbiter_ppc` is now graduated to real two-image `independent-image`
evidence (issue #156 Task 4).** The byte-unmodified OpenTitan
`prim_arbiter_ppc` (`N = 4`, `EnDataPort = 0`, `DW = 32` default) at pinned
commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` is read directly by both
yosys-slang flows (no patch, no shim; upstream `prim_arbiter_ppc.sv`,
`prim_leading_one_ppc.sv`, `prim_util_pkg.sv`, assertion macros and
`prim_flop_macros.sv` are pinned by SHA-256 in
`scripts/build-prim-arbiter-ppc-two-images.sh`). Two distinct 19-cell images
are pinned: `examples/prim_arbiter_ppc/data/prim_arbiter_ppc_slang_unmodified.json`
(module `prim_arbiter_ppc`, sha256 `28ad1eb4…9ab6`, Yosys 0.48+80 +
slang.so) and
`examples/prim_arbiter_ppc/data/prim_arbiter_ppc_indep_unmodified.json`
(module `prim_arbiter_ppc_indep`, sha256 `11c9c5fc…b02`, Yosys 0.71+164 +
slang.so + rename). The additive generic-emitter configs
`design.slang.toml` / `design.independent.toml` and their models
`gen/PrimArbiterPpcSlang.lean` / `gen/PrimArbiterPpcIndep.lean` pass
`gen --check`, `check --no-write --no-report` and the independent
Python/Lean `#eval`-probe crosscheck.
`lean/RTLLink/Spec/Gen/PrimArbiterPpcEquiv.lean` (byte-identical standalone
copy at `examples/prim_arbiter_ppc/evidence/lean/PrimArbiterPpcEquiv.lean`)
proves `primarbiterppc_init_eq` / `primarbiterppc_step_eq` /
`primarbiterppc_out_eq` over all 4-bit mask states and all inputs, with
measured `#print axioms` inside `[propext, Classical.choice, Quot.sound]` and
no `bv_decide` / `native_decide` / `sorry` / hand-written axiom. Evidence is
`examples/prim_arbiter_ppc/evidence/lean/independent.json`
(`proof_kind: "independent-image"`); `contract.json` requires it and pins the
first image explicitly (`lean_equivalence_first_image`) while the legacy
adapted 18-cell `design.toml`, custom `arbiter_ppc_n4` model, `Spec.lean` and
frozen hashes stay byte-identical. CI gates the sign-off manifest and adds
the proof to the `lean-proof` job/standalone-copy check. Non-claims:
independence is **flow-level** (two Yosys/slang builds, not two SV parsers);
Yosys/slang/emitter/JSON/Lean remain the trusted base; only
`N=4`/`EnDataPort=0`/`DW=32` at the init/step/out boundary is claimed, and
other parameters, X/Z, timing, assertion semantics and the legacy adapted
theorem are out of scope.

**`prim_arbiter_wide` is now graduated to real two-image `independent-image`
evidence (issue #156 Task 4).** The byte-unmodified OpenTitan
`prim_arbiter_ppc` (`N = 4`, `EnDataPort = 1`, `DW = 8`) at pinned commit
`d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` is read directly by both
yosys-slang flows (no patch, no shim; upstream `prim_arbiter_ppc.sv`,
`prim_leading_one_ppc.sv`, `prim_util_pkg.sv`, assertion macros and
`prim_flop_macros.sv` are pinned by SHA-256 in
`scripts/build-prim-arbiter-wide-two-images.sh`). Two distinct 23-cell images
are pinned: `examples/prim_arbiter_wide/data/prim_arbiter_wide_slang_unmodified.json`
(module `prim_arbiter_wide_slang`, sha256 `497726d0…4b7ec`, Yosys 0.48+80 +
slang.so) and
`examples/prim_arbiter_wide/data/prim_arbiter_wide_indep_unmodified.json`
(module `prim_arbiter_wide_indep`, sha256 `7e21df6f…b12c`, Yosys 0.71+164 +
slang.so + rename). The additive generic-emitter configs
`design.slang.toml` / `design.independent.toml` and their models
`gen/PrimArbiterWideSlang.lean` / `gen/PrimArbiterWideIndep.lean` pass
`gen --check`, `check --no-write --no-report` and the independent
Python/Lean `#eval`-probe crosscheck.
`lean/RTLLink/Spec/Gen/PrimArbiterWideEquiv.lean` (byte-identical standalone
copy at `examples/prim_arbiter_wide/evidence/lean/PrimArbiterWideEquiv.lean`)
proves `primarbiterwide_init_eq` / `primarbiterwide_step_eq` /
`primarbiterwide_out_eq` over all 4-bit mask states and all inputs (including
the 32-bit `data_i` and 8-bit `data_o` datapath), with measured `#print axioms`
inside `[propext, Classical.choice, Quot.sound]` and no `bv_decide` /
`native_decide` / `sorry` / hand-written axiom. Evidence is
`examples/prim_arbiter_wide/evidence/lean/independent.json`
(`proof_kind: "independent-image"`); `contract.json` requires it and pins the
first image explicitly (`lean_equivalence_first_image`) while the legacy
adapted 22/26-cell `design.toml`, custom `arbiter_wide` model, `Spec.lean` and
frozen hashes stay byte-identical. CI gates the sign-off manifest and adds
the proof to the `lean-proof` job/standalone-copy check. Non-claims:
independence is **flow-level** (two Yosys/slang builds, not two SV parsers);
Yosys/slang/emitter/JSON/Lean remain the trusted base; only
`N=4`/`EnDataPort=1`/`DW=8` at the init/step/out boundary is claimed, and
other parameters, X/Z, timing, assertion semantics and the legacy adapted
theorem are out of scope.

**Issue #156 Task 1 (additive): second-frontend image generation.** A third
byte-unmodified `prim_fifo_sync` image is now pinned:
`examples/prim_fifo_sync/data/prim_fifo_sync_sv2v_unmodified.json` (49 cells,
sha256 `ba518a83…b4497`, module `prim_fifo_sync_sv2v`), built by `sv2v v0.0.13`
converting the unmodified upstream RTL (including `prim_util_pkg.sv`'s
`return` function body) to Verilog-2005 and Yosys 0.71's built-in
`read_verilog` frontend parsing it — a different SV frontend lineage from both
`read_slang` images. `design.sv2v.toml` passes generic `gen --check` and
`check --no-write --no-report` (including the independent Python evaluator +
Lean `#eval` probe crosscheck). Task 1 itself was image generation / check
evidence only. See `docs/SIGNOFF.md` and `tests/test_issue156.py`.

**Issue #156 Task 2 (additive): sv2v-vs-slang Lean model equivalence.**
`lean/RTLLink/Spec/Gen/PrimFifoSyncFrontendEquiv.lean` (standalone copy under
`examples/prim_fifo_sync/evidence/lean/`) proves the full 21-bit-state /
all-input `step`/`out` equivalence between the sv2v+`read_verilog` emitted
model and **both** slang emitted models
(`primfifo_sv2v_vs_indep_step_eq` / `_out_eq` and
`primfifo_sv2v_vs_slang_step_eq` / `_out_eq`) using `simp` + kernel-checked
helper lemmas; `#print axioms` stays inside
`[propext, Classical.choice, Quot.sound]` and no `bv_decide`/`native_decide`/
`sorry`/hand-written axiom is used. **Raw init equality does not hold**
(`sv2v` init `under_rst=1` from `$adff ARST_VALUE` vs slang `0` from
`$aldff`), so the file honestly proves the reset-state init equality plus an
under_rst difference/non-equality witness instead of claiming exact init
equality. Evidence is
`examples/prim_fifo_sync/evidence/lean/frontend_equivalence.json`; additive
`signoff --frontend-equiv` projects it into the manifest and `verify-signoff`
re-hashes the Lean file, all three images, theorem declarations and axiom
whitelist (tampering is `config:frontend_equivalence_*`, exit 2). CI attaches
and verifies it in `signoff` / `signoff-verify`, while the existing #145
required gate, evidence, frozen hashes and v0.5.8 version are unchanged.
Non-claims remain: sv2v/Yosys/slang/JSON/emitter/Lean kernel are still the
trusted base (TCB is not eliminated), JSON↔Lean one-step validation and a
Lean emitter port are not implemented, other examples/parameters/X/Z/timing
are out of scope, and a full frontend-independent proof of the translators/RTL
is still not achieved. See `docs/SIGNOFF.md` and
`tests/test_issue156_task2.py`.

**Issue #156 Task 3 (additive): explicit `clr_i=1` theorem for the three
unmodified emitted models.** `lean/RTLLink/Spec/Gen/PrimFifoSyncClr.lean`
(standalone copy `examples/prim_fifo_sync/evidence/lean/PrimFifoSyncClr.lean`,
assembled byte-for-byte from the three generated models by
`scripts/build-prim-fifo-sync-clr-proof.py --check`) proves, for all 21 state
bits and all inputs with only `clr_i = 1#1` assumed (no invariant, both reset
states), the exact measured one-step behavior on `PrimFifoSync`,
`PrimFifoSyncIndep` and `PrimFifoSyncSv2v`:
`primfifo_clr_step` / `primfifo_indep_clr_step` / `primfifo_sv2v_clr_step`
set both next wrap pointers to `0#2`, set next `under_rst` to
`if rst_ni = 1#1 then 0#1 else 1#1`, and keep next storage equal to the
`clr_i := 0#1` step (clearing does **not** flush storage; a same-cycle push
still writes at the old write pointer). Supporting theorems
`*_clr_pointers`, `*_clr_under_rst`, `*_clr_storage_eq` and `*_clr_out_eq`
state the components and that `out` does not depend on `clr_i`. All 15
theorems have measured `#print axioms` `[propext, Classical.choice,
Quot.sound]` (no `bv_decide`/`native_decide`/`sorry`/hand-written axiom; Lean
4.36.0 wall ~2.2 s). Evidence is
`examples/prim_fifo_sync/evidence/lean/clr_condition.json`, attached
additively via `signoff --clr-condition` and re-verified by `verify-signoff`
(bundle/Lean/3 image/3 model hashes, theorem declarations, axiom whitelist).
Non-claims: this only characterizes `clr_i=1` one-step behavior of the
emitted models; it does not connect to an abstract flush spec, does not claim
storage is flushed, and leaves `Pass=1`/`Secure=1`/`NeverClears=1`/X/Z/timing
out of scope. See `docs/SIGNOFF.md` and `tests/test_issue156_task3.py`.

**Issue #156 Task 4 (additive): generic spec-transfer and legacy→unmodified
connection.** `lean/RTLLink/Spec/Gen/PrimFifoSyncSpecLink.lean` (standalone
copy `examples/prim_fifo_sync/evidence/lean/PrimFifoSyncSpecLink.lean`,
assembled byte-for-byte by
`scripts/build-prim-fifo-sync-spec-link-proof.py --check`) adds:
(a) a generic refinement/spec-transfer layer (`RTLLink.Spec.SpecTransfer`:
`System`, `Refinement`, `Refinement.run` / `property_transfer` /
`invariant_transfer` / `eval_transfer`, no axioms), and (b) concrete
connections from the legacy adapted-netlist functional-spec statement shape
(`toRtl` / `rtlFifoStep` / `rtlFifoOut`, local mirror of pinned
`PrimFifoD2`/`PrimFifoLink` formulas) to all three unmodified emitted models
`PrimFifoSync` (B), `PrimFifoSyncIndep` (A) and `PrimFifoSyncSv2v` (C):
`primfifo_one_step_transfer_{A,B,C}` (`toRtl (decodeX (X.step s i)) =
rtlFifoStep 1 (toRtl (decodeX s)) (mapInputX i)`),
`primfifo_out_transfer_{A,B,C}`, invariant preservation, and concrete
`Refinement` instances `primfifo_refinement_{A,B,C}`. The connection assumes
`clr_i = 0#1`, `rst_ni = 1#1`, and the reachable-state invariant
`syncInvX s := primFifoInv (decodeX s)` (`underRst = false`, pointers
`wptr = rptr / +1 / +2`); raw init matches legacy `gPost` for slang A/B while
sv2v C uses one reset-deasserted warm-up cycle (`primfifo_spec_init_C`).
All 32 concrete theorems have measured `#print axioms` inside
`[propext, Classical.choice, Quot.sound]` (Lean 4.36.0 wall ~16 s); the proof
uses finite pointer/input case splits + `simp` with no `bv_decide` /
`native_decide` / `sorry` / hand-written axiom. Evidence is
`examples/prim_fifo_sync/evidence/lean/spec_connection.json`, attached
additively via `signoff --spec-connection` and re-verified by
`verify-signoff` (bundle/Lean/3 image/3 model/legacy D2+link hashes, theorem
declarations, axiom whitelist). Non-claims: `clr_i=1` behavior and
reset-asserted 1-step storage equality are not transferred; other
parameters/X/Z/timing are out of scope; the bare-`Std` standalone file
mirrors the legacy formulas (including a local point update `upd`) instead of
importing Mathlib, so an import-level Lean bridge to `PrimFifoLink` is not
added; the abstract `fifoCircuit` trace transfers only by substitution into
the pinned legacy theorems. Existing #145/#158/#160 evidence, frozen hashes
and v0.5.8 are unchanged. See `docs/SIGNOFF.md` and
`tests/test_issue156_task4_connection.py`.

**Issue #165 item 2 (additive): reusable 1-step / count induction templates.**
`lean/RTLLink/Spec/InductionTemplate.lean` (bare `Std`, typechecked directly by
bare `lean` in the `lean-proof` CI job) separates one-step obligations from
size/count recursion: `Transition` / `System` / `Refinement` with
`invariant_induction`, `invariant_induction_list`, `Refinement.run`,
`Refinement.runList`, `Refinement.eval_eq` and `Refinement.evalList_eq` turn
a checked one-step invariant or simulation into arbitrary-length stream and
finite-list statements; `Count` provides Nat-induction arithmetic
(`iterateBoundedInc_eq_min`, `countStep_le`, `wrapNext_eq_mod`,
`iterateWrap_eq_mod`) under explicit hypotheses (`k ≤ cap`, `0 < N`,
`p < N`). `lean/RTLLink/Spec/InductionApplications.lean` applies the template
additively to the existing `issue101_counter` two-image proof
(`counter_refinement` → `counter_run_refinement` /
`counter_finite_trace_refinement` / `counter_eval_eq`) without editing the
pinned `Issue101CounterEquiv` file. Measured `#print axioms` are all inside
`[propext, Classical.choice, Quot.sound]` (Lean 4.36.0; bare `lean` template
wall ~0.9 s; no `sorry` / `native_decide` / `bv_decide` / hand-written axiom).
Non-claims: these are proof templates and local arithmetic lemmas; they do
not automatically parameterize the concrete `Depth=2` / `Width=8` proofs,
do not prove other RTL parameters, and do not change contracts, evidence,
frozen digests, gates, or v0.5.8. See `docs/SIGNOFF.md`,
`docs/DESIGN.md` and `tests/test_issue165_induction.py`.

**Issue #165 item 1 (additive opt-in PoC): aligned Lean and SMT2 interface
split from one pinned netlist.** `scripts/issue165_ir_split.py` takes one
pinned generic-emitter `design.toml` and emits a deterministic
`rtllink.ir-split` manifest connecting the existing generic-emitter Lean
model (byte-checked against `[gen] out` / `[lean] model`), the common
top/module/port/state interface, and optional SVA/contract/design
assume/assert obligations. With `--run-smt2` (or `RTLLINK_IR_SPLIT_SMT2=1`)
it additionally runs Yosys `write_smt2` and checks the SMT2 module/port
names, directions, widths and accessors against the same JSON; with
`--run-solver` (or `RTLLINK_IR_SPLIT_SOLVER=1`) it asks z3 whether each
simple SMT2 assertion's negation is `unsat` under the one-step transition
and declared assumptions. Heavy tools are skipped by default, missing
opted-in tools fail closed (exit 2), and `--out DIR` writes the manifest plus
generated artifacts without touching `report.json`. Non-claims: this is a
workflow/PoC, not a Lean proof of the emitter, general Lean↔SMT2
equivalence, full SVA/assume/assert semantics, BTOR2/SBY support or a
sign-off gate; Yosys/z3/emitter remain trusted base. See
[`docs/plans/issue-165-ir-split.md`](docs/plans/issue-165-ir-split.md),
`docs/guides/workflow-and-frontends.md` and
`tests/test_issue165_ir_split.py`.

The earlier blocker record (design comment on
[issue #130](https://github.com/kyama17/rtllink/issues/130#issuecomment-7688196205),
`tests/test_issue130_grad.py`) remains valid for the `read_verilog` path; the
frozen `prim_fifo_d2_w8.json` image, signoff digest and all other examples are
unchanged.

The five bundled examples are:

* `examples/prim_fifo_sync` — adapted OpenTitan FIFO (`Depth = 2, Width = 8`)
* `examples/prim_arbiter_ppc` — adapted OpenTitan arbiter (`N = 4, EnDataPort = 0`) + liveness; additive two-image independent-image graduation (unmodified upstream 19-cell images, issue #156 Task 4)
* `examples/prim_fifo_async` — adapted OpenTitan async FIFO (`Depth = 4, Width = 8`) + CDC
* `examples/skid_buffer_x` — Stateful X detector + `xcheck` with VCD counterexample
* `examples/prim_arbiter_wide` — word-level `BitVec` arbiter images + `bv_decide`; additive two-image independent-image graduation (unmodified upstream 23-cell images, N=4/EnDataPort=1/DW=8, issue #156 Task 4)

The first three and the M3 example run `inventory → gen → crosscheck → audit →
check`; the X example additionally enables `xcheck` and reports `gen` as SKIP
(no netlist emitter for the skid buffer in M2).

See [`docs/DESIGN.md`](docs/DESIGN.md) for the full design and milestones.

## Requirements

* Python 3.9+ (stdlib only; no pip install needed for the in-tree launcher;
  `tomllib` on 3.11+ or the bundled minimal reader on older versions)
* Lean 4.36.0 + Lake, with mathlib v4.36.0
* `yosys` / `iverilog` / `verilator` are **optional**: every example ships a
  pinned Yosys 0.71 JSON image and a pure-Python independent netlist simulator.
* `frontend = "slang"` needs the `yosys-slang` plugin (`slang.so`); see
  `YOSYS_SLANG_PLUGIN` in `cli/rtllink/yosys.py`.

On a fresh checkout, resolve the Lean dependencies once:

```bash
lake update
lake exe cache get   # optional: download prebuilt mathlib oleans
```

Any local `.lake` setup is machine-specific and gitignored.

## Quick start

```bash
# environment check
./rtllink doctor

# one-shot pipeline (writes report.json and report.md into the example dir)
./rtllink check examples/prim_fifo_sync/design.toml

# individual steps
./rtllink inventory examples/prim_fifo_sync/design.toml
./rtllink gen examples/prim_fifo_sync/design.toml --check
./rtllink crosscheck examples/prim_fifo_sync/design.toml
./rtllink audit examples/prim_fifo_sync/design.toml

# full JSON report on stdout
./rtllink check examples/prim_fifo_sync/design.toml --json

# JSON only, with no report.json / report.md written
./rtllink check examples/prim_fifo_sync/design.toml --json --no-report
```

Without an argument, `doctor` checks the default `design.toml` and names it on
the first human line (`checking design.toml: ...`) or as `design_toml` in `--json`.

With `check --json`, stdout is exactly one JSON object: the human summary
line, the step list and the `reports:` paths are suppressed (not moved to
stderr), so `... --json | jq .exit_code` works. Errors still use the canonical
`error: ...` line on stderr (one line, plus a traceback only with
`RTLLINK_DEBUG=1`). `--json` alone still writes `report.json` / `report.md`;
add `--no-report` to suppress those files.

```bash
# M2: Stateful X check + VCD counterexample
./rtllink xcheck examples/skid_buffer_x/design.toml
# prove the checker is not vacuous (expected to exit 1)
./rtllink xcheck examples/skid_buffer_x/design.toml --sabotage
```

`xcheck` owns the four-valued stateful-X side (`skid_buffer_x` contract: 7,344
checks, one expected conservative false-positive witness, `--sabotage` exits 1
with 19 failures, `--triage` review evidence for `signoff`). It is not a
general-purpose RTL X/Z checker, and X/Z stays outside the normal two-valued
Lean model/equivalence proofs rather than being silently approximated. Timing
and synthesis are also outside rtllink's Lean/`check` scope: run an external
STA/synthesis tool separately. There is no timing-specific evidence schema,
CLI flag or contract gate in `signoff` yet, and `--sva-evidence` is SVA-only
(`rtllink.sva-evidence`) and must not be used for STA results. External STA
results/logs/constraints are currently separate reviewed/hash-pinned artifacts,
not gate inputs; an additive `rtllink.sta-evidence` route would be future work.
See [`docs/SIGNOFF.md`](docs/SIGNOFF.md) for the role split.

On any FAIL (xcheck sabotage, a crosscheck vector mismatch, or a supplied
`bv_decide` SAT model), `rtllink` also writes a standard VCD waveform to
`<example dir>/counterexample.vcd` (GTKWave / Surfer compatible). Yosys cell
`src` attributes are normalised to `file:line` in the failure text, on the
canonical stderr line (also with `--json`) and as VCD `$comment` lines; the VCD
path and SHA-256 are recorded in `report.json` under `counterexample` and in
`signoff.json` under `body.counterexample_vcd` (additive; `verify-signoff`
re-hashes the file). If more than one step FAILs in one `check`, each writes a
waveform to the same `counterexample.vcd`, so the file and the report's root
`counterexample` record describe the **last** failing step (per-step details
keep their own SHA). `--json` remains one JSON object and the 0/1/2/3 exit
contract is unchanged.

When a Lean `bv_decide` proof FAILs (issue #99), its SAT assignment is read
straight from Lean's own counterexample diagnostic — Lean 4.36 prints
`The prover found a counterexample, consider the following assignment:` followed
by `name = value` lines (`x = 15#4`, `b = false`). No generated Lean or frozen
pin changes. `crosscheck` / `audit` pick this up automatically on FAIL;
`rtllink spec --sva FILE --verify` additionally typechecks the generated
`Spec.lean`. The assignment becomes named input/state/output signals in the
same `counterexample.vcd` with `kind = "bv_decide-counterexample"`. PASS,
UNKNOWN and TIMEOUT never write a VCD; a bv_decide FAIL whose diagnostics have
no parseable assignment (unsupported BitVec fragment, unreadable output) is
reported as **UNKNOWN** with a root-cause reason, never as a fabricated witness.

### Structured failure diagnostics (additive, issue #165)

When a `check` step is `FAIL` / `ERROR` / `TIMEOUT` / `UNKNOWN`, `report.json`
(and therefore `check --json`) gains a top-level additive `"diagnostics"`
array for external agents iterating on RTL / `Spec.lean` / invariants. A
successful report has **no** `diagnostics` key, so existing PASS reports and
frozen digests are unchanged. Each entry is self-contained, deterministic (no
timestamps/random data) and excluded from `signoff.canonical_report()` and the
`signoff-v1` gate inputs. For file-sourced manifests, `report_ref.sha256` still
binds the raw `report.json` bytes as before (and `verify-signoff` checks them),
so a failing report's file SHA and manifest digest can change when diagnostics
are added; a PASS report is byte-identical. Example entry:

```json
{
  "diagnostics": [
    {
      "schema_version": 1,
      "kind": "crosscheck_fail",
      "severity": "error",
      "status": "FAIL",
      "step": "crosscheck",
      "target": "optional mutant file / theorem / subject",
      "message": "concise deterministic summary",
      "failures": ["existing failure strings, when present"],
      "reason": "existing reason, when present",
      "sources": [{"name": "cell or module", "src": "rtl/file.sv:12"}],
      "signals": ["sorted counterexample/model signal names"],
      "counterexample": {"path": "counterexample.vcd", "sha256": "…", "kind": "…", "step": "…"},
      "mutant": {"file": "auto_*.lean", "name": "auto_*", "status": "ok", "killed": false},
      "vacuity": {"status": "FAIL", "ok": false, "reason": "…"},
      "hints": ["general next-inspection hint; not a guaranteed fix"]
    }
  ]
}
```

Possible `kind` values: `crosscheck_fail`, `bv_decide_fail`, `vacuity_fail`,
`mutant_survived`, `mutant_unknown`, `xcheck_fail`, `contract_error`,
`axiom_error`, `config_error`, `runtime_error`, `unresolved`, and fallback
`step_fail`; `severity` is `error` or `warning`, `status` is one of `FAIL`,
`ERROR`, `TIMEOUT`, `UNKNOWN`. Optional keys are omitted when the underlying
step detail does not carry them (including empty strings; `sources` are
stable-sorted; `signals` also reads `counterexample_extraction.variables`;
`hints` are generic facts/breadcrumbs, not assertions that an LLM fix will
succeed or be correct). `report.md` appends a short `## Diagnostics` section
only when diagnostics exist; `--no-report` still writes no files and does not
touch an existing report. Sign-off `gate_hints` remain the separate display-only
hints for gate reasons.

### Assurance summary in `report.md` (additive, issue #165)

`report.md` includes a display-only `## Assurance summary` section that turns
the existing `check` steps into a human-readable list of what was checked and
what was **not** verified: netlist pin and model generation, independent Python
crosscheck, Lean/model audit (vacuity, mutants, axiom policy), and X /
4-valued behavior. Each row carries the exact step status (`PASS`, `FAIL`,
`SKIP`, `ERROR`, `TIMEOUT`, `UNKNOWN`, or absent); a disabled, skipped,
missing or unresolved step is shown as `NOT verified` / `unresolved`, never
promoted to PASS. SVA, frame conditions, liveness and external evidence are
reported as `NOT CHECKED by rtllink check` (they belong to separate `spec
--sva` / `--sva-evidence` runs or sign-off evidence) rather than invented.
When `contract.json` is available, the section also displays the declared
`required_steps`, `skipped_steps` and `non_claims` verbatim for scope, plus
`design.toml` emitter/backend/params. The summary adds no proof, is not a
general X-free/safety/liveness claim, is not an input to `report.json`,
`signoff.canonical_report()`, the `signoff-v1` gate or frozen digests, and
`--no-report` still writes/touches no report files. Existing `report.json`
keys are unchanged.

`gen` writes only to `[gen] out` (a path under the design's directory). The
bundled `lean/RTLLink/Spec/Gen/*.lean` files are read-only reference models;
each example keeps a byte-identical local copy under `examples/<name>/gen/`
(the skid example skips `gen` and has no copy).

Install as a package if preferred:

```bash
pip install -e .
rtllink check examples/prim_fifo_sync/design.toml
```

### Install from PyPI (one command)

A tag is published to PyPI by `.github/workflows/publish-pypi.yml`; once that
run succeeds the CLI is available with:

```bash
python -m pip install rtllink
rtllink init my-block
cd my-block
rtllink doctor design.toml
```

The wheel contains the Python CLI plus `LICENSE` / `NOTICE` (including the
SilicaMine MIT and OpenTitan attributions). The Lean library, mathlib cache and
Yosys/yosys-slang are **not** bundled in the wheel. `examples/` is not in the
wheel either, so the doctor example above creates a project first instead of
pointing at a checkout-only path.

| Command / purpose | Wheel alone | Source checkout or GHCR image |
| --- | --- | --- |
| `rtllink init <dir>` | yes — generates the scaffold | yes |
| `rtllink doctor <design.toml>` (explicit path) | yes | yes |
| `rtllink doctor` (no argument) | no `design.toml` yet: prompts `rtllink init <dir>` then `rtllink doctor <dir>/design.toml` (exit 2) | prompts the bundled `examples/prim_fifo_sync/design.toml` (exit 2 when nothing resolves) |
| `synth` (Yosys installed separately), `spec --sva`, `gen`, `crosscheck`, `audit --auto-mutants`, `check` | yes — pinned JSON plus the generic emitter; no Lean-backed evidence | yes, with Lean/mathlib evidence |
| `signoff`, `signoff --gate`, `verify-signoff` | **no** — the toolchain pins and Lean/mathlib build are absent | **required** — `pip install -e .` + `lake update` + `lake exe cache get`, or `ghcr.io/kyama17/rtllink:v0.5.14` |

The toolchain pins (`lean-toolchain`, `lake-manifest.json` and the three
version declarations) are re-projected from a source checkout at sign-off time
and SHA-256 bound into `signoff.json`. They are deliberately **not** copied
into the wheel: a pin without the Lean/mathlib build it describes would attest
to an environment that never produced the evidence (issue #113). The sdist
carries `lean/`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`,
`examples/` and `docs/` so a source install remains reproducible.

Exit codes: `0` all steps PASS/SKIP with no unresolved results, `1` at least one
FAIL/ERROR, `2` configuration or argument error, `3` no failure but at least one
TIMEOUT / UNKNOWN (unresolved). These codes depend on the steps only, never on
whether `report.json` was written: `--no-report` keeps the same 0/1/2/3 contract
and sign-off condition, reading `summary` from the `check --json` stdout instead
of the file. `check --json` still prints the canonical error line on stderr.
`3` is **not** a PASS: sign-off requires
`exit == 0 && summary.TIMEOUT == 0 && summary.UNKNOWN == 0`. SKIP is resolved:
`check --skip-crosscheck` exits 0, but that sign-off is scoped (crosscheck excluded).
`prim_fifo_async`
and `prim_arbiter_wide` can return `3` (Lean audit timeout) until the #1
lean-meta backend / #4 / #5 performance work lands — re-run or investigate rather
than raising the limit to force a PASS. The per-call limit is set with
`[audit] lean_timeout_s` (default 300 s), `RTLLINK_LEAN_TIMEOUT` or
`--lean-timeout`, and is recorded as `timeout_s` / `timeout_source` in
`report.json`.

## Sign-off (`signoff-v1`)

Because all-SKIP `check` also exits 0, CI gates on an independent, deterministic
`signoff.json` instead of `report.json` (which stays schema_version 2 unchanged):

```bash
./rtllink signoff examples/prim_fifo_sync/design.toml \
  --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json --gate
./rtllink verify-signoff examples/prim_fifo_sync/signoff.json
```

`signoff` reads `<design dir>/report.json` by default (`--from -` reads a
`check --json --no-report` pipe). The manifest projects design, tools, pins,
proofs, coverage, TCB and non-claims from `design.toml` / `contract.json`,
binds the body with a canonical SHA-256 digest, and records a recomputable
`assessment`. `verify-signoff` needs no Lean: it recomputes the digest, checks
the report hash and re-evaluates the policy. Required steps are `inventory`,
`gen`, `crosscheck` and `audit` with `PASS` + `ran=true`; all-SKIP is FAIL,
TIMEOUT/UNKNOWN is exit 3, and stale reports / unpinned / bad manifests are
exit 2. A manifest made from `--from -` records a timestamp-free projection
of the report in `report_ref.inline`, so it verifies without a sibling
`report.json` while keeping the digest reproducible. CI runs a two-stage
gate: `signoff --gate --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json`
for `prim_fifo_sync`, then `verify-signoff` on the
uploaded manifest in a separate Lean-free job (only the examples whose
contracts declare signoff readiness are gated). `pins.inputs` additionally
SHA-256-binds the local RTL / shims / patch / build scripts that produced the
netlist; a changed input or an uncommitted source tree is a config error
(exit 2), and `verify-signoff` fails on an old manifest. The manifest also
pins `tools.lean.toolchain`, `tools.mathlib.revision` and the reconciled
`tools.rtllink.version` (with `tools.pins_sha256`); changing any of them
rejects an older manifest at verify time (exit 2). It also records additive
checker identity under `tools.lean` (`binary_path`, `binary_sha256`,
`kernel_variant` = `lean-standard` or `unknown`, and a replay pointer) and a
digest-bound `body.tcb_spec` manifest projecting the registered guarantees,
non-guarantees and assumptions for every referenced TCB ID; `verify-signoff`
recomputes the TCB spec registry and rejects unknown/missing/tampered entries
while pre-#187 manifests without `tcb_spec` remain verifiable (exit 2 on
integrity errors). Environment-dependent checker identity fields are recorded
measurements that stage 2 does not re-derive (tampering still breaks the
manifest digest). `scripts/kernel_replay.py` replays standalone proofs with
Lean and emits an `rtllink.kernel-replay` JSON transcript; CI's `lean-proof`
job uploads these as the `kernel-replay-transcripts` artifact. Trust layers
stay explicit: `KERNEL_TYPECHECKED` means the pinned Lean checker accepted the
proof, `#print axioms` records dependencies against the whitelist rather than
proving consistency, consistency/soundness of the logic is an assumption that
rtllink does not prove, and external verified kernels (e.g. Rocq4All) are not
integrated, so no TCB reduction is claimed. See [`docs/SIGNOFF.md`](docs/SIGNOFF.md).
In a standalone project
outside a git checkout, the scoped `source_dirty` does not fire and the
`contract.json` generated by `init` has no `frozen_hashes` (an explicitly
declared `frozen_hashes` is authoritative for every input and does block
re-signing). `signoff` therefore refuses to overwrite a sibling `signoff.json`
whose `pins.inputs` / `pins.netlist` changed (exit 2, no file written). A
legitimate re-synth / re-pin needs the explicit `--allow-input-change` flag
(issue #89). `signoff --triage FILE.json`
attaches an X/CDC counterexample review record (`body.triage`, additive): an
unreviewed counterexample or a waiver whose recorded RTL / netlist / cone
SHA-256 no longer matches is UNRESOLVED (exit 3), so an old waiver cannot keep
a changed design PASS. See [`docs/SIGNOFF.md`](docs/SIGNOFF.md) for the record
format and the full checklist.

For `skid_buffer_x`, the green path must include that review record:

```bash
./rtllink check examples/skid_buffer_x/design.toml --json --no-report \
  | ./rtllink signoff examples/skid_buffer_x/design.toml \
      --from - --triage docs/evidence/triage/skid_buffer_x.json --gate
./rtllink verify-signoff examples/skid_buffer_x/signoff.json
```

Without `--triage` the gate reports
`triage_unreviewed:cx-48d1443d094c8bfa` and exits `3`; that is the expected
result. The review is bound to the cone SHA-256, so changing the RTL or cone
invalidates it.

`signoff --sva-evidence RESULT.json` SHA-256 binds an external SVA tool result
and its log / coverage files into `body.coverage.sva.evidence`; when
`contract.signoff.sva_evidence_required` is true, missing evidence, changed
hashes or a FAIL result fail the gate, and `verify-signoff` re-hashes them.
`signoff --sva-waiver FILE.json` records a non-goal with a reviewer, reason and
machine-readable alternative procedure (a bare `OUT_OF_SCOPE` never passes a
required gate). See [`docs/SIGNOFF.md`](docs/SIGNOFF.md) for both schemas.
This is the path for **real RTL assertions** and for complex SVA that the
direct subset does not model (unbounded sequences, multi-clock/CDC,
four-valued semantics, deep BMC/PDR): an external tool (e.g. SBY) proves the
real assertions and rtllink hash-binds its result, without lowering them to
Lean. It is hash-bound external proof evidence, not a direct proof by rtllink.
The step-by-step procedure and hybrid policy are in
[`docs/guides/sva-specifications.md`](docs/guides/sva-specifications.md).
Role boundaries: X/Z is handled by `xcheck` + `--triage` (not by two-valued
Lean models), SVA by the direct bounded subset or `--sva-evidence`, and
timing/STA is external to rtllink with no timing evidence schema/binding
implemented yet (`--sva-evidence` is SVA-only).

`signoff --sva-lean RESULT.json` (issue #58) binds a **fixture** proof that
lowers a single-clock, two-valued SVA subset (`!p || q`, `p |-> q`, `##1`) into
Lean propositions with the emitter's own signal map. The theorem name, Lean
SHA-256, subset flags, signal map and an **antecedent-reach witness** are bound
into `body.evidence.sva_lean` with `TCB-SVA-LEAN`. When
`contract.signoff.sva_lean_required` is true, a missing or vacuous witness is
UNRESOLVED (exit 3), absent evidence is FAIL (exit 1), and a tampered proof /
witness is FAIL (exit 2); `verify-signoff` re-reads the files without running
Lean. This directly lowered subset fixture is **not** a proof of real RTL
assertions: multiple clocks, X/4-value, `$past` / `$stable` / `$rose` / `$fell`,
variable delays and `disable iff` are non-goals. Real RTL assertions instead go
through the external-evidence gate above (`--sva-evidence`), which is
independent and can be used alongside it. Details and limits are in
[`docs/SIGNOFF.md`](docs/SIGNOFF.md).

`rtllink spec --sva FILE --config design.toml [--json]` (issue #72) reads one
`.sv` / `.sva` file with `assume` / `assert` / `cover` properties and writes a
`bv_decide` spec, a vacuity witness and consequent-negation mutants plus a
machine-readable `audit/sva.json`. Issue #100 extends the accepted subset with
`p |=> q` (next-cycle implication, equivalent to `p |-> ##1 q`),
`$past(sig[,n])` with `n = 1|2` (default 1), `$rose(sig)`, `$fell(sig)` and
`$stable(sig)` in either operand. Issue #156 adds bounded fixed delays
`##N` (`N` in `0..8`) and bounded ranges `##[m:n]` (`0 <= m <= n <= 8`) on
`|->` / `|=>` consequents; a range is the finite disjunction
`∃ k ∈ [m, n]` over the consequent cycle, not an unbounded eventually
operator, and `|=>` adds its base delay 1. The 1–2 cycle history is expanded
into auxiliary `q1`/`q2` registers derived from the emitter's `step`-aligned
frames; the signal map is still `signoff.sva_signal_map` →
`emit_lean.PORT_ATOMS` with no second naming scheme. Limits: single clock,
two-valued ports, history bounded to 2 cycles, delay bounded to 8 cycles.
`disable iff`, unbounded/variable delays (`##[1:$]`, `##[*]`, `##[+]`, `##n`),
reversed or over-limit ranges, nested `##`, 4-value and multi-clock properties
still fail closed (exit 2). Issue #165 item 3 adds reusable boundary assumption
templates expanded into this same subset via repeatable `--assume-template
"NAME(ARGS)"` or optional `[sva] assume_templates` in `design.toml`:
`stall_stable(hold, ready)` (holds `hold` stable on every low-`ready` cycle; arbitrary-length stalls, no fairness),
`bounded_response(request, response, cycles)` (exact fixed bounded delay
`0..8`) and `fault_recovery_bounded(fault, recovered, cycles)` (bounded
recovery after a rising fault edge). Unknown/unsupported arguments and
unbounded liveness names fail closed (exit 2) with SBY + `--sva-evidence`
delegation; template use is recorded additively in `audit/sva.json` and
template-free outputs/digests are unchanged. For complex SVA / multi-clock /
4-value / large BMC/PDR, use SBY + `--sva-evidence` instead of extending this
subset. With `--config`, it also updates that
design.toml's `[lean] backend` to `"bv_decide"` (surgical rewrite, issue #86)
so the subsequent `audit` does not fail the axiom scan; `--no-update-config`
opts out and emits a warning (on stderr, and in the `--json` `warnings` field)
that `audit` requires `backend = "bv_decide"`. The generated `audit/sva.json`
digest and the audit/check exit codes are unchanged. Add `--verify` to
typecheck the generated `Spec.lean` now: a real `bv_decide` counterexample is
written to `counterexample.vcd` and reported under `verification` (exit 1),
while PASS / UNKNOWN / TIMEOUT write no waveform (exit 0 / 3). `rtllink audit --auto-mutants [--json]`
then injects mux-branch / comparison / mask / reset mutations into the pinned
netlist, writes `audit/mutants/auto_*.lean` and `audit/auto_mutants.json`, and
audits them with the usual exit codes. The generated mutants are
implementer-authored (`auto_`); no `indep_` mutant is created, so the
independent-author signoff requirement (#70) is unchanged. This is still the
single-clock, two-valued subset — it does not directly prove real RTL
assertions; attach external proof evidence with `--sva-evidence` for those. See
[`docs/DESIGN.md`](docs/DESIGN.md) §18,
[`docs/guides/sva-specifications.md`](docs/guides/sva-specifications.md) and
[`docs/SIGNOFF.md`](docs/SIGNOFF.md).

For a parameter sweep, declare `[matrix] configs = [{id, params, ...}]` in
`design.toml` and run `rtllink signoff-matrix <design.toml> --out-dir <dir>`
(`--json` prints one aggregate JSON object). Entries may override the netlist
(`image`, `sha256`, `module`) and additively the per-config generated model
(`model`, `gen_out`, issue #156 Task 3). It writes one
`<id>/signoff.json` + `<id>/report.json` per configuration and `matrix.json`,
then gates all of them: one FAIL or UNRESOLVED configuration fails the whole
matrix (exit 1); a config-level/integrity problem is exit 2. Every manifest
keeps the `signoff-v1` digest and the #47 / #51 / #53 bindings unchanged.
`rtllink verify-matrix <design.toml> --out-dir <dir>` re-verifies without Lean.
A committed real-RTL three-point `prim_fifo_sync` workflow example lives at
`tests/fixtures/prim_fifo_sync_matrix/`; its contract honestly limits the gate
to inventory/gen/crosscheck and makes no Lean equivalence or functional FIFO
claim for the sweep.

### CI dashboards: JUnit XML / SARIF (issue #74)

```bash
# advisory exports from report.json (and signoff.json when present)
./rtllink report examples/prim_fifo_sync/design.toml \
  --junit out.junit.xml --sarif out.sarif
./rtllink report examples/prim_fifo_sync/design.toml --json   # one JSON object
```

`report` reads the check report (default `<design dir>/report.json`, or
`--from PATH` / `--from -`) and, when available, the sibling `signoff.json`
(`--signoff PATH` overrides it). It writes a standard JUnit XML test suite and
a SARIF 2.1.0 log for GitHub Code Scanning. Four audit domains are visible in
both formats via the same stable ids:
`RTL0001` control FSM (`control-fsm`), `RTL0002` handshake (`handshake`),
`RTL0003` CDC boundary (`cdc-boundary`) and `RTL0004` X-optimism
(`x-optimism`); `RTL0000` carries the advisory pipeline/sign-off envelope.
SARIF `level` is `note` for PASS/SKIP, `error` for FAIL/ERROR and `warning` for
TIMEOUT/UNKNOWN; JUnit maps FAIL/ERROR/unresolved to `<failure>`/`<error>` and
SKIP to `<skipped>`. X/CDC triage records are projected as reviewed notes,
unreviewed warnings and real defects as errors.

These files are **advisory / 補助証拠**: the command only reads the two source
documents. It never changes `report.json`, `signoff.json`, the `signoff-v1`
digest, the gate or `pins.inputs` (`.sarif` files and `report.junit.xml` are
excluded from sign-off inputs). `--json` stays a single JSON object and the
exit code echoes the source report's 0/1/2/3 (bad input is exit 2). See
[`docs/SIGNOFF.md`](docs/SIGNOFF.md) for the full mapping table.

### Second-image equivalence (opt-in, epic #14 S3)

`rtllink equivalence <design.toml> [--against NETLIST_JSON] [--json]` compares
the pinned image with a second, independently built image of the **same RTL and
parameters** at the observation boundary (output port bits and register next
states). No Yosys verification is claimed, and no second image is discovered
automatically: without `--against` the result is a visible `SKIP`. An
unsupported cell or a malformed interface is `UNSUPPORTED`/`FAIL` (exit 1), not
a silent pass; sampling is not exhaustive unless `exhaustive_limit` covers the
space. `--json` prints one JSON object. `signoff --equivalence RESULT.json`
attaches the digest-bound result as additive evidence without changing the
`signoff-v1` gate; it must come from the same `design.toml` (image SHA/module
are checked, mismatch is exit 2). The reusable detector is the `rtllink.equivalence` API. The
two bundled `prim_arbiter_wide` images have different parameters and are never
compared. SVA stays out of scope in v1 except for the hashed external evidence
and the small direct-Lean fixture subset described above; the coverage
procedure and the roadmap are in [`docs/SIGNOFF.md`](docs/SIGNOFF.md).

`signoff --lean-equiv RESULT.json` (issue #62) binds a kernel-typechecked
`GenA.step ~ GenB.step` theorem, its Lean file SHA, the two image SHAs and the
transformer TCB into `body.evidence.lean_equivalence`; a contract declaring
`signoff.lean_equivalence_required` makes missing/mismatched/missing-theorem
evidence fail the gate, and `verify-signoff` re-reads the file instead of
running Lean. The equivalence evidence shipped with the **remaining two**
bundled examples (`prim_fifo_async` and `skid_buffer_x`) is still a
**fixture** (the same JSON emitted twice): it is recorded as
`proof_kind: "fixture"` and shown as a note, and no real independent-image
equivalence is claimed for those two.
`examples/issue101_counter`, `examples/prim_fifo_sync`,
`examples/prim_arbiter_ppc` and `examples/prim_arbiter_wide` are the graduated
independent-image cases:
`issue101_counter` pins two independently built images of one unmodified 4-bit
counter (Yosys `read_verilog -sv` and yosys-slang `read_slang`) and proves
`init`, `step` and `out` equal in the Lean kernel with `decide`;
`prim_fifo_sync` pins two unmodified images from different Yosys/slang flows
and proves the full 21-bit `init` / `step` / `out` equivalence in the kernel;
`prim_arbiter_ppc` pins two unmodified `N=4`/`EnDataPort=0` images from
different Yosys/slang flows and proves all-mask/all-input `init` / `step` /
`out` equivalence; `prim_arbiter_wide` pins two unmodified
`N=4`/`EnDataPort=1`/`DW=8` images and proves all-mask/all-input
`init`/`step`/`out` equivalence (see above). All four record
`proof_kind: "independent-image"` under a required gate. See
[`docs/SIGNOFF.md`](docs/SIGNOFF.md) for the scope and non-goals.

`signoff --bv-decide-proof RESULT.json` (issue #63) binds the large-block proof
strategy: control/data atom separation, copy splitting, per-cone `bv_decide`
(SAT + LRAT) obligations, theorem names, the Lean file SHA-256, generated axiom
names and their attestation, plus `TCB-BV-DECIDE`. The Python sampling
crosscheck is explicitly labelled **advisory / 補助証拠** and is never an
exhaustiveness claim. A contract declaring `signoff.bv_decide_required` makes
the evidence a gate input; `verify-signoff` re-reads the files instead of
running Lean. The proof shipped in CI is the small N=4 fixture, not a large-block result;
`scripts/bvdecide_large.py` generates **opt-in real evidence** from a placed
netlist or generated Lean model (theorem names, Lean bytes SHA-256, generated
axiom names, strategy, cell count and wall time), defaulting to a dry run and
only running Lean with explicit `--execute`. CI keeps the lightweight fixture;
the real large-scale run is a manual opt-in documented in
[`docs/SIGNOFF.md`](docs/SIGNOFF.md), which also lists the details and limits.

The process-backend audit typechecks vacuity + mutants in parallel. The worker
count is set by `--audit-jobs N` on `audit` / `check`, `RTLLINK_AUDIT_JOBS` or
`[audit] jobs` (in that priority order); unset, it is
`min(files, CPUs, 8)`. The accepted range is `1..32` — an invalid value is a
configuration error (exit 2), never an UNKNOWN proof result. The effective
count is recorded as `audit_jobs` / `audit_jobs_source` in the process-backend
audit detail (`cli`, `env`, `design.toml` or `default`). `RTLLINK_AUDIT_JOBS=1`
or `--audit-jobs 1` gives the serial baseline used for A/B checks. The
`lean-meta` backend loads the environment once in a single process and does
not use this setting.

`RTLLINK_AUDIT_AB=1 python3 -m unittest tests.test_audit_ab -v` runs the opt-in
real A/B: both backends typecheck all five examples and must agree on
`pass` / `status` / `vacuity_ok` / `mutants_killed` / `mutants_evaluated` /
`mutants_unknown`, per-mutant status/killed/exit_code and the CLI exit code.
It is skipped by default because it typechecks each example twice;
`RTLLINK_AUDIT_AB_EXAMPLES=prim_fifo_sync,...` narrows a slow run. Results and
wall-clock benchmarks are recorded on issue #4, not in a committed design doc.

Every CLI failure is reported as one canonical `error: ...` line on stderr;
raw tracebacks are suppressed unless `RTLLINK_DEBUG=1` (the canonical line is
still printed first). Bad input or arguments — including `Refusal`, broken
JSON and unreadable declared files — exit 2, while output I/O and engine
failures exit 1. The same message is used by the single command and by the
ERROR step in `check` / `report.json` / `report.md`; a config-error step makes
the report exit 2 (`error_kind` records `config` vs `runtime`).

## `design.toml`: explicit selectors

`design.name` is a **display label only**: report titles and (by default) the
crosscheck target use it, but it never selects an emitter or a netlist module.
Behaviour is chosen by three required keys:

```toml
[design]
name = "acme_fifo"              # any non-empty label, e.g. with '-'
emitter = "fifo_d2"             # fifo_d2 | arbiter_ppc_n4 | fifo_async_d4_w8
                                # | arbiter_wide | skid_x | generic | none
top = "prim_fifo_sync"

[netlist]
image = "data/prim_fifo_d2_w8.json"
module = "prim_fifo_sync"       # module name in the Yosys JSON
sha256 = "7be1fd1f..."

[gen]
out = "gen/PrimFifoD2.lean"     # relative to the design.toml directory

[lean]
model = "../../lean/RTLLink/Spec/Gen/PrimFifoD2.lean"  # read-only reference
```

An unknown or missing `emitter`, or a `netlist.module` that does not match the
emitter, is a configuration error (**exit 2**) — there is no fallback to the
FIFO emitter and no rewrite of the bundled models. `emitter = "none"` accepts
any valid module name and makes `gen` a SKIP (no file written); its `inventory`
is a generic census/SHA/registers/clocks/undriven report with no known law
applied. `[crosscheck] target = "none"` skips crosscheck; an unknown target
fails rather than passing silently.

`emitter = "generic"` accepts any module name and mechanically lowers standard
Yosys cells to Lean 4 `BitVec` `step` / `out` / `init` (no closed-form law and no
benchmark pin). It covers a single clock, two-valued nets and standard cells;
blackboxes become abstract inputs (their string parameters are accepted), while
unknown cells, x/z, multiple clocks, multi-driven or undriven nets and
combinational cycles are refused with exit 2. Its independent crosscheck always
runs — even if `[crosscheck] target = "none"` is left from `init` — because a
generic design has no frozen contract to fall back on. `[crosscheck] vectors`
sets the probe count, capped at 32, and `[crosscheck] seed` seeds the probe
generator. `[crosscheck] words_per_probe` (default 0) optionally limits one Lean
probe to N output `#eval` words (`1` gives one word per subprocess); `0` keeps
one subprocess per vector. Both `vectors` and `seed` are used even without
`[crosscheck] exhaustive_limit`, so this
path emits no "no effect in exhaustive mode" warning. Only `design.emitter` and
`crosscheck.target` (default `design.name`) select this path: `module_dict()`
always passes target/name, so `design.top = "generic"` alone does not suppress
the warning. See `docs/DESIGN.md` §17 for the exact cell list and limits.

`check --skip-crosscheck` is a **complete skip**: neither the crosscheck step
nor the copy inside audit runs. Both `report.json` entries (the crosscheck step
and `audit.detail.crosscheck`) record `status=SKIP`, `skipped=true`, `ran=false`,
`pass=null` and `excluded_from_pass=true`; `report.md` shows `crosscheck` as
`SKIP` with `ran=False`. Audit still runs all other checks and may PASS, but
crosscheck is **excluded from the PASS condition**. The usual
`exit == 0 && summary.TIMEOUT == 0 && summary.UNKNOWN == 0` sign-off therefore
holds for a scope **without crosscheck**; if crosscheck is mandatory, also check
that the crosscheck step is not `SKIP` (i.e. its `detail.ran == true`). Real
FAIL / TIMEOUT / UNKNOWN results are never masked. `rtllink audit` alone has no
`--skip-crosscheck` flag and still runs crosscheck as before.

`[gen] out` is resolved with `Path.resolve()` and must stay inside the design
directory and outside the repository's `lean/` tree; the same guard is applied
before `gen`, `gen --check` and the `check` pipeline, so a symlink or `..`
cannot redirect output into the bundled models.

`sha256` / `yosys` / `pipeline` may carry the sentinel `"unpinned"` (written by
`rtllink init`, filled by `rtllink synth`). `rtllink doctor` accepts unpinned
designs and tells you to synth them; `inventory`, `gen`, `crosscheck` and
`check` refuse them with exit 2. See `docs/DESIGN.md` §12 for the full contract
inherited by `init` / `synth`.

### `design.toml` keys with limited or no effect

Five keys used to be parsed but never reached `crosscheck.run()` / `audit.run()`.
Their current status is:

| Key | Status | Effect |
| --- | --- | --- |
| `[crosscheck] exhaustive_limit` (default unset) | opt-in | Positive threshold on the vector-space size. When unset, or when the space is at most the limit, every product loop stays exhaustive and byte-identical. Above the limit the hybrid search below is used. |
| `[crosscheck] vectors` (default 2000) | passed through; hybrid or generic | Passed via `module_dict()`. On the generic path it is the **probe count** (capped at 32; see §17.3); otherwise it is consumed only when `exhaustive_limit` enables hybrid selection, where it is the **LCG draw count**, not the number of unique vectors checked (`selected` / `random_selected` below). Exhaustive checks stay byte-identical; a non-default value warns only on non-generic targets while the limit is unset. |
| `[crosscheck] seed` (default 1) | passed through; hybrid or generic | Same as `vectors`: seeds the reproducible 32-bit LCG of hybrid mode, or the generic probe generator, and is effective even with no `exhaustive_limit` on the generic path. A non-default value warns only on non-generic targets while the limit is unset. |
| `[crosscheck] words_per_probe` (default 0) | generic only | Non-negative integer: `0` keeps one Lean subprocess per vector; `N > 0` limits each probe to N output words (`1` = one `#eval` per subprocess). `vectors` / `checks` and the single-JSON contract are unchanged. A 30-cell netlist can still OOM with one word; prefer the word-level `bv_decide` route (docs/DESIGN.md §17.4). |
| `[audit] max_mutants` (default 64) | active | Caps the number of mutant files evaluated. `<= 0` is a config error (exit 2). |
| `[audit] vacuity_traces` (default 3) | deprecated, warns when non-default | Vacuity traces are fixed by the crosscheck target; changing this number does not add traces. Use 3. |
| `[audit] emit_templates` | removed, ignored | No longer emitted by `rtllink init` or documented in the schema. Bundled designs still carry it for compatibility, so it is parsed but ignored: `audit` writes no files. |

The `max_mutants` cap only engages when more than 64 mutants are on disk. It
picks them round-robin by author (`implementer` / `indep_`) instead of by
filename, and only then adds `mutants_total_on_disk`, `mutants_limit`,
`mutants_capped=true` and a `; mutants capped N/M (scope-reduced)` suffix to the
report. The kill-rate denominator is then the capped set, **not** every mutant
on disk, so a cap is never a sign-off shortcut. Bundled examples have 3–6
mutants and are unaffected.

Warnings are diagnostics, not steps: they never change `summary`, sign-off or
exit codes (0/1/2/3). Human-mode commands print one `warning: ...` line per
diagnostic on stderr at the end of a non-error run; `--json` prints none on
stderr and adds a top-level `"warnings": [...]` field to its single JSON object
(`check --json` shares it with `report.json`).

## New block workflow

```bash
./rtllink init my-block                 # my-block/ with a stub RTL and a TODO contract
./rtllink doctor my-block/design.toml   # config is valid; note says UNPINNED
./rtllink synth my-block/design.toml    # writes my-block/data/my_block.json and pins 4 keys
./rtllink check --no-write my-block/design.toml
```

`--no-write` runs `gen` in `--check` mode: it does **not** rewrite the
generated Lean model, but `report.json` / `report.md` are still written (the
help text says so explicitly; this is unchanged from earlier releases). To
write nothing, use `--no-write --no-report`; to get JSON on stdout with no
files at all, use `--json --no-report`. These flags cover the generated model
and the two report files only — diagnostic VCD counterexamples from `xcheck`
are still written when enabled.

`init` normalises the directory name into a SystemVerilog identifier
(`my-block` → `my_block`); `design.name` stays the display label. An explicit
`--top` must already be a valid identifier. `init` never overwrites existing
RTL / data / contract / audit files, even with `--force`, and refuses a target
inside the repository's `lean/` tree (exit 2).

| Stage | Command | Expected result |
| --- | --- | --- |
| 0 | `init my-block` | `design.toml`, `Spec.lean`, `rtl/`, `data/`, `contract.json`, `audit/`; no `gen/*.lean` |
| 1 | `doctor design.toml` | exit 0 when core tools are present; note contains `UNPINNED` |
| 2 | `synth design.toml` | image written + `netlist.module/sha256/yosys/pipeline` pinned; exit 0 (exit 1 if Yosys is missing) |
| 3 | `inventory design.toml` | generic census (`generic=true`, `laws_applied=[]`); exit 0 |
| 4 | `gen design.toml` | `emitter=none` → `gen SKIP`, no file written; exit 0 |
| 5 | `crosscheck design.toml` | `target=none` → SKIP; exit 0 |
| 6 | `audit design.toml` | `enabled=false` → not run; exit 0 |
| 7 | `check --no-write design.toml` | **1 PASS + 4 SKIP**, exit 0, `TIMEOUT=0 UNKNOWN=0` |
| 8 | `audit --auto-mutants design.toml` | writes `audit/mutants/auto_*.lean` + `audit/auto_mutants.json`; implementer-authored, no `indep_` mutant |
| 9 | edit `contract.json`; add reviewer `indep_*.lean` | fill in the `signoff` / `non_claims` TODOs from `init` and place at least one reviewer-authored `audit/mutants/indep_*.lean` mutant |
| 10 | `check --json --no-report \| signoff design.toml --from - --gate` then `verify-signoff` | exit 0 / `PASS` once the declared steps, non-claims and independent mutants agree; FAIL reasons print `hint:` lines naming the key/file to fix |

Stages 3–7 before `synth` exit 2 with a `synth` hint. The new block's
`1 PASS + 4 SKIP` is different from the five bundled examples' `4 PASS + 1 SKIP`
(inventory + gen + crosscheck + audit PASS; xcheck SKIP). When you later set a
known `emitter`, also fill in `[crosscheck] target`, enable audit and provide
real vacuity / mutant files before re-running `check` — an audit with no real
witness fails closed rather than passing vacuously. See `docs/DESIGN.md` §13.

Stage 9 in detail: `init` leaves `contract.json` with TODO placeholders rather
than silently relaxing the gate. Replace `signoff.required_steps`,
`signoff.skipped_steps` (each SKIP needs a real reason),
`signoff.required_independent_mutants` and `non_claims[]` before signing off.
`auto_*` and `sva_*` mutants are implementer-authored and never satisfy the
independent-author requirement; a reviewer must add `indep_*.lean` (or the
contract must explicitly declare `0` with alternative evidence). Common FAIL
reasons (`mutants_independent_missing`, `non_claims_empty`, `undeclared_skip:*`)
now print `hint:` lines pointing at those exact keys and files.

### Supported directory layouts (issue #85)

`init` works both inside the rtllink checkout and in a standalone project.
Repositories are discovered from `design.toml` upwards by `lean-toolchain` +
`pyproject.toml`. Sign-off hashes local RTL relative to an **inputs root**,
separately from the tool checkout that supplies `.lake` / `lean` / tool pins:

- **Inside the checkout** (`examples/<name>/`): the inputs root is the checkout
  root, as before. Frozen hashes, `scripts/build-*.sh` and `external/` pin
  paths keep their historical meaning and digests.
- **Standalone project** (no rtllink markers above `design.toml`): the inputs
  root is the directory containing `design.toml`. Sources, shims, include
  dirs, patch/frozen files and build scripts are hashed there, while the tool
  checkout's `.lake` / `lean` are still used for crosscheck and tool pins. You
  do not need to copy your RTL into the checkout or add rtllink markers to your
  project.
- **Explicit override**: add `[signoff] inputs_root = "rtl"` to design.toml to
  hash inputs relative to a subdirectory (relative to the design directory;
  absolute paths and `..` escapes are refused). With an explicit root,
  `design.sources` / `shims` / `include_dirs` (and file lists) are also read
  relative to it, and `synth` runs from there, so the example becomes
  `sources = ["sat_cnt.sv"]`, `shims = ["prim_util_pkg.sv"]`,
  `include_dirs = ["."]` for RTL kept in `<project>/rtl/`. Paths such as
  `[netlist] image`, `[gen] out` and `audit.contract` stay design-relative.

The #47 binding is unchanged: generated artifacts (`gen/`, `.lake/`, `build/`,
`report.*`, `signoff.json`, VCDs, SARIF/JUnit exports) are never inputs; a
changed RTL invalidates the manifest (`config:input_hash_mismatch`, exit 2);
`frozen_hashes` cannot be re-blessed by regenerating; and symlinks / `..`
cannot resolve an input outside the chosen inputs root.

To switch a freshly initialised block to the generic emitter:

```bash
# my-block/design.toml, after init:
emitter = "generic"             # was "none"; new file is written to [gen] out
[crosscheck]
target = "generic"              # was "none"; independent JSON-vs-Lean evaluation
```

Keep `[gen] out` / `[lean] model` pointing at `gen/<Module>.lean` (the `init`
template already does). Run `rtllink synth` first to pin `netlist.sha256` /
`yosys` / `pipeline`, then `rtllink gen` and `rtllink check`. The generated
Lean is a mechanical model only: audit still needs a real `contract.json`,
vacuity witness and mutants before sign-off, and the first scope refuses
multiple clocks, x/z and non-standard cells. A shared `.lake` cache with
`LAKE_JOBS=1` is enough for the Lean typecheck; no Yosys binary is needed if
the pinned image is present.

### Don't-care normalisation before `gen` (issue #115)

An RTL with partial assignments (for example an `always @*` that leaves a
branch unassigned) produces `x` connections in the Yosys JSON. The generic
emitter refuses `x`/`z` fail-closed, so normalise at `synth` time:

```toml
[design]
emitter = "generic"
setundef = "zero"       # default "none"; only "zero" adds the normalisation
```

```bash
./rtllink synth my-block/design.toml
# recorded netlist.pipeline: ...; flatten; setundef -zero; opt_clean; write_json ...
./rtllink inventory my-block/design.toml
./rtllink gen my-block/design.toml
```

For a one-off run, `./rtllink synth --setundef-zero my-block/design.toml`
does the same without editing `design.toml`. With the default `setundef =
"none"` the Yosys script and the resulting image are byte-identical to the
previous behaviour, so the bundled examples keep their digests and gates.
`[netlist] pipeline` is a *recorded* regeneration recipe, not an executable
override: running arbitrary text could redirect `write_json` and break the
atomic image replacement, the SHA pin and sign-off, so `synth` always uses its
own script. See `docs/DESIGN.md` §17.5 for the exact contract.

### Field RTL file lists and blackboxes (issue #75)

An existing simulator file list can be used directly instead of copying its
source names into `design.toml`:

```toml
[design]
emitter = "generic"
top = "pulse_ctrl"
# Either keep the site's `-f filelist.f` line in sources:
sources = ["-f ../vendor/rtl/filelist.f"]
# ...or point at the file explicitly (a string or an array):
filelist = "rtl/filelist.f"
defines = { PULSE_WIDTH = "8" }   # explicit TOML values win over the list
blackbox = ["sram_1rw"]           # only this non-$ cell may be abstracted
```

`+incdir+a+b` / `-I` / `-y` become `include_dirs`, `+define+NAME=VALUE`
(bare `NAME` means `1`) and `defines`, and `.v` / `.sv` / `.vh` / `.svh` /
`-v <file>` entries become `sources`. Nested `-f` lists are expanded; paths
are resolved relative to the file list that mentions them and normalised back
to design-relative paths, so the existing sign-off input pins still work.
Duplicate entries are removed, explicit TOML values come first, and defines
reach Yosys as `-D NAME=VALUE`. Missing inputs, file list cycles, excessive
nesting and malformed `+define+` names are configuration errors (exit 2).
Unrecognised simulator switches are ignored and reported once in the
`warnings` field / human stderr.

With `blackbox = ["sram_1rw"]` only the declared non-`$` cell types become
abstract `Input.abstract_*` fields; an undeclared non-`$` cell is refused
(exit 2). Leaving `blackbox` out keeps the earlier behaviour of abstracting
every non-`$` cell. `$sdff` (synchronous reset) and `$dffe` (enable) are
lowered by the generic emitter as before; for the combined `$sdffe` /
`$adffe` cells the reset now correctly takes priority over an inactive
enable, in both the emitter and its independent crosscheck.

A two-file RTL file list fixture with `$sdff` / `$dffe`, an `sram_1rw`
blackbox fixture and the full `init → synth(mock) → gen → check --json` flow
are covered by `tests/test_issue75.py`.

### Docker / devcontainer (issue #75)

`Dockerfile` and `.devcontainer/devcontainer.json` define one environment
with yosys-slang (OSS CAD Suite 2025-01-20), Lean 4.36 / mathlib and an
editable rtllink install:

```bash
docker build -t rtllink:dev .
docker run --rm -it -v "$PWD:/workspaces/rtllink" rtllink:dev
./rtllink doctor examples/prim_fifo_sync/design.toml
```

In VS Code, open the repository and choose **Reopen in Container**; the
devcontainer builds the same image and prepares the mounted workspace's
`.lake` cache. **Build status: unverified** — the Docker daemon available in
the development environment could not see the worktree path, so
`docker build` was attempted but could not read the Dockerfile/context. The
Dockerfile and these usage instructions are provided without a successful
image build; check the pinned OSS CAD Suite tag against your platform before
relying on it.

#### GHCR prebuilt image and release steps (issue #102)

`.github/workflows/docker-ghcr.yml` builds this Dockerfile and pushes
`ghcr.io/kyama17/rtllink:<tag>` plus `:latest` on a `v*` tag (or manual
dispatch). When that workflow has completed, the environment is one pull away:

```bash
docker pull ghcr.io/kyama17/rtllink:v0.5.14
docker run --rm ghcr.io/kyama17/rtllink:v0.5.14 \
  rtllink check /opt/rtllink/examples/prim_fifo_sync/design.toml
```

The image also accepts a bind mount at `/workspaces/rtllink` for your own
standalone project (the devcontainer layout).

Use an immutable version tag instead of `:latest` for reproducible sign-off;
pin the image digest in CI if you need byte-level reproducibility. `.dockerignore`
keeps `.lake/`, `.git/` and generated reports out of the build context.

**Release checklist (documented, not executed here):** bump the version
declarations, update `docs/RELEASE_NOTES.md`, merge to `main`, then push a `v*`
tag. The tag triggers the PyPI and GHCR workflows above. No credentials are
checked into this repository: PyPI uses OIDC trusted publishing from the
`pypi` environment, GHCR uses `GITHUB_TOKEN` with `packages: write`. **No
publication has been performed while adding these workflows** — there was no
tag, no PyPI trusted-publisher registration and no authenticated registry
session. The workflows and these instructions are the deliverable; verify each
first release from the Actions run pages.

## Frontend: `yosys` vs `slang`

`frontend = "slang"` loads `slang.so` (`yosys -m <plugin> -p 'read_slang
--std 1800-2017 -y <dir> ...'`) and parses unmodified SystemVerilog.  In
particular the `prim_util_pkg` `vbits` shim, the storage-flattening patch and
the arbiter `data_i` shim are unnecessary under slang.  The checked-in images
were produced by the documented Yosys 0.71 shim flow, so **a slang-generated
netlist is a different image**: its SHA-256/census must be re-pinned before it
replaces a reference.  Both M1 examples declare `frontend = "slang"` to
exercise the driver while consuming their pinned shim-flow images in CI.
Parameter elaboration through `chparam` after `read_slang` is known to be
fragile; verify it for a new block before re-pinning.

## What the proofs cover

The generated model `RTLLink.Spec.Gen.PrimFifoD2.GState/step/out/init` is
checked against all 128 concrete control assignments of the pinned netlist
(the payload and storage are symbolic).  The Lean link
`RTLLink.Spec.PrimFifoLink` proves, under the reachability invariant
`primFifoInv`, that the generated step and output equal the hand-written
shallow FIFO model, whose trajectory abstracts to the list-based
`RTLLink.Protocol.fifoCircuit`.

`audit` runs the vacuity witness (empty / full / both-handshakes / wrap
states), requires every checked-in mutant to fail typechecking, verifies the
netlist against an independently written simulator in exact arithmetic, and
checks that no `axiom` / `native_decide` / `bv_decide` leaked into the model.

The M1 blocks add the arbiter link (`RTLLink.Spec.PrimArbiterPpcLink`,
`RTLLink.Spec.ArbiterLiveness`) and the dual-clock CDC link
(`RTLLink.Spec.PrimFifoAsyncModel`, `RTLLink.Spec.CdcFifoAsync`), each with its
own vacuity witnesses and mutants.

M2 ports Paper 8 into `RTLLink.XFreeRefinement` (four-valued tables and scoped
`XFree`), `RTLLink.XOptimismCheck` (4-point `Dom`/`gamma`, `muxA`) and
`RTLLink.XVal` (stateful `XState`, sticky `xStep`/`xRun`, `xDet`, `xMux`).
`rtllink xcheck` independently enumerates the finite four-valued state space of
the `skid_buffer_x` stateful-X contract (7,344 checks) and emits
`xcheck_counterexample.vcd`: reset sets the register to X, one step clears
`underRst`, and an X select over two equal known branches is X-free while the
detector conservatively reports `top`.  That false positive is an expected
over-approximation, not a failed check; `--sabotage` flips the `mux4` X/Z-select
behaviour and must make the checker fail (19 failures, exit 1). This is a
bounded contract check, not a general RTL X/Z model checker, and it stays
separate from the two-valued Lean equivalence proofs. Timing/synthesis is
external to rtllink; `signoff` has no timing/STA evidence schema yet, and
`--sva-evidence` is SVA-only.

Non-claims: the claims are about the **adapted** netlists (flat storage array +
`vbits` shim, arbiter/data shims, `prim_flop_2sync` shim), not byte-identical
upstream compiles; `clr_i = 1`, `Pass = 1`, symbolic `Depth`/`Width`, the first
`under_rst` cycle, timing/synthesis and X/Z are out of scope.

### Hybrid crosscheck (`[crosscheck] exhaustive_limit`)

By default every product-shaped crosscheck loop enumerates its whole vector
space. Setting `[crosscheck] exhaustive_limit` to a positive integer opts into
a hybrid search: when `space = Π len(dim)` exceeds the limit, the checker uses
boundary values (0, 1, all-ones, MSB/LSB-only, one-dimensional skews and the
frozen killing witnesses) plus `vectors` draws from a pinned 32-bit LCG seeded
by `seed`. No `random.Random` is used, so the sequence is stable across Python
versions. `prim_fifo_async`'s BFS and the four-valued `xcheck` have no finite
product dimensions and keep their original loops.

**`vectors` is the number of LCG draws, not a coverage count.** Repeated draws
and vectors already supplied by the boundary/witness set collapse, so the
reported `selected` (unique vectors actually checked) is much smaller than
`vectors` on a small space; `random_selected` counts only the draws that added
a new vector (`selected == boundary_count + random_selected`). For example,
with `space=384` and `vectors=2000` the result is about 385 unique vectors, not
2000. These three numbers are all reported so a large `vectors` cannot be
mistaken for full coverage.

**Boundary patterns are int-dimension only.** The `0 / 1 / all-ones /
MSB-only / LSB-only` candidates are added only to dimensions whose values are
non-negative ints (bool excluded); opaque dimensions such as the FIFO's
`(w, r)` pointer pairs keep only their first and last elements. The frozen
killing witnesses are added separately and deliberately include data outside
the declared product domain (e.g. `0x3C` / `0xAA` are not among the declared
`payloads`, and `(0, 3)` is outside the invariant-relative `pairs`). That is
extra coverage, so `selected` may exceed `space`. Both facts are also spelled
out in the hybrid `notes` shown by `crosscheck --json` and `report.md`.

**Exhaustiveness does not come from this Python search.** It rests on the Lean
`bv_decide` proof (SAT + LRAT, checked by the kernel). The Python crosscheck is
a counterexample detector over the selected vectors: `pass=true` means only
"no counterexample among these vectors", not "the whole space is proved".
Hybrid results record `mode`, `space`, `exhaustive_limit`, `vectors`,
`selected`, `random_selected`, `seed`, `boundary_count` and `exhaustive=false`
in `crosscheck --json`, the `check` report and `report.md`; exhaustive results
keep their exact old key set.

### Opt-in scale bench (issue #2)

`python3 scripts/bench_scale.py --n 8` (or `--all`) is a standalone, stdlib-only
synthetic netlist generator. It prints a pinned SHA-256 together with cell, cone
and projected-check aggregates for N in {8, 16, 32, 64, 128}; `--out DIR` writes
the canonical JSON images. It never runs `rtllink check`, Lean or Yosys and is
**not part of sign-off**. `--measure` is opt-in: it evaluates the generated
N=8..128 images with the stdlib Python evaluator (`--vectors` samples, default
32), compares against the closed-form gold, and records wall time, peak RSS
and measured checks in `docs/benchmark_scale.md` when given
`--out docs/benchmark_scale.md`. The projected `checks`, SHA pins and the
sign-off condition are unchanged. See [`docs/DESIGN.md`](docs/DESIGN.md) §15.

### Control/data classification (issue #2)

`emit_lean.py` names each port's class explicitly (`req_i`, `sel_i`, `rst_ni`,
`ready_i`, register Q and the helper word are control; `data_i` / `data_o` are
data) and refuses unknown ports. A `role="control"` AST can never reach a data
atom; `rtllink.cones` reports `control_atoms` / `data_atoms` per cone and
refuses a data atom in any control cone. The generated Lean model, emitter
checks and the original cone values are unchanged. The `alpha`-parameterised
Lean payload split remains a design item; see the
[issue #2 design comment](https://github.com/kyama17/rtllink/issues/2#issuecomment-7489178500).

## Dogfooding rtllink (issue #102)

Three independent RTL projects under `tests/fixtures/dogfood/` exercise the
generic emitter, SVA lowering and the blackbox boundary without touching the
bundled examples or their sign-off digests:

| Project | Shape | What it stresses |
| --- | --- | --- |
| `axi_lite_slave` | multi-cycle FSM + 4-bit register map | address/phase decode, register write, ready gating |
| `spi_ctrl` | SPI-style shift register + byte-load FSM | shift/load mux, multi-cycle state, comparison |
| `sram_memctrl` | memory controller around an SRAM blackbox | `design.blackbox`, abstract `$mem`-style output boundary |

Each project is copied into a **temporary directory outside the checkout** and
the whole CLI chain is run in order (`tests/test_issue102.py`):

```bash
rtllink init <tmp>/<project> --top <top>
# place the fixture RTL, contract, SVA, independent mutant and pinned image
rtllink synth <project>/design.toml
rtllink spec --sva <project>/spec.sva --config <project>/design.toml
rtllink audit <project>/design.toml --auto-mutants
rtllink check <project>/design.toml
rtllink signoff <project>/design.toml --gate
rtllink verify-signoff <project>/signoff.json
```

Every step must exit 0; the audit uses the real Lean kernel (vacuity witness
passes, every SVA / auto / independent mutant fails), `check` compares the
emitted model with an independent Python netlist evaluator, and `verify-signoff`
recomputes the `signoff-v1` digest without Lean. The contract declares the
`xcheck` step as a non-target SKIP with a machine-readable reason.

The netlist images are checked-in deterministic Yosys-JSON fixtures generated
by `tests/fixtures/dogfood/gen_netlists.py`, each with a pinned SHA-256. CI has
no Yosys binary, so `synth` is exercised through a hermetic `yosys` test double
that places the fixture image at the `write_json` target; the rest of the CLI
runs unchanged. The double is **only** a test fixture — never installed or
put on PATH by the package or workflows. To make a real external-RTL claim,
replace the fixture image with a Yosys/yosys-slang build and re-pin
`netlist.sha256`; see
[the issue #102 plan](docs/plans/issue-102-dogfood-dist.md).

## Current verification

| Example | Cells | Emitter bit checks | Independent cross-check | Mutants killed |
| --- | ---: | ---: | ---: | ---: |
| `prim_fifo_sync` | 49 | 128 | 3,884 | 5/5 |
| `prim_arbiter_ppc` | 18 | 56,320 | 38,270 | 5/5 |
| `prim_fifo_async` | 59 | 5,392 | 598 | 4/4 |
| `skid_buffer_x` | 32 | — (`gen` SKIP) | 7,344 | 6/6 |
| `prim_arbiter_wide` | 22 / 26 | 2 images, word-level bit checks | 62,744 | 5/5 (2 independent) |

All five `rtllink check` runs exit 0 (4 PASS + 1 SKIP) on a Lean-built
checkout; `make check-all` runs them together.  `signoff --gate` is green for
four examples out of the box; `skid_buffer_x` needs the `--triage` review
record above. The wide arbiter's five killed mutants include two reviewer
authors' `indep_*.lean` mutants; the Python crosscheck is an independent
evaluator but implementer-authored. `lake build` and the unittest suite pass.

## Repository layout

```
lean/RTLLink/       Lean library (machine, cells, protocol, FIFO link, generated model)
cli/rtllink/        Python CLI package
examples/           design.toml + RTL + pinned netlist + audit files per block,
                    with gen/*.lean local copies of the reference models
tests/              stdlib unittest / pytest-compatible regression tests
docs/DESIGN.md      design and milestone notes
scripts/            netlist image regeneration (requires Yosys 0.71)
```

M3 adds the word-level `BitVec` emitter for the pinned 22-cell and 26-cell
arbiter images, the delayed cone-expansion tactic `RTLLink.Reduce`
(goal-local memoisation, projection-first head reduction, kernel-checked
`replaceTargetDefEq`), the `bv_decide` bridge
(`RTLLink.BVDecideBridge` + arithmetic lemmas) and a `backend = "bv_decide"`
option.  The audit explicitly allows the backend's generated LRAT axioms but
still rejects `native_decide` and hand-written custom axioms.

Milestones: M0 (vertical slice) → M1 (arbiter, async FIFO, `yosys-slang`) →
M2 (Stateful X `xcheck` + VCD) → **M3 (`BitVec` / `bv_decide` scale-up;
current)**.

Licensed under Apache-2.0 (`LICENSE`). Ported SilicaMine code retains its MIT
notice in `NOTICE`; OpenTitan RTL under `external/opentitan/upstream/` is
Apache-2.0.
