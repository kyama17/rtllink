# Bundled Examples

The repository ships six verification examples under `examples/` (each with its own `design.toml`, RTL, pinned Yosys JSON image, `Spec.lean`, `contract.json`, vacuity witness, and mutants), plus three standalone dogfooding fixtures under `tests/fixtures/dogfood/`.

The handwritten numbers below (cell counts, check counts, mutant counts) are verified against the examples themselves: `python3 scripts/check_doc_numbers.py` aggregates `examples/*/report.json` when present (CI runs `rtllink check` first) and otherwise recomputes the same quantities without Lean, and `tests/test_issue126.py` enforces the comparison in CI. Update a number here only together with the example change that causes it.

---

## Core bundled examples

### `prim_fifo_sync`

Adapted OpenTitan synchronous FIFO (`Depth = 2, Width = 8`).

- **Pipeline**: `inventory → gen → crosscheck → audit` (`49` cells, `128` emitter bit checks, `3,884` crosscheck evaluations, `5/5` mutants killed)
- **Proof**: Proves under `primFifoInv` that the generated `GState/step/out/init` equals the shallow FIFO model, which abstracts to `RTLLink.Protocol.fifoCircuit`.

```bash
./rtllink check examples/prim_fifo_sync/design.toml
./rtllink signoff examples/prim_fifo_sync/design.toml \
  --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json --gate
```

### `prim_arbiter_ppc`

Adapted OpenTitan parallel-prefix arbiter (`N = 4, EnDataPort = 0`) with liveness (`RTLLink.Spec.PrimArbiterPpcLink`, `RTLLink.Spec.ArbiterLiveness`).

- **Pipeline**: `18` cells, `56,320` emitter bit checks, `38,270` crosscheck evaluations, `5/5` mutants killed.
- **Independent-image graduation (issue #156 Task 4)**: two byte-unmodified upstream 19-cell images (`28ad1eb4…9ab6` from Yosys 0.48 slang, `11c9c5fc…b02` from Yosys 0.71 slang + rename) are emitted by the additive generic configs `design.slang.toml` / `design.independent.toml`; `PrimArbiterPpcEquiv.lean` proves all-mask/all-input `init`/`step`/`out` equivalence with axioms inside `[propext, Classical.choice, Quot.sound]`. The legacy adapted 18-cell `design.toml` / model / `Spec.lean` / frozen hashes are unchanged. Non-claims: flow-level independence (both images use slang), Yosys/slang/emitter/JSON/Lean are trusted base, and other parameters/X/Z/timing/assertion semantics are out of scope.

```bash
./rtllink check examples/prim_arbiter_ppc/design.toml
./rtllink signoff examples/prim_arbiter_ppc/design.toml \
  --lean-equiv examples/prim_arbiter_ppc/evidence/lean/independent.json --gate
./rtllink verify-signoff examples/prim_arbiter_ppc/signoff.json
```

### `prim_fifo_async`

Adapted OpenTitan dual-clock asynchronous FIFO (`Depth = 4, Width = 8`) with Gray-code CDC (`RTLLink.Spec.PrimFifoAsyncModel`, `RTLLink.Spec.CdcFifoAsync`).

- **Pipeline**: `59` cells, `5,392` emitter bit checks, `598` crosscheck evaluations, `4/4` mutants killed.
- **Note**: On slower Lean hosts, the audit may hit the default timeout and exit `3` (`TIMEOUT`). Increase `--lean-timeout` if needed.

```bash
./rtllink check examples/prim_fifo_async/design.toml
```

### `skid_buffer_x`

Four-valued Stateful X verification (`RTLLink.XFreeRefinement`, `RTLLink.XOptimismCheck`, `RTLLink.XVal`).

- **Pipeline**: `32` cells, `gen` is `SKIP`, `xcheck` runs `7,344` checks and kills `6/6` mutants.
- **Sign-off**: Records one conservative X counterexample; requires the checked-in triage record to pass `signoff --gate`:

```bash
./rtllink xcheck examples/skid_buffer_x/design.toml
./rtllink xcheck examples/skid_buffer_x/design.toml --sabotage  # expected exit 1

./rtllink check examples/skid_buffer_x/design.toml --json --no-report \
  | ./rtllink signoff examples/skid_buffer_x/design.toml \
      --from - --triage docs/evidence/triage/skid_buffer_x.json --gate
```

### `prim_arbiter_wide`

Word-level `BitVec` arbiter images (`22 / 26 / 23 / 23` cells: legacy adapted `22/26` plus additive unmodified `23/23` for issue #156 Task 4) using `RTLLink.Reduce` and `RTLLink.BVDecideBridge` (`backend = "bv_decide"`).

- **Pipeline (legacy adapted images + additive unmodified images)**: `22 / 26 / 23 / 23` cells, `62,744` crosscheck evaluations, `5/5` mutants killed (including two independent-author `indep_*.lean` mutants).
- **Independent-image graduation (issue #156 Task 4)**: two byte-unmodified upstream 23-cell images for `N=4, EnDataPort=1, DW=8` (`497726d0…4b7ec` from Yosys 0.48 slang + rename, `7e21df6f…b12c` from Yosys 0.71 slang + rename) are emitted by the additive generic configs `design.slang.toml` / `design.independent.toml`; `PrimArbiterWideEquiv.lean` proves all-mask/all-input (including the 32-bit `data_i` / 8-bit `data_o` datapath) `init`/`step`/`out` equivalence with axioms inside `[propext, Classical.choice, Quot.sound]`. The legacy adapted 22/26-cell `design.toml` / model / `Spec.lean` / frozen hashes are unchanged. Non-claims: flow-level independence (both images use slang), Yosys/slang/emitter/JSON/Lean are trusted base, and other parameters/X/Z/timing/assertion semantics are out of scope.

```bash
./rtllink check examples/prim_arbiter_wide/design.toml
./rtllink signoff examples/prim_arbiter_wide/design.toml \
  --lean-equiv examples/prim_arbiter_wide/evidence/lean/independent.json --gate
./rtllink verify-signoff examples/prim_arbiter_wide/signoff.json
```

---

## Two-image kernel equivalence (`issue101_counter`)

`examples/issue101_counter` demonstrates kernel-checked equivalence between two independently built netlist images of an unmodified 4-bit counter (`rtl/counter.sv`):

- Image A (`design.toml`): Yosys `read_verilog -sv`
- Image B (`design.slang.toml`): `yosys-slang` `read_slang`

`Issue101CounterEquiv.lean` proves `init`, `step`, and `out` equivalence in the Lean kernel (`proof_kind: "independent-image"`):

```bash
./rtllink check examples/issue101_counter/design.toml
./rtllink signoff examples/issue101_counter/design.toml \
  --lean-equiv examples/issue101_counter/evidence/lean/independent.json --gate
./rtllink verify-signoff examples/issue101_counter/signoff.json
```

---

## Standalone dogfooding projects

`tests/fixtures/dogfood/` exercises the end-to-end external project flow (`init → synth → spec --sva → audit --auto-mutants → check → signoff --gate → verify-signoff`) on three RTL designs outside the repository checkout:

- `axi_lite_slave` — multi-cycle FSM + 4-bit register map
- `spi_ctrl` — SPI-style shift register + byte-load FSM
- `sram_memctrl` — memory controller with `design.blackbox` around an SRAM macro
