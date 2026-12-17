# Generic emitter cell coverage (issue #123)

This document records the **two-state standard-cell boundary** of the generic
emitter and the separate **abstract memory boundary** (issue #130).  The
authoritative lists are the declarative tables in
`cli/rtllink/cell_semantics.py` (`CELLS` for two-state logic, `MEMORY_CELLS`
for abstract memory port bundles); the tables below are their projections plus
the cell census of `tests/fixtures/generic/all_cells.json` (41 cells, one of
each current fixture type).  `tests/test_cell_semantics.py` fails if the two
drift, and `tests/test_cell_property.py` exercises every combinational cell
with random width / sign / select assignments against Lean `#eval`.

Regenerating the table: import `cell_semantics.CELLS` and `ir.cell_census()`;
adding a cell requires table + property test + corpus image in one change.

## Supported cells

| Cell | Kind | Ports | Signedness | Width rule | Semantics | Fixture count |
| --- | --- | --- | --- | --- | --- | --- |
| `$add` | comb | A, B | A_SIGNED, B_SIGNED | `any` | arith/add | 1 |
| `$adff` | seq | CLK, ARST, D | — | `any` | register/adff | 1 |
| `$adffe` | seq | CLK, ARST, EN, D | — | `any` | register/adffe | 0 |
| `$aldff` | seq | CLK, ALOAD, AD, D | — | `any` | register/aldff (async load AD) | 0 |
| `$and` | comb | A, B | A_SIGNED, B_SIGNED | `equal-ab` | bitwise/and | 1 |
| `$bmux` | comb | A, S | — | `bmux-slices` | bmux (binary-decoded slice) | 0 |
| `$bwmux` | comb | A, B, S | — | `bwmux-equal` | bwmux (per-bit mask mux column) | 0 |
| `$demux` | comb | A, S | — | `demux-slices` | demux (decode inverse) | 0 |
| `$dff` | seq | CLK, D | — | `any` | register/dff | 1 |
| `$dffe` | seq | CLK, EN, D | — | `any` | register/dffe | 1 |
| `$eq` | comb | A, B | A_SIGNED, B_SIGNED | `any` | compare/eq | 1 |
| `$ge` | comb | A, B | A_SIGNED, B_SIGNED | `any` | compare/ge | 1 |
| `$gt` | comb | A, B | A_SIGNED, B_SIGNED | `any` | compare/gt | 1 |
| `$le` | comb | A, B | A_SIGNED, B_SIGNED | `any` | compare/le | 1 |
| `$logic_and` | comb | A, B | — | `truthy-ab` | logic/and, truthy=A,B | 1 |
| `$logic_not` | comb | A | — | `truthy-a` | logic/not, truthy=A | 1 |
| `$logic_or` | comb | A, B | — | `truthy-ab` | logic/or, truthy=A,B | 1 |
| `$lt` | comb | A, B | A_SIGNED, B_SIGNED | `any` | compare/lt | 1 |
| `$mul` | comb | A, B | A_SIGNED, B_SIGNED | `any` | arith/mul | 1 |
| `$mux` | comb | A, B, S | — | `mux-onebit` | mux/mux | 1 |
| `$nand` | comb | A, B | A_SIGNED, B_SIGNED | `equal-ab` | bitwise/nand | 1 |
| `$ne` | comb | A, B | A_SIGNED, B_SIGNED | `any` | compare/ne | 1 |
| `$neg` | comb | A | A_SIGNED | `any` | arith/neg | 1 |
| `$nor` | comb | A, B | A_SIGNED, B_SIGNED | `equal-ab` | bitwise/nor | 1 |
| `$not` | comb | A | A_SIGNED | `any` | bitwise-unary/not | 1 |
| `$or` | comb | A, B | A_SIGNED, B_SIGNED | `equal-ab` | bitwise/or | 1 |
| `$pmux` | comb | A, B, S | — | `pmux-arms` | pmux/pmux, arms=ascending-last-wins | 1 |
| `$reduce_and` | comb | A | — | `any` | reduce/and, reduce=and | 1 |
| `$reduce_bool` | comb | A | — | `any` | reduce/bool, reduce=bool | 1 |
| `$reduce_or` | comb | A | — | `any` | reduce/or, reduce=or | 1 |
| `$reduce_xnor` | comb | A | — | `any` | reduce/xnor, reduce=xnor | 1 |
| `$reduce_xor` | comb | A | — | `any` | reduce/xor, reduce=xor | 1 |
| `$sdff` | seq | CLK, S, D | — | `any` | register/sdff | 1 |
| `$sdffe` | seq | CLK, S, EN, D | — | `any` | register/sdffe | 0 |
| `$shift` | comb | A, B | A_SIGNED, B_SIGNED | `any` | shift/shift | 1 |
| `$shiftx` | comb | A, B | A_SIGNED, B_SIGNED | `any` | shift/shiftx | 1 |
| `$shl` | comb | A, B | A_SIGNED | `any` | shift/shl | 1 |
| `$shr` | comb | A, B | A_SIGNED | `any` | shift/shr | 1 |
| `$sshl` | comb | A, B | A_SIGNED, B_SIGNED | `any` | shift/sshl | 1 |
| `$sshr` | comb | A, B | A_SIGNED, B_SIGNED | `any` | shift/sshr | 1 |
| `$sub` | comb | A, B | A_SIGNED, B_SIGNED | `any` | arith/sub | 1 |
| `$uge` | comb | A, B | A_SIGNED, B_SIGNED | `any` | compare/uge | 1 |
| `$ugt` | comb | A, B | A_SIGNED, B_SIGNED | `any` | compare/ugt | 1 |
| `$ule` | comb | A, B | A_SIGNED, B_SIGNED | `any` | compare/ule | 1 |
| `$ult` | comb | A, B | A_SIGNED, B_SIGNED | `any` | compare/ult | 1 |
| `$xnor` | comb | A, B | A_SIGNED, B_SIGNED | `equal-ab` | bitwise/xnor | 1 |
| `$xor` | comb | A, B | A_SIGNED, B_SIGNED | `equal-ab` | bitwise/xor | 1 |

Width rules: `equal-ab` = A/B bit lists must match; `truthy-a` / `truthy-ab`
= operand must be non-zero width (each is reduced to its Verilog truth value,
#114); `mux-onebit` = S is exactly one bit; `pmux-arms` = `len(A) == len(Y)`
and `len(B) == len(S) * len(A)` with no `P` port (#119); `bwmux-equal` =
`len(A) == len(B) == len(S) == len(Y)` (per-bit mask, no one-hot requirement);
`bmux-slices` = `len(A) == len(Y) * 2**len(S)` (A holds `2**S_WIDTH` slices of
WIDTH bits); `demux-slices` = `len(Y) == len(A) * 2**len(S)`; `any` = no
additional operand-width constraint.  All three #135 muxes are
sign-insensitive; `$bmux` decodes S as an unsigned slice index and `$demux`
drives only the selected slice (others are zero), with `S_WIDTH = 0` as the
pass-through case.  Registers additionally validate `WIDTH == len(Q)`,
one-bit reset / enable / ALOAD ports and rising-edge `CLK_POLARITY`;
`$aldff` also requires `len(AD) == WIDTH`.  Its update is
`if (ALOAD == ALOAD_POLARITY) Q <= AD; else Q <= D` — an asynchronous load
whose source is the AD *word* (not a reset constant), with no power-on value
parameter (`init` stays 0); priority is aload > reset > enable > D.

The four #135 cells are declared but absent from the frozen 41-cell
`all_cells.json` fixture; `tests/test_issue135.py` derives them in memory for
the truth-table / width / inventory checks and adds them to the property-test
image.  The real 53-cell unmodified `read_slang` image is pinned at
`examples/prim_fifo_sync/data/prim_fifo_sync_slang_unmodified.json`
(sha256 `3329472a…c9cea`) and now passes `gen --check` / `check --no-write`.

Issue #141 adds a **second** byte-unmodified image from a different Yosys
release / slang build (`prim_fifo_sync_indep_unmodified.json`, sha256
`041a735c…b26968`, module `prim_fifo_sync_indep`).  Both images pass
`gen --check` / `check --no-write` and the independent crosscheck; their
censuses are:

| Image | Flow | Cells | Census |
| --- | --- | --- | --- |
| B `prim_fifo_sync_slang_unmodified.json` | Yosys 0.48 + slang.so `read_slang` | 53 | `$add 3, $aldff 3, $and 6, $bmux 1, $bwmux 1, $demux 1, $dff 2, $eq 3, $ge 1, $logic_and 1, $lt 2, $mux 19, $not 8, $sub 2` |
| A `prim_fifo_sync_indep_unmodified.json` | Yosys 0.71 + slang.so `read_slang` + rename | 47 | `$add 3, $aldff 3, $and 6, $bmux 1, $bwmux 1, $demux 1, $dff 2, $eq 3, $mux 17, $not 8, $sub 2` |
| C `prim_fifo_sync_sv2v_unmodified.json` | sv2v v0.0.13 + Yosys 0.71 `read_verilog` | 49 | `$add 5, $adff 3, $and 7, $dff 1, $eq 3, $mul 2, $mux 11, $neg 2, $not 9, $or 1, $shift 2, $shiftx 1, $sub 2` |

The cell census is intentionally different: the two #141 images are
structurally distinct netlists of the same unmodified RTL (flow-level
independence, see `docs/SIGNOFF.md`).  No new cell type was added to the
single source table.

Issue #156 Task 1 adds a **third**, frontend-lineage-distinct byte-unmodified
image (`prim_fifo_sync_sv2v_unmodified.json`,
sha256 `ba518a83a4f702f3b04da8ad329418b1597086362ff489497b2f2826aadb4497`,
module `prim_fifo_sync_sv2v`, 49 cells).  `sv2v v0.0.13` converts the
unmodified upstream RTL — including `prim_util_pkg.sv`'s `return result;`
function body and the upstream 2-D storage array — to Verilog-2005, and
Yosys 0.71's built-in `read_verilog` frontend parses that output directly
(`scripts/build-prim-fifo-sync-sv2v-image.sh`, evidence under
`examples/prim_fifo_sync/evidence/sv2v/`).  The build-only unmodified upstream
`prim_count_pkg.sv` satisfies `sv2v` name resolution of the unselected
`Secure=1` branch and contributes no cells at `Secure=0`; no RTL patch or
`vbits` shim is used.  `examples/prim_fifo_sync/design.sv2v.toml` uses the
generic emitter and passes `gen --check` / `check --no-write --no-report`
(including the independent Python evaluator + Lean `#eval` probe crosscheck).
Issue #156 Task 2 adds the Lean kernel comparison between this sv2v image's
emitted model and both slang-derived models:
`lean/RTLLink/Spec/Gen/PrimFifoSyncFrontendEquiv.lean` proves the full
21-bit-state / all-input `step`/`out` equivalence for C↔A
(`primfifo_sv2v_vs_indep_step_eq` / `_out_eq`) and C↔B
(`primfifo_sv2v_vs_slang_step_eq` / `_out_eq`) with `simp` + kernel-checked
helper lemmas and no new axiom/`native_decide`/`sorry`; observed axioms stay
inside `[propext, Classical.choice, Quot.sound]`.  **Raw init equality does
not hold**: the emitter maps Yosys `$adff` `ARST_VALUE` to init, so
`PrimFifoSyncSv2v.init.under_rst = 1#1` while the slang `$aldff` models have
`0#1`; the file proves the reset-state init equality and an explicit
under_rst difference/non-equality witness instead of claiming exact init
equality.  Evidence is
`examples/prim_fifo_sync/evidence/lean/frontend_equivalence.json` and is
attached additively through `signoff --frontend-equiv` (CI validates it and
verify rejects tampering).  Therefore a full **frontend-independent proof**
of the RTL/translators is still **not achieved**: sv2v, Yosys, slang, JSON,
the generic emitter and the Lean kernel remain the trusted base, exact init
is not equal, JSON↔Lean one-step validation / a Lean emitter port are not
implemented, and other parameters/examples/X/Z/timing are out of scope.  The
existing contract required gate, frozen hashes, #145 evidence and
`prim_fifo_d2_w8.json` are unchanged (additive only).

Both the #145 and Task 2 `step`/`out` equivalences quantify over **all inputs
including `clr_i`** (the `Input` record has `clr_i : BitVec 1`).  Issue #156
Task 3 makes the `clr_i=1` behavior explicit rather than leaving it implicit:
`lean/RTLLink/Spec/Gen/PrimFifoSyncClr.lean` proves for all three unmodified
emitted models, for all 21 state bits and all inputs with only
`i.clr_i = 1#1` assumed, that the next wrap pointers are both `0#2`, that
next storage equals the `clr_i := 0#1` step's storage (**storage is not
flushed** by clearing; a same-cycle push uses the old write pointer), that
next `under_rst` is `if rst_ni = 1#1 then 0#1 else 1#1`, and that `out` does
not depend on `clr_i`.  Evidence is
`examples/prim_fifo_sync/evidence/lean/clr_condition.json`, attached via
additive `signoff --clr-condition`.  This is a one-step emitted-model
characterization only: it does not connect to an abstract flush spec and does
not resolve `Pass=1`/`Secure=1`/`NeverClears=1`/X/Z/timing; the legacy adapted
`primFifo_one_step` model (`PrimFifoD2`, `clr_i` tied 0 by emitter P8) keeps
its `clr_i=1` non-goal.

Issue #156 Task 4 adds the first real two-image use of the generic emitter for
`prim_arbiter_ppc` (`N=4, EnDataPort=0, DW=32` default) from byte-unmodified
upstream RTL (`prim_arbiter_ppc.sv`, `prim_leading_one_ppc.sv`,
`prim_util_pkg.sv`, unmodified assertion/flop macros; OpenTitan commit
`d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`). Both images have 19 cells
(`$aldff 1, $and 1, $logic_and 2, $logic_not 1, $mux 8, $or 3, $reduce_or 2,
$xor 1`), so the real image exercises the `$aldff` cell and the
generic emitter's `bif`/BitVec lowering:

| Image | Flow | Cells | SHA-256 | Module |
| --- | --- | ---: | --- | --- |
| B `prim_arbiter_ppc_slang_unmodified.json` | Yosys 0.48 + slang.so `read_slang` | 19 | `28ad1eb43dd504980e3bf4d5e12c1f1f14a8d4dbbe901891719df80be4a89ab6` | `prim_arbiter_ppc` |
| A `prim_arbiter_ppc_indep_unmodified.json` | Yosys 0.71 + slang.so `read_slang` + rename | 19 | `11c9c5fc01439be5b5663582f00948852c7265ecf513af6c2ef61d770f2deb02` | `prim_arbiter_ppc_indep` |

The two images have identical census but distinct bytes (different Yosys
release / slang.so builds); `design.slang.toml` and `design.independent.toml`
emit `PrimArbiterPpcSlang.lean` / `PrimArbiterPpcIndep.lean`, both pass
`gen --check` / `check --no-write --no-report` with the independent
Python/Lean `#eval` probe crosscheck, and
`PrimArbiterPpcEquiv.lean` proves all-mask/all-input `init`/`step`/`out`
equivalence with no new axiom (see `docs/SIGNOFF.md`). This is flow-level
independence (not two different SV parsers); the legacy adapted-netlist
`design.toml` / 18-cell image / custom `arbiter_ppc_n4` model and frozen
hashes are unchanged, and other parameters/X/Z/timing/assertion macros are
non-claims.

Issue #156 Task 4 also adds a real two-image use of the generic emitter for
`prim_arbiter_wide` (`prim_arbiter_ppc`, `N=4, EnDataPort=1, DW=8`) from
byte-unmodified upstream RTL (`prim_arbiter_ppc.sv`, `prim_leading_one_ppc.sv`,
`prim_util_pkg.sv`, unmodified assertion/flop macros; OpenTitan commit
`d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`). Both images have 23 cells
(`$aldff 1, $and 1, $logic_and 2, $logic_not 1, $mux 12, $or 3, $reduce_or 2,
$xor 1`), so the real image exercises the `$aldff` cell, the 32-bit packed
`data_i` input and the 8-bit `data_o` datapath mux through the generic
emitter's `bif`/BitVec lowering:

| Image | Flow | Cells | SHA-256 | Module |
| --- | --- | ---: | --- | --- |
| B `prim_arbiter_wide_slang_unmodified.json` | Yosys 0.48 + slang.so `read_slang` + rename | 23 | `497726d018a655ec8adaf1b8e8364dd8a159418571a1161e1529a4b79a94b7ec` | `prim_arbiter_wide_slang` |
| A `prim_arbiter_wide_indep_unmodified.json` | Yosys 0.71 + slang.so `read_slang` + rename | 23 | `7e21df6fe1ffc8c8133351888eae5ec473c725f5148f51655762444c8869b12c` | `prim_arbiter_wide_indep` |

The two images have identical census but distinct bytes (different Yosys
release / slang.so builds); `design.slang.toml` and `design.independent.toml`
emit `PrimArbiterWideSlang.lean` / `PrimArbiterWideIndep.lean`, both pass
`gen --check` / `check --no-write --no-report` with the independent
Python/Lean `#eval` probe crosscheck, and
`PrimArbiterWideEquiv.lean` proves all-mask/all-input `init`/`step`/`out`
equivalence with no new axiom (see `docs/SIGNOFF.md`). This is flow-level
independence (not two different SV parsers); the legacy adapted-netlist
`design.toml` / 22/26-cell images / custom `arbiter_wide` model and frozen
hashes are unchanged, and other parameters/X/Z/timing/assertion macros are
non-claims.

## Native generic output format (issue #145)

`cli/rtllink/emit_generic.py` emits **pure BitVec AST** by default:
whole-word `let` bindings, `++`/`BitVec.extractLsb'`/`BitVec` literals for
slicing and concatenation, bitwise `&&&`/`|||`/`^^^`/`~~~`, arithmetic
operators, and native `BitVec.ult`/`ule`/`slt`/`sle` plus `==`/`!=`
comparisons for the signedness declared in the `cell_semantics.py` SSOT.
Bool conditions are emitted as `bif` (never Bool-to-Prop `if`/`decide`).
`BitVec.ofBoolListLE` and `.toInt` comparisons are never emitted; `getLsbD`
is only used for single-bit extraction and `.toNat` only for shift amounts
and the `probe` observation function.  All checked-in generic models are
regenerated in this format; `tests/test_issue145.py` pins the absence of the
old constructs and the full `prim_fifo_sync` proof gate.

## Abstract memory cells (issue #130)

Yosys memory cells are a **different category** from the two-state logic
table.  They are never lowered into a combinational law or a state register;
instead their connected ports are *bundled* declaratively and the read-data
word is exposed as an independent `Input` field, exactly like a blackbox
output.  The authoritative shape table is `cell_semantics.MEMORY_CELLS`:

| Cell | Family | Input ports | Read output | Width rule |
| --- | --- | --- | --- | --- |
| `$memrd` | `memrd` | ADDR, CLK, EN | DATA | `memrd` |
| `$memrd_v2` | `memrd` | ADDR, CLK, EN, ARST | DATA | `memrd` |
| `$memwr` | `memwr` | ADDR, CLK, EN, DATA | — | `memwr` |
| `$memwr_v2` | `memwr` | ADDR, CLK, EN, DATA | — | `memwr` |
| `$mem` | `mem` | RD_ADDR, RD_CLK, RD_EN, WR_ADDR, WR_CLK, WR_EN, WR_DATA | RD_DATA | `mem` |
| `$meminit` | `mem` | — (INIT parameters only) | — | `meminit` |

Width rules are **structural only**: `memrd` = `ADDR == ABITS`, `DATA ==
WIDTH`, EN/CLK at most one bit; `memwr` = `ADDR == ABITS`, `DATA == WIDTH`,
EN in {0, 1, WIDTH}, CLK one bit; `mem` = read/write address/data pairs match
ABITS/WIDTH; `meminit` has no connected data port.  Strings such as `MEMID`
and `PRIORITY_MASK` are deliberately *not* decoded as Yosys binary literals.

### What is claimed, and what is not

- **Claimed**: the port bundle shape above (which nets are address / data /
  write-enable / clock), the structural widths, and that a read DATA word can
  be driven as an external abstract input.  The emitter, the independent
  Python cross-check evaluator and `ir.inventory` all use the same table —
  there is no second cell list (the #123 single-source contract is kept).
- **Not claimed**: any equivalence of **held values**.  In particular there
  is no read-after-write law, no `MEMID`-based sharing of one memory between
  ports, no ordering between read and write, and no claim that the value
  observed on a read port came from an earlier write.  Memory contents,
  initialisation values and timing are outside the model.  The generated
  `step` / `out` merely propagate the abstract read input; crosscheck compares
  two implementations given the *same* abstract inputs, not the memory state.
  A memory accept is therefore a claim about the **attached logic**, not
  about the storage array.

### Declaration and refusal

Memory is accepted only when declared in `design.toml`:

```toml
[design]
memory_blackbox = ["mem"]      # or ["memrd"], ["memwr"], ["$memrd_v2"], ...
```

`mem` expands to the whole table; `memrd` / `memwr` select that port shape;
an exact cell type selects one cell — write it with a leading `$` (e.g.
`"$memrd_v2"`) to disambiguate from the same-named family, while a bare type
without a family (e.g. `"memrd_v2"`) is also accepted.  The default is
empty: an **undeclared** memory cell is refused fail-closed by `gen`,
`inventory` and the crosscheck evaluator with an `unsupported memory cell
...; declare it in design.memory_blackbox` reason.  Declaring memory does not
weaken any other refusal (X/Z, multiple clocks, undriven nets, cycles).

## Refused cells and why

A refusal is a *reasoned boundary*, not a missing case.  Each refusal is a
`Refusal` / CLI exit 2 before any file is written.

| Refused shape | Reason |
| --- | --- |
| Any `$` cell absent from the table | No declared two-state semantics; adding one requires table + test + corpus (no silent acceptance). |
| `$scopeinfo` (Yosys 0.48 hierarchy metadata) | Not a logic cell: no connections, string parameters only.  Ignored by emitter/evaluator/inventory (`METADATA_CELLS`), never lowered — this is an ignore, not an acceptance. |
| X / Z in any connection (even unused ports) | No two-valued meaning; `synth -setundef zero` is the documented pre-step (#115). |
| More than one clock domain / non-rising `CLK_POLARITY` | `step` is a single clock edge; asynchronous or multiple domains have no transition model. |
| Undeclared `$mem` / `$memrd` / `$memwr` / `$meminit`, async / dual-clock RAM | Memory is not a two-state logic cell or a single-edge state register.  Only cells in `MEMORY_CELLS` declared via `design.memory_blackbox` are accepted as abstract port bundles; no held-value equivalence is claimed. |
| Non-`$` cell not listed in `design.blackbox` | Undeclared blackbox: outputs cannot be abstracted as named input fields without an explicit contract. |
| Undriven / multi-driven net, combinational cycle | No deterministic evaluation order for the emitted `let` block. |
| Operand width violating the table rule | No defined padding / arm slicing (e.g. mismatched `$and` A/B, `$mux` S ≠ 1 bit, malformed `$pmux` B/S). |
| Sequential cell without `Q` / `CLK`, or `WIDTH != len(Q)` | No well-formed state field or update rule. |

## `all_cells.json` census

| Cell | Count |
| --- | --- |
| `$add` | 1 |
| `$adff` | 1 |
| `$and` | 1 |
| `$dff` | 1 |
| `$dffe` | 1 |
| `$eq` | 1 |
| `$ge` | 1 |
| `$gt` | 1 |
| `$le` | 1 |
| `$logic_and` | 1 |
| `$logic_not` | 1 |
| `$logic_or` | 1 |
| `$lt` | 1 |
| `$mul` | 1 |
| `$mux` | 1 |
| `$nand` | 1 |
| `$ne` | 1 |
| `$neg` | 1 |
| `$nor` | 1 |
| `$not` | 1 |
| `$or` | 1 |
| `$pmux` | 1 |
| `$reduce_and` | 1 |
| `$reduce_bool` | 1 |
| `$reduce_or` | 1 |
| `$reduce_xnor` | 1 |
| `$reduce_xor` | 1 |
| `$sdff` | 1 |
| `$shift` | 1 |
| `$shiftx` | 1 |
| `$shl` | 1 |
| `$shr` | 1 |
| `$sshl` | 1 |
| `$sshr` | 1 |
| `$sub` | 1 |
| `$uge` | 1 |
| `$ugt` | 1 |
| `$ule` | 1 |
| `$ult` | 1 |
| `$xnor` | 1 |
| `$xor` | 1 |

Total: 41 cells / 41 types (37 combinational, 4 sequential).  `$adffe`,
`$sdffe` and the four #135 cells (`$aldff`, `$bwmux`, `$bmux`, `$demux`) are
declared in the table but not present in this fixture.  Derived images in
`tests/test_issue114.py`, `tests/test_issue119.py` and `tests/test_issue135.py`
add the multi-bit logic, axil-shaped pmux and four new cells to the property
test.

## Real-IP corpus census (issue #123 PR2, Yosys 0.48)

Pinned real images live in `tests/fixtures/dogfood/corpus123/` (upstream RTL
unmodified; regenerate with `scripts/build-corpus123-images.sh` from the
pinned clones recorded there).  `tests/test_issue123_corpus.py` pins this
census against the checked-in images.  The only pipeline normalisation is
`setundef -zero`; `$scopeinfo` cells are hierarchy metadata (see the
differential table below) and are ignored, not lowered.

| Corpus image | Top | Cells | Accepted `$` census | Refused |
| --- | --- | --- | --- | --- |
| `eth_axis_tx` (verilog-ethernet) | `eth_axis_tx_wrap` | 210 | `$add` 1, `$dff` 19, `$eq` 14, `$logic_and` 4, `$logic_not` 5, `$logic_or` 5, `$mux` 160, `$not` 1 (+ `$scopeinfo` 1 ignored) | — |
| `eth_axis_rx` (verilog-ethernet) | `eth_axis_rx_wrap` | 229 | `$add` 1, `$and` 1, `$dff` 25, `$eq` 5, `$logic_and` 20, `$logic_not` 12, `$logic_or` 5, `$mux` 156, `$not` 1, `$reduce_bool` 2 (+ `$scopeinfo` 1 ignored) | — |
| `arbiter` (verilog-axi) | `axi_arbiter_wrap` | 84 | `$and` 4, `$dff` 4, `$logic_and` 1, `$mux` 51, `$not` 1, `$reduce_or` 14, `$shl` 2, `$shr` 2, `$sub` 2 (+ `$scopeinfo` 3 ignored) | — |
| `axil_adapter` (verilog-axi) | `axil_adapter_wrap` | 264 | `$add` 5, `$and` 2, `$dff` 20, `$eq` 41, `$logic_and` 10, `$logic_not` 28, `$mul` 3, `$mux` 115, `$neg` 2, `$not` 10, `$or` 1, `$pmux` 18, `$reduce_bool` 2, `$shift` 2, `$shr` 2 (+ `$scopeinfo` 3 ignored) | — |
| `axi_fifo` (verilog-axi) | `axi_fifo` | 96 | `$add` 4, `$dff` 16, `$eq` 4, `$logic_and` 2, `$logic_not` 6, `$logic_or` 4, `$mux` 52, `$ne` 2 (+ `$scopeinfo` 2 ignored) | `$memrd` 2, `$memwr_v2` 2 — declared `memory_blackbox = ["mem"]`, abstracted as external read-data inputs (no held-value claim); `gen` + `check --no-write` now pass |

Acceptance (PR3): `eth_axis_tx` and `arbiter` pass the full
`init → synth → spec/audit → check → signoff --gate → verify-signoff` chain
with no custom techmap and no upstream RTL rewrite (the wrapper only renames
clock/reset/handshake onto the dogfood convention).  `eth_axis_rx`,
`axil_adapter` and (since issue #130) `axi_fifo` pass gen + `check
--no-write`.  For `axi_fifo` the PASS is for the attached logic only: memory
read data is an abstract input and held-value equivalence is not claimed.

## Yosys version census differential (0.33 vs 0.48)

The checked-in `all_cells.json` fixture is synthetic/mock
(`yosys = "0.71+mock"`, issue #114 rules derived from a 0.33 report); the
0.48 column is now filled from the real corpus images above.
`tests/test_issue123_corpus.py` gates the 0.48 census and the CI corpus step
gates gen byte-stability, so a cell present in only one column is a coverage
gap to record here, not a silent pass.

| Cell / shape | Yosys 0.33 | Yosys 0.48 | Note |
| --- | --- | --- | --- |
| `$scopeinfo` | absent from the 0.33 fixture images (bundled prim pipelines `delete t:$scopeinfo`) | present per hierarchy level (1–3 per corpus image) | Hierarchy metadata with string parameters and no connections.  The generic stack ignores it via `cell_semantics.METADATA_CELLS` (emitter / evaluator / inventory), so a plain 0.48 `synth` image lowers like its 0.33 twin; it is never lowered or evaluated. |
| `$logic_and` multi-bit A/B | 1 × 8 shape seen (#114) | arbiter 1, eth_axis_tx 4, eth_axis_rx 20, axil_adapter 10 | Width rule is `truthy-ab`, so both shapes lower identically. |
| `$pmux` A/B/S/Y | no `P` port (#119) | axil_adapter 18, still no `P` port | B = S_WIDTH × WIDTH arms; backmost asserted select wins. |
| `$reduce_bool` | `A_WIDTH=2, Y_WIDTH=1` (#121) | eth_axis_rx 2, axil_adapter 2 | Truth twin of `$reduce_or`. |
| `$mul` / `$neg` / `$shift` | not present in prior fixtures | axil_adapter 3 / 2 / 2 | Already declared in the table; first real-image coverage is the 0.48 corpus. |
| `$memrd` / `$memwr_v2` | — | axi_fifo 2 / 2 | Refused in both worlds at the two-state logic boundary; issue #130 declares them as abstract port bundles (read data is an external input, held values are not claimed). |
