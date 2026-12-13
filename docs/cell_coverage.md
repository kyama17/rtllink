# Generic emitter cell coverage (issue #123)

This document records the **two-state standard-cell boundary** of the generic
emitter.  The authoritative list is the declarative table in
`cli/rtllink/cell_semantics.py`; the table below is its projection plus the
cell census of `tests/fixtures/generic/all_cells.json` (41 cells, one of each
current fixture type).  `tests/test_cell_semantics.py` fails if the two drift,
and `tests/test_cell_property.py` exercises every combinational cell with
random width / sign / select assignments against Lean `#eval`.

Regenerating the table: import `cell_semantics.CELLS` and `ir.cell_census()`;
adding a cell requires table + property test + corpus image in one change.

## Supported cells

| Cell | Kind | Ports | Signedness | Width rule | Semantics | Fixture count |
| --- | --- | --- | --- | --- | --- | --- |
| `$add` | comb | A, B | A_SIGNED, B_SIGNED | `any` | arith/add | 1 |
| `$adff` | seq | CLK, ARST, D | — | `any` | register/adff | 1 |
| `$adffe` | seq | CLK, ARST, EN, D | — | `any` | register/adffe | 0 |
| `$and` | comb | A, B | A_SIGNED, B_SIGNED | `equal-ab` | bitwise/and | 1 |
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
and `len(B) == len(S) * len(A)` with no `P` port (#119); `any` = no additional
operand-width constraint.  Registers additionally validate `WIDTH == len(Q)`,
one-bit reset / enable ports and rising-edge `CLK_POLARITY`.

## Refused cells and why

A refusal is a *reasoned boundary*, not a missing case.  Each refusal is a
`Refusal` / CLI exit 2 before any file is written.

| Refused shape | Reason |
| --- | --- |
| Any `$` cell absent from the table | No declared two-state semantics; adding one requires table + test + corpus (no silent acceptance). |
| `$scopeinfo` (Yosys 0.48 hierarchy metadata) | Not a logic cell: no connections, string parameters only.  Ignored by emitter/evaluator/inventory (`METADATA_CELLS`), never lowered — this is an ignore, not an acceptance. |
| X / Z in any connection (even unused ports) | No two-valued meaning; `synth -setundef zero` is the documented pre-step (#115). |
| More than one clock domain / non-rising `CLK_POLARITY` | `step` is a single clock edge; asynchronous or multiple domains have no transition model. |
| `$mem`, `$memrd`, `$memwr`, `$meminit`, async / dual-clock RAM | Memory is not a combinational cell or a single-edge state register; use a declared blackbox with abstract outputs. |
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

Total: 41 cells / 41 types (37 combinational, 4 sequential).  `$adffe` and
`$sdffe` are declared in the table but not present in this fixture.  Derived
images in `tests/test_issue114.py` and `tests/test_issue119.py` add the
multi-bit logic and axil-shaped pmux cases to the property test.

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
| `axi_fifo` (verilog-axi) | `axi_fifo` | 96 | `$add` 4, `$dff` 16, `$eq` 4, `$logic_and` 2, `$logic_not` 6, `$logic_or` 4, `$mux` 52, `$ne` 2 (+ `$scopeinfo` 2 ignored) | `$memrd` 2, `$memwr_v2` 2 — synchronous FIFO storage is memory, outside the two-state single-clock register boundary; `gen` refuses the image (exit 2) and no PASS is claimed for `axi_fifo` |

Acceptance (PR3): `eth_axis_tx` and `arbiter` pass the full
`init → synth → spec/audit → check → signoff --gate → verify-signoff` chain
with no custom techmap and no upstream RTL rewrite (the wrapper only renames
clock/reset/handshake onto the dogfood convention).  `eth_axis_rx` and
`axil_adapter` pass gen + `check --no-write`.  `axi_fifo` stays refused for
the memory cells above.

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
| `$memrd` / `$memwr_v2` | — | axi_fifo 2 / 2 | Refused in both worlds: storage arrays have no single-edge register model here. |
