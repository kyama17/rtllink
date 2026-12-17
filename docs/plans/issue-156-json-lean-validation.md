# issue #156 Task 2（中長期）— JSON ↔ Lean 1-step 検証 / emitter 意味論補題の検討

Planner 設計コメント（実装前投稿）:
https://github.com/kyama17/rtllink/issues/156#issuecomment-7789586927

対象: `fix/issue156-json-lean`（origin/main = 12f2521 / v0.5.8）。本ファイルは
**中長期の検討記録**であり、実装済みの一般機能・カーネル証明・卒業済み主張では
ない。既存の `check` / `gen` / `signoff` のデフォルト挙動、v0.5.8、frozen
digest、既存 evidence / 門 / 卒業済み主張は一切変更していない。

## 1. 結論（現在の到達範囲）

- 現行 generic emitter（`cli/rtllink/emit_generic.py` 1091 行）は
  `cli/rtllink/cell_semantics.py`（570 行、47 標準セル = COMB 40 + SEQ 7）を単一情報源として、
  Yosys JSON から Std のみの純 `BitVec` モデル
  （`GState` / `Input` / `Output` / `step` / `out` / `init` / `probe`）を生成する。
  単一クロック・2 値・フラット 1 モジュールが契約で、X/Z・未対応セル・階層・
  複数クロックは fail-closed。**この emitter 自体の正しさは従来どおり TCB**
  であり、JSON と emitted Lean の意味一致は独立検証されていなかった。
- 既存の全入力・全状態の証明（`Issue101CounterEquiv`、prim_fifo_sync の
  2 画像 / sv2v-vs-slang / clr_i=1 / SpecTransfer 群）は **emitted Lean モデル間**
  の等価性・仕様接続であり、JSON → Lean の lowering 正しさは主張しない。
  既存 `generic_xcheck` / `crosscheck` は emitter とコード非共有の Python
  評価器によるサンプル照合で、全量化された 1-step 検証ではない。
- 今回、Yosys `write_smt2` を oracle に emitted Lean の `step` / `out` を
  SMT2 へ翻訳して突き合わせる **opt-in PoC** を `scripts/issue156_json_lean_poc.py`
  に追加し、`issue101_counter`（4 cells: `$add` 1, `$dff` 1, `$mux` 2）で
  実走した。Yosys 0.71+164 と 0.48+80 の双方で `step` / `out` とも `unsat`
  （全状態・全入力で不一致なし）、意図的破壊（`1#1` → `0#1`）では `step` が
  `sat` になることを確認した。
- ただし PoC は限定 subset・単一モジュール・`init` 未検証・Lean カーネル未関与
  であり、**TCB は縮小されていない**。本格的な検証系・signoff 接続・Lean 証明
  への取り込みは未実装。emitter コアの Lean 移植（案 B）は設計メモと段階案に
  留めた（Lean ファイル追加・証明なし）。

## 2. 実測した現状（origin/main 12f2521）

### 2.1 emitter / Lean 証跡 / 既存検証

- `cli/rtllink/emit_generic.py`: 1091 行。`GenericImage` が JSON を検証し、
  セル語を `let` に 1 回だけ定義、`step`（レジスタ更新）、`out`（出力）、
  `init`（レジスタ初期値）を出力する。`$mux` は `bif S then B else A`、
  `$add` は `+`、`$dff` は次状態への単純代入になる。
- `cli/rtllink/cell_semantics.py`: 570 行。`CellSpec` の表で 47 セル（COMB 40 + SEQ 7）を宣言し、
  emitter / `generic_xcheck` / `ir.inventory` が同じ表を参照する。
- 既存の Lean カーネル証明: `Issue101CounterEquiv`（counter 2 画像、`decide`）、
  `PrimFifoSyncFrontendEquiv`（sv2v 画像 vs slang 2 画像、全 21-bit・全入力、
  14 定理、raw init の `under_rst` 差は別定理で記録）、clr_i=1 定理群、
  SpecTransfer 接続定理群。`docs/benchmark_scale.md` は opt-in の大規模
  `bv_decide` 計測（CI 外）で、sign-off 条件は不変。
- `docs/DESIGN.md` §17 が generic emitter の契約、§15 付近の Task 5 記述が
  Assume-Guarantee 検討へのリンクを持つ。

### 2.2 ツール可用性と実測

実行環境（一時ディレクトリのみ使用、リポジトリのピン画像は不変）:

| ツール | 場所 | バージョン | 実測 |
|---|---|---|---|
| Yosys | `/tmp/opencode/oss-cad-suite/oss-cad-suite/bin/yosys` | 0.48+80 | `write_smt2` あり。counter JSON で成功 |
| Yosys | `/tmp/opencode/ocs-second/oss-cad-suite/bin/yosys` | 0.71+164 | `write_smt2` あり。counter JSON で成功 |
| z3 | 各 OSS CAD Suite の `bin/z3` | 4.13.4 / 4.15.5 | counter SMT2 を parse し `check-sat` 実行可 |
| bitwuzla / yices-smt2 / cvc5 | 各 OSS CAD Suite の `bin/` | 1.0-prerelease / 2.6.5 / 1.0.1-dev | 存在確認のみ（PoC は未使用） |
| Lean / lake | `/home/yamamoto/.elan/bin/` | 4.36.0 | `lean CounterYosys.lean` が約 1.3s で rc=0 |

- counter JSON（`examples/issue101_counter/data/counter_yosys.json`）の
  `read_json; write_smt2` は両 Yosys で成功し 35 行。0.48 と 0.71 の差分は
  先頭コメントと `yosys-smt2-witness` の `offset` / `smtbool` キーのみで、
  `counter_t` 遷移式・出力・入力アクセサは同一だった。生成 SMT2 には
  `counter_t`（次状態 q = ite rst_n ... の式）と `counter_n q` がある。
- `prim_fifo_d2_w8.json` では、素の `write_smt2` は
  `Unsupported cell type $adff ... please run async2sync; dffunmap or clk2fflogic`
  で **失敗**した（未変換のセル意味論のままでは SMT2 化できない実測）。
  `read_json; async2sync; dffunmap; write_smt2` は両 Yosys で成功し 123 行
  だった。ただし前処理は別変換を挟むため意味保存自体が新たな TCB になり、
  PoC はこの経路も未対応・未検証である。

## 3. 比較した案

### (A) JSON ↔ Lean 間の 1-step 等価性検証（Yosys `write_smt2` 等）

- 方法: ピン済み JSON を Yosys `read_json; write_smt2` で SMT2 化し、
  emitted Lean の `step` / `out`（制限 subset）を SMT2 へ翻訳して、
  「全状態・全入力で次状態または出力が不一致」を z3 で `check-sat`。
- 長所: JSON 側の意味を Yosys 自身の SMT2 バックエンドから得るため、
  Python emitter から独立した oracle になる。既存の `sat` / `equiv_*` /
  `crosscheck` とは別の全量化 1-step 実測を小コストで追加できる。
  Lean ファイルを変更せず、既存ピンに影響しない。
- 短所 / TCB: Yosys（read_json・write_smt2）、JSON 直列化、Lean→SMT2
  翻訳器、z3 はすべて trusted。SMT ソルバの `unsat` を Lean カーネルは消費
  しないため、このままでは証明ではない。CI 依存も重い（Yosys + z3）。
- Lean 側での消費方法: 短期は standalone の結果 JSON を記録・必要なら
  hash-bound evidence 化するが、卒業済み主張には接続しない。中期案は
  (i) Lean `bv_decide` 等で同じ義務を Lean 内で再検査、(ii) 外部 SMT proof
  （DRAT/LRAT 等）のカーネル検査、(iii) 翻訳器の Lean 内定義化、のいずれか。
  いずれも今回未実装・未検証。

### (B) emitter コア / セル意味論の Lean 移植と意味論保存補題

- 方法: `cell_semantics.py` の各セル規則（ポート、幅規則、signedness、
  truthiness、reduction、`$pmux` の ascending-last-wins、`$shiftx` の端条件、
  reset/enable/aload の優先順位）を Lean の意味論関数へ移植し、netlist の
  組合せ DAG・レジスタ更新について「JSON/規則評価 = emitted Lean 式」の
  構造帰納定理を証明する。
- 長所: Lean カーネル検査に閉じ、SMT ソルバや Yosys の SMT2 バックエンドを
  trusted base に加えない。セル追加時に 1 セル 1 補題で拡張でき、既存の
  `decide` / `bv_decide` 証跡と接続しやすい。
- 短所 / 証明量: 47 セル分の Lean 意味論定義、幅解決・拡張・truthiness・
  シフト/可変スライスの端条件、comb DAG の依存順・let 共有・bit driver の
  構造表現、emitter 出力（文字列）と AST の一致検証が必要。単一 PR では
  現実的でなく、段階導入が必須。
- 段階案:
  - **B1（セル 1 個）**: 例として `$mux` の保存補題を次の形で置く想定
    （未作成・未証明の設計メモ）:
    ```lean
    theorem mux_preserves (s : GState) (i : Input) (S : BitVec 1)
        (A B : BitVec w) :
        LeanLowering.mux S A B = (if S == 1#1 then B else A) := by
      simp [LeanLowering.mux]
    ```
    実際には `GenericImage` の `let` 参照・width resize を含む式と
    `step`/`out` の対応まで含める必要があり、単独セルでは閉じない。
  - **B2（小 netlist）**: counter 程度の 4-cell netlist で、JSON から
    独立に再構成した Lean 意味論評価と emitted `step`/`out` の全状態・全入力
    一致を証明する（`step` の let 展開・レジスタ更新規則を含む）。
  - **B3（全セル + emitter 統合）**: 47 セルすべての補題、emitter の
    pretty-print と AST の一致、または emitter が Lean 式 AST を直接出力する
    設計へ移行し、生成モデル自身に検証済みタグを付ける。

**採択**: 今回の PoC は (A) を issue101_counter に限定して実走し、実測と
限界を残す。(B) は B1–B3 のロードマップと補題形の設計メモに留める。

## 4. 実行した PoC（standalone / opt-in）

`scripts/issue156_json_lean_poc.py` は default の `check` / `gen` / `signoff`
から呼ばれず、リポジトリにファイルを書かない。処理:

1. `--json` の Yosys JSON からモジュール・入力/出力/レジスタ名と幅を導出
   （emitter と同じ識別子正規化。不一致・未対応セルは fail-closed）。
2. 一時ディレクトリで `yosys -q -p "read_json <json>; write_smt2 <smt2>"`。
3. emitted Lean の `def step` / `def out` を制限 subset
   （`let`、`bif ... then ... else`、`BitVec` リテラル `N#W`、`+ - *`、
   `&&& ||| ^^^`、`~~~`、`== !=`、`&& ||`、`++`、比較、`s.field` / `i.field`）
   として parse し SMT2 へ翻訳。未対応構文はエラーで停止する。
4. z3 に `step` の「`<mod>_t s0 s1` かつ emitted 次状態と s1 のレジスタが
   不一致」を、`out` の「emitted 出力と `<mod>_n <port> s0` が不一致」を
   それぞれ問い合わせ、`unsat` を期待する。
5. `--sabotage` では Lean ファイル全体で最初の `1#1` を `0#1` に変えた版でも
   実行し、`sat` を検出することを sanity check する（step/out 本文への限定では
   なく、現行 counter ではその最初の出現が step 内にある）。

実行結果（`issue101_counter`、Yosys 0.71+164 + z3 4.15.5、および
Yosys 0.48+80 + z3 4.13.4 の双方で同一）:

```json
{
  "status": "pass",
  "module": "counter",
  "image_sha256": "23c3e5f2faff7113541dfa8f47277b13b19fa07eed64234ebef0a347d562ca60",
  "lean_sha256": "866ec3dddac6c0a71b3c0d3554d7de34e32c5c1b935f4fd14ef7f71d1a21704b",
  "checks": {
    "step": {"expected": "unsat", "actual": "unsat"},
    "out": {"expected": "unsat", "actual": "unsat"}
  },
  "sabotage": {
    "mutation": "first `1#1` -> `0#1` in whole Lean model text",
    "step": "sat",
    "out": "unsat",
    "detected": true
  }
}
```

- ツール未指定・PATH に無い場合は `error: yosys not found ...` を stderr に
  出して exit 2（成功を捏造しない）。
- **PoC の限界**: 対象は 1 モジュール・2 値・1 クロック・`step`/`out` のみ。
  `init`、階層、blackbox、抽象 memory、`$adff` 等の `async2sync` 前処理、
  47 セル全網羅、大きい画像は未対応または未実測。Lean カーネル検査・
  signoff ゲート・evidence への接続は未実装。翻訳器自身の正しさも
  独立証明していない。

## 5. 未実測点と将来ステップ

1. PoC 翻訳器の対応セル拡張（`~~~` / `++` / `getLsbD` / `extractLsb'` /
   シフト / `$bwmux` / `$bmux` / `$demux` / signed 比較）と全 47 セル網羅。
2. `$adff` 等を含む prim_fifo_sync へ拡張する場合の `async2sync; dffunmap`
   意味保存の扱いと、Yosys 版差（0.48/0.71）の遷移式差の確認。
3. 時間 budget・CI 統合コスト（OSS CAD Suite / z3 を CI に入れるか、opt-in
   計測に留めるか）。
4. Lean 側での SMT 結果消費（`bv_decide` 再検査、外部 proof replay、翻訳器の
   Lean 内定義化）。
5. 案 B の B1（`$mux` 補題）→ B2（counter 小 netlist 構造補題）→ B3（全セル）の
   実 Lean 証明と、emitter AST / pretty-print の設計変更。

時間 budget: 設計投稿後、PoC・テスト・文書を約 45–60 分で完了させ、重い
検証は早期に打ち切った（上記のとおり実走は小画像のみ）。

## 6. 非主張（non-claim）

- 本作業は JSON ↔ Lean の一般検証機能・emitter 正しさのカーネル証明・
  TCB 縮小を提供しない。PoC の `unsat` は Yosys `write_smt2`・翻訳器・
  z3 を含む trusted base 上での issue101_counter 限定の 1-step 実測である。
- `init` の一致、他 example・大規模回路・階層・X/Z・複数クロック・
  timing / synthesis は対象外。
- 既存の Lean 証明、fixture / 実画像の区別、frozen digest、evidence、
  sign-off の `exit == 0 && TIMEOUT == 0 && UNKNOWN == 0`、v0.5.8、
  卒業済み主張は一切変更しない。
