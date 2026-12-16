# issue #156 Task 5 前半 — モジュール境界/COI 分割による Assume-Guarantee 証明の検討

Planner 設計コメント（実装前投稿）:
https://github.com/kyama17/rtllink/issues/156#issuecomment-7784145978

対象: 大規模回路向けに、Yosys 側でのモジュール境界/COI 分割と Lean 側の
Assume-Guarantee (AG) 証明構造を検討する。本ファイルは**検討記録**であり、
実装済み機能・証明済み主張ではない。既存の `check` / `gen` / `signoff` の
デフォルト挙動、v0.5.8、frozen digest、既存 evidence / 門 / 卒業済み主張は
一切変更していない。

## 1. 結論（現在の到達範囲）

- 現行 generic emitter は単一クロック・2 値・フラット化済み 1 モジュールを
  入力にし、`GState` / `Input` / `Output` / `step` / `out` / `init` / `probe`
  を生成する。階層（サブモジュールインスタンス）は lowering せず、
  `$paramod...` セルは拒否、plain 子モジュールも名前付き出力ポートを解決できず
  拒否される（実測、§2.2）。
- 既存 COI は `cones.py`（pinned arbiter の word cone / helper 投影 /
  control-data 分離 / `bv_decide_plan`）、`bvdecide_large.py` の per-bit
  `cone_rows`、`bench_scale.py` の合成 cone inventory にある。**モジュール境界
  分割・階層解決・AG 契約・composition 定理は未実装**。
- Yosys 0.71+164（および 0.48+80 の一部）で、`flatten` を省いた hierarchy 保持
  JSON が生成でき、既存 pipeline で再フラット化すると frozen fifo 画像と
  **バイト一致**することを実測した。`write_json -selected`、`blackbox`、
  `submod`、`expose -evert` の挙動も小さな例で確認した。
- Lean 側は各モジュールを独立遷移系として emit し、2 画像間の
  インタフェース写像・状態結合関係・assumption/guarantee を明示した
  `step_refines` / `init_refines` / `compose` 定理で構成する案を具体化した。
  COI 分割が等価性を保つための条件と落とし穴は §4 に列挙する。
- `scripts/issue156_ag_poc.py` は standalone / opt-in の構造解析 PoC で、
  階層保持 JSON のモジュールグラフ・インスタンス接続・境界停止 COI 集計と、
  `--yosys` 指定時の実測（temporary dir のみ）を行う。Lean 生成・AG 証明・
  性能改善の主張は行わない。未実測点は §7 に明記する。

## 2. 実測（Yosys 0.71+164 / 0.48+80、一時ディレクトリ）

リポジトリの RTL / pinned JSON は変更せず、`/tmp/opencode` 配下で実行した。
Yosys バイナリは OSS CAD Suite の 0.71+164
（`git sha1 9e75a4385`）と 0.48+80（`git sha1 76d85fefa`）を使用した。

### 2.1 hierarchy 保持と round-trip

- `prim_fifo_sync`（Depth=2, Width=8, Pass=0, OutputZeroIfEmpty=1, Secure=0,
  NeverClears=0、既存 patch 済み一時コピー）を
  `read_verilog -sv ...; chparam ...; hierarchy -top prim_fifo_sync; proc; opt_clean; write_json`
  （`flatten` なし）で出力:
  - 2 モジュール: `prim_fifo_sync` 27 cells（うち 1 個が
    `$paramod$...prim_fifo_sync_cnt` インスタンス、leaf 26）+
    `prim_fifo_sync_cnt` 23 cells。
  - leaf 合計 49 cells は frozen フラット画像の 49 cells と一致。
  - この hierarchy JSON に既存と同じ
    `flatten; delete t:$scopeinfo; opt_clean; write_json` を適用すると
    frozen image と SHA-256 が完全一致:
    `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`。
- `prim_arbiter_ppc`（N=8, EnDataPort=0, DW=32）:
  - 2 モジュール: `prim_arbiter_ppc` 12 cells（1 instance + leaf 11）+
    `$paramod\prim_leading_one_ppc\N=32'...1000` 15 cells。
  - leaf 合計 26 cells は pinned N8 画像の 26 cells と一致（census も一致）。
  - Yosys 0.48+80 でも同じ 2 モジュール / 12+15 cells。
  - 今回の一時コンパイルは `src` に絶対パスが入ったため pinned SHA とは一致
    しない。hierarchy JSON → flatten の round-trip 自体は同一 SHA
    （先頭 `ccbfe3d327884609...`）で安定した。
- `scripts/issue156_ag_poc.py --yosys <yosys>` の実測でも同じ
  `hierarchy_modules` / `flat_cells=26` / `selected_cells=12` を再現する。

### 2.2 選択・blackbox・submod・expose・現行 emitter の反応

- **`write_json -selected`**: 選択モジュールのみ出力できる。
  `prim_fifo_sync_cnt` 単体（23 cells）は現行 `GenericImage` で受理・emit 可能
  （state 2）。親単体（`top_sel.json`）は子参照を残すため拒否される。
  多モジュール JSON を `module` 未指定で渡すと
  `ambiguous modules [...]` で拒否される。
- **現行 emitter の拒否（実測）**:
  - hierarchy JSON の親 `prim_fifo_sync` / `prim_arbiter_ppc` は
    `unsupported cell type '$paramod...'`（Refusal）。
  - `blackbox <child_module>` は子を 0 cells + `blackbox` 属性にするが、親の
    インスタンスセル型は `$paramod...` のまま残るため同じく拒否される。
  - パラメータなしの plain 子モジュール（type `child`、出力ポート `q`）では、
    コンストラクタは通るが render 時に `net bit ... is undriven` で拒否される
    （現行の非 `$` セル抽象化は出力ポート名 `Y` / `Q` を前提としており、
    サブモジュールの名前付きポートを解決しない）。
- **`submod -name split_grp`**: 階層 JSON の選択セル群を新規モジュールへ
  切り出せる（arbiter 例: `split_grp` 12 cells + 親 1 cell + child 15 cells）。
  フラット設計から任意のセル群境界を作れるが、変換前後の意味等価性は別途証明が要る。
- **`expose -evert`**: インスタンスを親の追加ポートに変換してインスタンスを
  除去できる（arbiter 例: 親 22 ports / 11 cells、child 15 cells）。
  境界を明示ポートとして切断する用途に使えるが、こちらも意味等価性は別途必要。
- **複数クロックの小さな例**: `top`（`clk_a` レジスタ）+ `child`（plain モジュール、
  `clk_b` レジスタ、出力 `q`）を hierarchy 保持で書き出すと、子単体は単一
  クロックとして emit 可能だが、フラット化すると現行 emitter は
  `multiple clock domains are out of scope: (2,), (3,)` で拒否する。
  階層のまま親を blackbox 抽象すると子クロックの制約が境界の外に隠れるため、
  分割時にはグローバルなクロック/リセット契約が必須である。

### 2.3 既存スケール実測との関係

`docs/benchmark_scale.md` の実 Lean 計測（issue #136、opt-in）:

| N | cells | obligations | wall (s) | SAT+tactic 推定 (s) | kernel/LRAT 推定 (s) | no-SAT wall (s) |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 80 | 49 | 3.852 | 1.432 | — | 2.420 |
| 16 | 184 | 65 | 4.116 | 1.664 | — | 2.452 |
| 32 | 408 | 97 | 5.466 | 2.656 | — | 2.811 |
| 64 | 888 | 161 | 9.414 | 6.677 | 1.618 | 2.737 |
| 128 | 1912 | 289 | 20.270 | 16.917 | 7.875 | 3.353 |

- N=128 の合成画像は **単一フラットモジュール**で階層を持たないため、
  モジュール境界分割の対象にならない。既存の per-cone COI / control-data 分離で
  atom 数を縮小しているが、worst の `data_o` cone は 128 data atoms +
  7 select atoms のまま分割される。
- 既存 obligations は cone/copy ごとの固定幅ビット演算同一性
  （`x &&& y = y &&& x`）という **SAT/LRAT プロキシ**であり、ネットリストの
  1-step 等価そのものではない。N≥64 のボトルネックは SAT+tactic と
  kernel/LRAT 推定であり、AG 境界分割の効果は実 RTL/階層設計で別途計測が必要。

## 3. 提案する Assume-Guarantee 証明構造（Lean）

### 3.1 モジュールモデルと分割単位

- 第一の分割単位は Yosys の**インスタンス境界（モジュール単位）**とする。
  必要なら `submod` / `expose -evert` でセル群や明示ポート境界を追加候補にする。
- 各モジュール M を独立遷移系として emit する:

  ```text
  Model M = (State_M, Iface_M, Out_M, init_M, step_M, out_M)
  ```

  `step_M` は 1 クロックエッジ、`out_M` は現在状態と入力からの組合せ出力。
  親モジュールの状態は「親ローカル状態 + 全子インスタンスの状態の直積」、
  `step_Top` は親 glue ロジックで子入力を算出し、子 `step` を適用して
  子出力を親ロジックへ戻す。

### 3.2 インタフェース契約

各インスタンス/モジュールの 2 画像 A/B 間契約として、機械可読 JSON に束ねる:

- 入力写像 `φ_I : Iface_A → Iface_B`（ポート名・ビット幅・スライス・定数・
  符号拡張・未接続の扱いを含むビット対応）
- 出力写像 `φ_O : Out_A → Out_B`
- 状態結合関係 `R_M : State_A → State_B → Prop`（レジスタ名/順序対応、
  未対応ビットの明示）
- 環境前提 `Assume_M`（入力トレース/1-step 入力条件: クロック/リセット極性、
  2値性、グローバル制約、子を駆動する親 glue の前提など）
- 保証 `Guarantee_M`（出力・次状態の観測境界契約）
- 画像 SHA-256、モジュール別 JSON ハッシュ（または分割ハッシュ）、
  インスタンスパス対応を束ねる。画像間で分割が異なる場合は正規化した
  インスタンスパス/ポート対応を要求し、対応不能なら fail closed。

### 3.3 Lean 推論規則（具体的な定理形の雛形）

```lean
-- 各モジュールの 1-step refinement（観測境界は全出力 + 次状態）
theorem step_refines {S_A S_B I_A I_B O_A O_B}
    (mA : Model S_A I_A O_A) (mB : Model S_B I_B O_B)
    (φI : I_A → I_B) (φO : O_A → O_B) (R : S_A → S_B → Prop)
    (hInit : R mA.init mB.init)
    (hStep : ∀ sA sB iA, R sA sB →
      R (mA.step sA iA) (mB.step sB (φI iA)))
    (hOut : ∀ sA sB iA, R sA sB →
      φO (mA.out sA iA) = mB.out sB (φI iA)) :
    ...
```

- AG 版ではモジュール M ごとに `Assume_M` の下で `Guarantee_M` を導く
  `module_contract` を置き、親側で子の前提が実際の環境（親 glue が生成する
  入力）で成立することを証明する。相互に assume し合う循環は禁止し、
  グローバル結合関係またはコインダクションで健全性を担保する。
- **compose**: 親の `R_Top` を「全子インスタンスの `R_M` の連言 + 境界ネット/
  glue ビットの等式（または親ローカル状態の結合）」と定義する。子の
  `step_refines` と、子を除く親 glue 領域のビット等価（親の
  `step_refines` / 組合せ証明）から `R_Top` の保存を証明し、
  `hInit` と帰納法で任意サイクル `n` の trace/out 等式を得る。これは Lean の
  通常定理（新規 axiom / `native_decide` / `sorry` なし）として表現できる。
- **既存証跡との整合**: 既存 `independent-image` / `lean-equiv` は画像全体の
  2 画像 step/out 等価を束ねる。AG 版は「モジュール境界ごとの `module_contract`
  + 親 glue 証明 + composition 定理」を、画像 SHA・モジュールハッシュ・
  インタフェース写像・axiom 監査付きで同じ証跡スキーマへ **additive** に
  追加する設計とする。既存 frozen 画像・定理・gate の主張は変えない。

## 4. COI 分割が equivalence を保つ条件と落とし穴

1. **網羅性**: 全出力ビットと全 storage D ビットが、子モジュール保証・
   親 glue 証明・親ローカル状態のいずれかで覆われること。子出力を単なる
   自由入力（現行 blackbox 抽象）に置き換えるだけでは over-approx になり、
   子の保証 (`Guarantee_M`) が必須。
2. **共有状態・メモリ**: 複数モジュールから共有/書き込みされる状態や
   抽象メモリ（`memory_blackbox`）の保持値はインタフェースに明示するか
   状態結合関係に含める。現行 generic emitter の抽象メモリは読み出しを
   自由入力にするため、保持値等価は主張できない。
3. **glue logic**: インスタンス間の接続式、幅変換・切り詰め・符号拡張・
   定数・未使用ポート・mux 選択は親の証明対象。境界だけで切ると glue の
   バグが漏れる。
4. **複数サイクル相互依存**: モジュール間フィードバックや複数サイクルに
   またがる状態依存は 1-step COI では閉じない。`compose` は全子の `R_M` と
   境界等式を同時に保つグローバル不変条件で帰納する。
5. **reset / async / 初期状態**: 非同期リセットは emitter 上 `init` の
   リセット値と `step` 内 reset 上書きで表現される。リセット値や
   `under_rst` の差は `hInit`・不変条件・warm-up 契約で扱い、raw `init` 差を
   暗黙に同一視しない。非同期イベント順序・メタステーブリティ・CDC は対象外。
6. **順序/同時性/クロック**: 単一クロック・1 エッジ=1 step をグローバル契約にし、
   階層の内側に別クロックを隠さない（§2.2 の tiny 例）。分割時に追加の
   レイテンシを挿入しない。組合せサイクルは拒否または別契約。
7. **状態対応とパラメータ**: `$paramod...` 名、レジスタ名/順序、最適化で
   消えたセルの差は `R_M` で明示。画像間で分割が異なる場合は正規化された
   インスタンスパス対応が必要。
8. **X/Z・2値性**: 2 値モデルのまま。X/Z を COI 外へ落としたり暗黙 0 と
   みなさない。

## 5. 将来の実装ステップ

1. **opt-in hierarchy pipeline**: `flatten` なしの `hierarchy; proc; opt_clean;
   write_json` と `-selected` 抽出、複数モジュール JSON のインスタンス解決
   （`$paramod` を blackbox でなくインスタンスとして扱う）。既存 default
   pipeline と frozen 画像は不変。
2. **境界 COI / 契約生成**: ポート/ビット写像、状態対応、インスタンス接続、
   親 glue セル集合、モジュール別ハッシュを生成。COI は子内部へ降りず、
   子出力を「契約付き境界変数」として扱う。
3. **hierarchical emitter**: 各モジュールの Lean `Model` 生成 + 親の
   インスタンス/glue 接続 + `submod`/`expose -evert` による明示切断 +
   Lean composition 定理テンプレート。既存 generic emitter のデフォルト
   挙動・生成物は変えない。
4. **AG 証跡の additive signoff 接続**: 画像/モジュールハッシュ、契約写像、
   子証明、glue 証明、composition 定理、axiom 監査を opt-in 証跡として追加し、
   `verify-signoff` で Lean を再実行せず bytes/宣言を検証する。
5. **実測/ベンチ**: 階層のある実 RTL/合成設計で分割後の SAT+tactic/kernel
   コストと obligation 数を比較する。フラットな `bench_scale` は階層を
   持たないので、別途 `submod`/COI 分区で検証する。

## 6. 小 PoC と実行結果

追加ファイル: `scripts/issue156_ag_poc.py`（standalone / opt-in、stdlib のみ。
`check` / `gen` / `signoff` からは呼ばず、既存ファイルを書き換えない）。

```bash
# Yosys 非依存の内蔵 2 モジュール例（モジュールグラフと境界停止 COI）
python3 scripts/issue156_ag_poc.py

# 階層保持 JSON の解析
python3 scripts/issue156_ag_poc.py --image path/to/hier.json --module TOP

# 実 Yosys での hierarchy / selected / flatten round-trip 実測（一時 dir のみ）
python3 scripts/issue156_ag_poc.py --yosys /tmp/opencode/ocs-second/oss-cad-suite/bin/yosys
```

実測出力（Yosys 0.71+164、arbiter N=8 EDP=0 DW=32）の要点:

- `hierarchy_modules`: `prim_arbiter_ppc` 12 cells +
  `$paramod\prim_leading_one_ppc\N=32'...1000` 15 cells、
  `hierarchy_leaf_cells=26`、`flat_cells=26`、`selected_cells=12`。
- 親 `prim_arbiter_ppc` の出力 cone は子出力を境界として停止する:
  `gnt_o` は `boundary_atoms=9`（`ready_i` + 子 `leading_one_o[0..7]`）、
  `idx_o` は子 `idx_o[0..2]`、`valid_o` は `req_i[0..7]`。
  子 `prim_leading_one_ppc` の各出力 cone は `in_i[0..7]` の 8 boundary atoms。
- これは**構造集計のみ**で、子出力の実際の値を親へ伝える保証ではない。
  AG 証明では子モジュールの `Guarantee` がこの境界変数を拘束する必要がある。

**PoC の限界**:

- Lean モデル/AG composition 定理の生成・型検査・証明は未実装。
- 実 RTL/大規模設計での性能改善、`bv_decide` 再実行、`bench_scale` の
  数値更新は行っていない。
- Yosys hierarchy JSON の意味論を証明したことにはならない。COI 集計は
  構造解析であり等価性証明ではない。
- `$paramod` の canonical 化、分割間対応、glue 領域の自動抽出と証明、
  複数クロック/非同期/inout は未実装・未実測。

## 7. 未実測・未達（正直な記録）

- 階層をまたぐ inout/トライステート、非同期 FIFO の複数クロック階層、
  `equiv_make` / `equiv_induct` 等の Yosys 形式等価との連携。
- 実 RTL 大規模設計での AG 分割後の Lean `bv_decide` / kernel 検証コスト。
- hierarchical emitter の生成物の型検査・2 画像等価証明・axiom 監査。
- 画像間で分割が異なる場合のインスタンス対応・状態対応の正規化。
- 本タスクは「検討」であり、上記いずれも達成済みとは主張しない。

## 8. 非主張（non-claim）

- Assume-Guarantee 証明機能、階層 emitter、大規模 `bv_decide` 高速化は
  **未実装**。実 RTL の AG 証明成立、スケール短縮、新規等価証跡はない。
- Yosys 0.71/0.48 の実測は一時ディレクトリでの階層/選択/blackbox/submod/
  expose/roundtrip に限る。リポジトリの RTL・既存例・frozen digest・evidence・
  sign-off 門は不変。
- v0.5.8、既存の合格済み主張、`exit == 0 && TIMEOUT == 0 && UNKNOWN == 0`、
  既存 benchmark 数値は不変。複数クロック・非同期・X/Z・タイミング・合成
  正当性・Yosys/Lean TCB の縮小は主張しない。

## 9. 時間 budget（記録）

- 調査・実測・Planner 設計コメント投稿: 約 25–30 分で完了。
- 文書 + PoC + 軽量テスト: 約 30–40 分。
- commit / push / PR 作成・軽量検証: 約 10–15 分。重い Lean / Yosys 実証は
  再実行せず CI に委ねる。
