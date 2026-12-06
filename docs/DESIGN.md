# `rtllink` 初期設計メモ（v0.1 MVP）

## 1. コンセプトと差別化

未改変の Verilog/SystemVerilog をオープンソースの Yosys（`yosys-slang` 対応）経由で Lean 4 遷移モデルへ接続し、クロスチェック・空虚性（vacuity）検査・決定的ミューテーションによる仕様盲点監査（`audit`）・Stateful X-Optimism 検査（`xcheck`）を 1 つの `design.toml` から実行できる実用 CLI。

* **純オープンソース完結**（商用 EDA 非依存）
* **最小 TCB と実用スケールの両立**（小規模は Lean カーネル `decide`、中〜大規模はワードレベル `BitVec`＋`bv_decide` へ拡張可能な二層設計）

## 2. リポジトリ構成

```text
rtllink/
├── README.md
├── LICENSE                       # Apache-2.0
├── lean-toolchain
├── lakefile.toml                 # [[lean_lib]] RTLLink
├── pyproject.toml                # CLI エントリポイント: rtllink
├── lean/
│   └── RTLLink/
│       ├── Machine.lean          # 同期・マルチクロック遷移機械
│       ├── Cells.lean            # Yosys セル意味論（Bit / BitVec）
│       ├── XVal.lean             # 4値・Stateful X 意味論（Paper 8 移植）
│       ├── CDC.lean              # 非決定性 resolve / Gray 補題（#58 移植）
│       ├── Audit.lean            # vacuity / mutant 検証ヘルパ
│       └── Reduce.lean           # 将来用: 遅延コーン展開タクティク
├── cli/
│   └── rtllink/
│       ├── cli.py                # サブコマンド定義
│       ├── config.py             # design.toml パーサ＆バリデーション
│       ├── yosys.py              # Yosys / yosys-slang ドライバ＋SHA記録
│       ├── ir.py                 # Yosys JSON → 内部 IR（inventory）
│       ├── emit_lean.py          # Lean 4 モデル＋Spec 雛形出力
│       ├── crosscheck.py         # 独立セカンド実装による差分テスト
│       ├── audit.py              # spec_blindspot ミューテーション監査
│       ├── xcheck.py             # Stateful X 検査＋VCD 反例出力（M2）
│       └── report.py             # report.json / report.md 生成
├── examples/
│   ├── prim_fifo_sync/           # OpenTitan 同期 FIFO（M0 基準ベンチ）
│   ├── prim_arbiter_ppc/         # OpenTitan アービタ＋Liveness（M1）
│   └── prim_fifo_async/          # OpenTitan 非同期 FIFO＋CDC（M1）
├── tests/                        # pytest ユニット＆回帰テスト
└── docs/
    └── DESIGN.md
```

M0 では `lean/RTLLink/` に `Protocol/`（`ValidReady`, `SyncFifo`）と
`Spec/`（`RtlSyncFifo`, `Gen/PrimFifoD2`, `PrimFifoLink`）を追加している。
これは `Machine.lean` の遷移機械を実際に外部 RTL へ接続するために必要な
最小の層であり、M1 以降もそのまま拡張できる。

## 3. `design.toml` スキーマ（v0.1）

```toml
[design]
name = "prim_fifo_sync"
top = "prim_fifo_sync"
sources = ["rtl/prim_fifo_sync.sv"]
include_dirs = ["rtl/inc"]
defines = {}
params = { Width = 4, Depth = 2, Secure = 0 }
frontend = "yosys"                # "yosys" | "slang" (M1 で追加)
shims = ["shims/vbits_stub.sv"]   # 任意

[clock]
ports = ["clk_i"]                 # 複数クロック時は ["clk_wr_i", "clk_rd_i"]

[reset]
port = "rst_ni"
active_low = true

[lean]
spec = "Spec.lean"                # ユーザー記述または生成された仕様
backend = "decide"                # "decide" | "bv_decide" (M3 で追加)
allowed_axioms = ["propext", "Classical.choice", "Quot.sound"]

[crosscheck]
simulator = "iverilog"            # "iverilog" | "verilator"
vectors = 2000
seed = 1

[audit]
enabled = true
max_mutants = 64
vacuity_traces = 3
emit_templates = true             # 生存ミュータントに対する補強定理雛形を出力
lean_timeout_s = 300              # Lean 1 呼び出しの上限（1..3600 秒、省略時 300）

[xcheck]
enabled = false                   # M2 で有効化
emit_vcd = true
```

### M0 のスキーマ拡張

CI 環境に Yosys / Icarus が無いため、M0 では次のテーブルを追加した。

```toml
[netlist]
image = "data/prim_fifo_d2_w8.json"
sha256 = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"
yosys = "0.71+164 (git sha1 9e75a4385)"
pipeline = "..."                  # 画像の再生成レシピ（build.sh と同一）

[lean]
model = "../../lean/RTLLink/Spec/Gen/PrimFifoD2.lean"  # gen の出力先
```

`crosscheck.simulator = "python"` は、Yosys JSON を 49 セルビット Accurate に
直接評価する独立セカンド実装（emitter とはコードを共有しない）を選ぶ。
`iverilog` / `verilator` が使える環境では M1 で切り替える。

## 4. CLI コマンドと CI 契約

| コマンド | 役割 |
| --- | --- |
| `rtllink doctor` | `yosys` / `yosys-slang` / `iverilog` / `lake` の環境チェック |
| `rtllink init <dir>` | RTL から `top`・clock・reset を推定し `design.toml` と `Spec.lean` 雛形を生成 |
| `rtllink inventory design.toml` | セル種別・未対応構文・未書込メモリ（`const-x lane`）・クロックドメインを診断 |
| `rtllink gen design.toml` | Yosys JSON（SHA-256 記録）→ Lean 4 遷移モデルを生成 |
| `rtllink crosscheck design.toml` | 生成 Lean モデルとシミュレータのビット一致を検証 |
| `rtllink audit design.toml` | `spec_blindspot` 実行（ミュータント殺傷率・生存リスト・vacuity・axiom 検査） |
| `rtllink xcheck design.toml` | Stateful X-Optimism 検査（反例時は VCD 出力） |
| `rtllink check design.toml [--json]` | 上記を一括実行し `report.json` / `report.md` を出力 |

* **CI Exit Code**: `0` = 全ステップ PASS / SKIP かつ TIMEOUT / UNKNOWN = 0、
  `1` = 1 件以上 FAIL / ERROR、`2` = 設定・引数エラー、
  `3` = FAIL / ERROR はないが 1 件以上 TIMEOUT / UNKNOWN（未判定）。
  `3` は PASS ではなく、**sign-off は拒否**（再実行または性能改善後に再判定）。
* **sign-off 条件**: `exit == 0 && summary.TIMEOUT == 0 && summary.UNKNOWN == 0`。
  exit と summary の両方を見る（defense-in-depth）。`report.json` の
  `schema_version` は 2（status の意味拡張）。
* **`--lean-timeout <秒>`**: `audit` / `check` に追加。優先順位は
  `--lean-timeout` > 環境変数 `RTLLINK_LEAN_TIMEOUT` > `[audit] lean_timeout_s` >
  既定値 300。範囲は 1〜3600 秒で、外れると exit 2。`report.json` の
  `detail.timeout_s` / `detail.timeout_source` に必ず記録する。

### audit の未判定意味論

`StepResult` / `report.json` の status は `PASS` / `FAIL` / `SKIP` / `ERROR` /
`TIMEOUT` / `UNKNOWN` の 6 値。`SKIP` は「やらない」、`TIMEOUT` / `UNKNOWN` は
「実行したが判定できなかった」で混同しない。`ERROR` は Python 側の例外のみ。

1 回の Lean 呼び出しは `classify_lean(rc, output)` で分類する:
`rc=0` → `ok`（vacuity OK／mutant survived）、`rc>0` → `fail`（型エラー＝証明失敗／
mutant killed）、タイムアウト（`rc=None` + `timed out after`）→ `timeout`、
シグナル死（`rc<0`、例 `SIGTERM=-15`）と `cannot run lake` → `unknown`。
シグナル死を「killed」と数える旧判定は誤りで、未判定は killed 率の分母
（`mutants_evaluated = killed + survived`）から除外し `killed=null` とする。
表示は `mutants=<killed>/<evaluated> killed (+<unknown> UNKNOWN)`。

集約 status の優先順位は **FAIL > TIMEOUT > UNKNOWN > PASS**（本物の反例を
未判定で隠さない）。vacuity は `vacuity_ok` を tri-state（true/false/null）とし、
`vacuity_status` / `vacuity_reason` を併記する。

**既定値 300 秒の根拠**: 旧コードのハードコード値を据え置き互換性を保つ。
開発マシンの実測（`prim_fifo_sync`）では legacy audit 全体が約 23 秒、
Lean 1 呼び出しは 3〜4 秒（6 起動）で、300 秒は約 75 倍のマージンがある。
`prim_fifo_async` / `prim_arbiter_wide` が超過するのは「証明が遅い」のであって
「証明が偽」ではない。**既定値を引き上げて PASS にする操作は sign-off で認めない**
（上書きは再現テスト／性能測定に限定し、根拠を PR に記録する）。恒久対策は
#1（lean-meta backend の単一プロセス化）／#4／#5 の性能改善。

## 5. マイルストーン（小さく縦貫させる順）

1. **M0（縦貫 MVP）**: リポジトリ作成＋`SilicaMine` から最小限のコアを移植し、`examples/prim_fifo_sync` 1 本が `rtllink check`（`inventory` → `gen` → `crosscheck` → `audit`）で Exit 0 を返す状態を作る。
2. **M1（OpenTitan 3 部作＋`yosys-slang`）**: `prim_arbiter_ppc` と `prim_fifo_async` を `examples/` に追加し、`frontend = "slang"` 対応で手書き shim を最小化。
3. **M2（`xcheck` 統合）**: Paper 8 の `XVal.lean` を組み込み、`rtllink xcheck`＋VCD 反例出力を実装。
4. **M3（中〜大規模スケール）**: ワードレベル `BitVec` エミッタ＋遅延コーン展開＋`bv_decide` バックエンドを追加し、数百〜数千セル級ブロックへ拡張。

## 6. M0 の信頼境界（TCB）

* 入力画像 `prim_fifo_d2_w8.json` の SHA-256（`7be1fd1f…`）と 49 セルの census。
* Yosys 0.71 の JSON シリアライズと、OpenTitan の記憶領域平坦化パッチ＋
  `prim_util_pkg` の `vbits` shim。主張は**改変済み netlist** に対するもの。
* emitter の P1–P9 認識規則（SHA / port / parameter / census / reset / clr /
  128 の control assignment、storage の書込み・読出しコーン）。
* Lean 側は `decide` / `simp` / `fin_cases` のみ。`native_decide`、
  `bv_decide`、独自 axiom は使わない（`audit` が検査する）。
* クロスチェックは emitter とコードを共有しない独立実装（JSON を直接評価）。

詳細な証明と非主張は `SilicaMine` の `Spec/YosysPrimFifo.lean` と
`research/tasks/opentitan-fifo/` を参照。

## 7. M1 の実装メモ

M1 では `examples/prim_arbiter_ppc`（18 セル、`N=4, EnDataPort=0`）と
`examples/prim_fifo_async`（59 セル、`Depth=4, Width=8`、2 クロック）を追加した。
Lean 側は `RTLLink.Protocol.RoundRobinArbiter` /
`RTLLink.Spec.PrimArbiterPpcLink` / `RTLLink.Spec.ArbiterLiveness` と
`RTLLink.Protocol.CdcFifo` / `RTLLink.Spec.PrimFifoAsyncModel` /
`RTLLink.Spec.CdcFifoAsync` を追加し、生成モデルはそれぞれ
`RTLLink.Spec.Gen.PrimArbiterPpcN4` / `RTLLink.Spec.Gen.PrimFifoAsyncD4W8` に
配置する。

`frontend = "slang"` のドライバ（`cli/rtllink/yosys.py`）は
`yosys -m <slang.so> -p 'read_slang --std 1800-2017 -y <dir> <files>; ...'`
を組み立てる。slang は未改変 RTL を直接 parse できるため、
`prim_util_pkg` の `vbits` assignment-form shim、storage 平坦化パッチ、
arbiter の `data_i` shim は不要になる。ただし**ピン済み JSON は shim flow の
netlist** であり、slang で生成した JSON は `src` 属性とセル境界が異なるため
別イメージとして再 pin が必要（現状の CI はピン済み画像を消費する）。
`chparam` を `read_slang` の後で使うと parameter が効かないケースがあるため、
新しいブロックでは parameter 固定方法を検証してから再 pin する。

## 8. M2 の実装メモ

Paper 8 の 4 値・Stateful X 意味論を `RTLLink.XFreeRefinement`（9 定理）、
`RTLLink.XOptimismCheck`（23 定理）、`RTLLink.XVal`（Stateful X Detector、10 定理）へ
移植した。下支えとして `RTLLink.Protocol.SkidBuffer` と
`RTLLink.Spec.RtlSkid` も追加している。証明は元のまま（import / namespace のみ置換）。

`examples/skid_buffer_x` で `xcheck.enabled = true` とし、`rtllink xcheck` が
有限 4 値領域を全探索（7,344 checks）して X-optimism の具体例を記録する。
反例は `xcheck_counterexample.vcd` に出力する: reset で reg = X、1 クロックで
`underRst` 解除、X select が等しい既知 2 値を選ぶため実値は X-free なのに
detector は `top` を返す（保存的な過剰近似であり失敗ではない）。
`--sabotage` は `mux4` 表を 1 エントリ反転させ、checker が空洞でないことを示す。

M2 では skid buffer 用の netlist→Lean エミッタを追加しないため、この example の
`gen` ステップは pin 画像の SHA 検証のみ行い SKIP を返す（モデルはチェックイン済みの
`RTLLink.XVal` を使用）。ワードレベル エミッタは M3 で追加した。

## 9. M3 の実装メモ

2 つの pin 済みワードレベル画像（`prim_arbiter_ppc_n4_edp1_dw8.json` / 22 セル、
`prim_arbiter_ppc_n8_edp0_dw32.json` / 26 セル）から `BitVec` ベースの生成モデル
`RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8` /
`RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0` を出力する。

* **遅延コーン展開**: `RTLLink.Reduce` はゴールローカルのメモ表を持つ通常の
  MetaM タクティク。投影ヘッドだけを遅延展開し、`let` 列を一回で代入し、
  `MVarId.replaceTargetDefEq` に渡す。旧目標との定義同値はカーネルが再検査する
  ため、axiom / proof hole / `native_decide` を追加しない（`RTLLink.Tactics` の
  `hw_simp` 属性と併用）。
* **`bv_decide` バックエンド**: `RTLLink.BVDecideBridge` が `toNat` 再帰を
  `getLsbD` / `extractLsb'` 等のサポートされた操作へ書き換え、固定幅
  `BitVec` の補助定理を `bv_decide` で閉じる。arithmetic 3 モジュール
  （FullAdder / RippleCarryAdder / PrefixAdder）を併せて移植した。
  `bv_decide` は LRAT 検証用の生成 axiom を残すため、`design.toml` の
  `backend = "bv_decide"` を選んだ場合のみ audit がそれを許可する
  （手書き axiom と `native_decide` は引き続き拒否）。
* **スケール**: 独立 crosscheck は 3 画像のセルコーンを整数で評価し、
  到達可能 / 非不変マスクを含め 62,744 checks を実行する。

大了なブロック（数百〜数千セル）への本格的な拡張は、必要なセル意味論の追加と
コーン展開のチューニングを含む今後の作業として残す。

## 10. issue #2 / PR1: コーン棚卸し（pure Python）

`cli/rtllink/cones.py` は `PpcLargeImage.bit_ast` / `cell_ast` の AST を再利用し、
レジスタの `D` bus と output port を語単位の root に、atoms（reg Q / input /
const）と依存セルを集める。`PpcLargeImage` の全列挙 concrete 検証は行わず、
SHA / census / port / producer の pin 検査と AST 構築だけを実行する。
emitter・生成 Lean・example・`design.toml` は一切変更しない。

`cone_inventory(json_path, key="n8_edp0_dw32")` と
`python3 -m rtllink.cones --json <path>` が同じ表を返す（N8 / EDP0）:

| cone | kind | 非 const atoms | cells | cases (2^atoms) |
|---|---|---|---|---|
| `mask_next` (Mask) | reg (8) | mask[0..7], req[0..7], ready (17) | 16 | 131072 |
| `gnt_o` (Gnt) | output (8) | 同上 (17) | 12 | 131072 |
| `idx_gnt` (IdxGnt) | output (8) | 同上 (17) | 19 | 131072 |
| `backpressure` (Backpressure) | output (3) | 同上 (17) | 24 | 131072 |

基底コーンとして `idx_o`（mask+req / 18 cells）、`valid_o`（req / 1 cell）、
`data_o`（const 1 / 0 cells）も併せて返す。`idx_gnt` は `idx_o` + `gnt_o`、
`backpressure` は `mask_next` + `idx_o` の 2 段合成。`cases` は helper 前の
入力空間であり、手動版の helper（`arbReq` 8 bit = 256 点）は後続 PR で導入する。

## 11. issue #3 / PR2: wide crosscheck の bit-slicing

`cli/rtllink/bitslice.py` は「パターン = 任意精度 int の 1 bit」を `CHUNK=4096`
でまとめ、and/or/xor/not/mux/reduce_or/logic_* と語内シフトをスライスで評価する
（add/sub/mul/eq/shift は scalar fallback）。`crosscheck.py` の wide evaluator だけが
これを使い、各チャンクの期待値/実測値スライスが完全に一致した場合に限り
`checks += len(chunk)` を一括で加算する。少しでも不一致なら元の per-pattern ループへ
戻すため、checks=62,744・failure ラベル・sabotage 検出は不変である。
emitter / Lean / 他の evaluator / JSON キャッシュ / ProcessPool は今回の範囲外。
