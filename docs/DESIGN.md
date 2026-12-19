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
name = "prim_fifo_sync"          # 表示ラベルのみ。動作選択には使わない
emitter = "fifo_d2"              # 【必須】enum。下記 EMITTERS から選択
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
exhaustive_limit = 16384         # opt-in: この space を超えたときだけ hybrid
vectors = 2000                    # hybrid では LCG 抽選回数、generic では probe 数（1..32）
seed = 1                          # hybrid / generic の自前 LCG シード

[audit]
enabled = true
max_mutants = 64                  # 評価する mutant ファイル数の上限（1 以上）
vacuity_traces = 3                # deprecated: target 固定、非既定値は警告
lean_timeout_s = 300              # Lean 1 呼び出しの上限（1..3600 秒、省略時 300）
jobs = 4                          # process backend の並列度（1..32、省略時は自動）

[xcheck]
enabled = false                   # M2 で有効化
emit_vcd = true
```

### M0 のスキーマ拡張

CI 環境に Yosys / Icarus が無いため、M0 では次のテーブルを追加した。

```toml
[netlist]
image = "data/prim_fifo_d2_w8.json"
module = "prim_fifo_sync"         # 【必須】Yosys JSON の module 名
sha256 = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"
yosys = "0.71+164 (git sha1 9e75a4385)"
pipeline = "..."                  # 画像の再生成レシピ（build.sh と同一）

[gen]
out = "gen/PrimFifoD2.lean"       # 【必須】design.toml の親配下の相対パス

[lean]
model = "../../lean/RTLLink/Spec/Gen/PrimFifoD2.lean"  # 読み取り専用の参照モデル
```

`[lean] model` は `audit.scan_axioms` と Lean link が import する**参照モデル**であり、
CLI はここへ書き込まない。`gen` の書き込み先は `[gen] out` のみ（下記 §12）。
`sha256` / `yosys` / `pipeline` は 64-hex（sha256）または sentinel `"unpinned"` を
取り、《`doctor` のみが unpinned を許可》する（§12）。

`crosscheck.simulator = "python"` は、Yosys JSON を 49 セルビット Accurate に
直接評価する独立セカンド実装（emitter とはコードを共有しない）を選ぶ。
`iverilog` / `verilator` が使える環境では M1 で切り替える。

### issue #11: 未使用キーの状態（v0.1）

| キー | 状態 | 意味 |
| --- | --- | --- |
| `crosscheck.vectors` / `crosscheck.seed` | `module_dict()` 経由で受け渡し | generic emitter / `target = "generic"` では probe 数 / LCG シードとして消費され、`exhaustive_limit` 未設定でも警告なし（§17.3）。それ以外は `exhaustive_limit` 未設定なら exhaustive のみなので効かず、非既定値は警告。limit 設定時は hybrid の LCG 探索で消費する（下記 §11.1）。 |
| `crosscheck.exhaustive_limit` | opt-in（既定なし） | 正の整数。vector space が閾値を超えたときだけ hybrid に切り替える。未設定なら従来どおり全列挙。 |
| `audit.max_mutants` | 有効 | 既定 64。ディスク上の mutant が上限を超えたときだけ author 交互（implementer / indep_）で先頭 N 件を選ぶ。上限発動時のみ `mutants_total_on_disk` / `mutants_limit` / `mutants_capped=true` と message suffix を足す。kill 率の分母は絞られるので sign-off の近道にしない。`<= 0` は ConfigError（exit 2）。 |
| `audit.vacuity_traces` | deprecated | トレースは crosscheck target の固定コードに埋まっており、数を変えると #3 の exact checks 回帰が壊れる。既定 3 は警告なし、それ以外は警告。 |
| `audit.emit_templates` | 削除（レガシーキーは無視） | audit はファイルを書かない（§4 の `--no-write` / `--no-report` 契約も同じ）。`init` テンプレートと本スキーマから削除。同梱例は互換性のため従来の記述を残しており、parse はするが読まない。 |

generic 以外の target で `vectors` / `seed` を書き換えても exhaustive の checks
数・failure ラベル・report キーは不変（3,884 / 38,270 / 598 / 7,344 / 62,744）。
hybrid の report に限り選択メタデータを追加する（§11.1）。なお `544` は同梱 5 example / xcheck の
実測では観測されないため、回帰契約には上記 5 値を固定する。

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
| `rtllink check design.toml [--json] [--skip-crosscheck] [--no-write] [--no-report]` | 上記を一括実行し `report.json` / `report.md` を出力 |
| `rtllink report design.toml [--junit PATH] [--sarif PATH] [--from REPORT\|-] [--signoff PATH] [--json]` | `report.json` / `signoff.json` から advisory な JUnit XML / SARIF 2.1.0 を射影（issue #74） |

* **`check --json` の出力チャネル（issue #10）**: stdout は JSON 1 オブジェクト
  のみ。要約行・step 一覧・`reports:` パスは stderr にも出さず抑制する
  （他 subcommand と同じ「`--json` = データは stdout だけ」という不変条件）。
  ERROR step の canonical `error: ...` 行（と `RTLLINK_DEBUG=1` の traceback）
  は従来どおり stderr のみなので、#8 の「1 行」契約と共存する。
  通常モードの stdout と `report.json` の内容は不変。
 * **警告のチャネル（issue #11）**: `load_config()` が `cfg.warnings` を一度だけ
   組み立て（TOML の table / key 順、重複除去）。human モードは成功経路の末尾で
   `warning: ...` 行を stderr に 1 回だけ出し、エラー経路では出さない。#8 の
   canonical error は引き続き stderr のちょうど 1 行。`--json` は stderr に
   何も出さず、出力 JSON のトップレベルに `warnings` 配列を足す（`check --json`
   は `build_report()` 経由で `report.json` と同一）。警告は step ではなく
   `summary` / sign-off / exit code に影響しない。
* **`--no-write` / `--no-report` の契約（issue #10）**: `--no-write` は gen を
  `--check` で実行して生成 Lean モデルを書き換えないが、`report.json` /
  `report.md` は従来どおり書く（ヘルプにも明記）。完全に書かない場合は
  `--no-write --no-report`、JSON だけが欲しい場合は `--json --no-report`。
  `--no-report` は `build_report()` で report を組み立てて stdout に出し、
  `write_report()` を呼ばない。対象は生成モデルと 2 つの report ファイルで、
  `xcheck` の診断 VCD は対象外。exit code は report ファイルの有無に依存せず、
  sign-off 条件（`exit == 0 && summary.TIMEOUT == 0 && summary.UNKNOWN == 0`）
  も不変（ファイルの代わりに JSON の `summary` を読む）。
* **CI Exit Code**: `0` = 全ステップ PASS / SKIP かつ TIMEOUT / UNKNOWN = 0、
  `1` = 1 件以上 FAIL / ERROR、`2` = 設定・引数エラー、
  `3` = FAIL / ERROR はないが 1 件以上 TIMEOUT / UNKNOWN（未判定）。
  `3` は PASS ではなく、**sign-off は拒否**（再実行または性能改善後に再判定）。
* **sign-off 条件**: `exit == 0 && summary.TIMEOUT == 0 && summary.UNKNOWN == 0`。
  exit と summary の両方を見る（defense-in-depth）。`report.json` の
  `schema_version` は 2（status の意味拡張）。
* **`check --skip-crosscheck`（issue #9）**: crosscheck step と audit 内の
  crosscheck の両方を一切実行しない完全スキップ。両方の `detail` に
  `status=SKIP / skipped=true / ran=false / pass=null / excluded_from_pass=true`
  を記録し、audit message にも `crosscheck=SKIP` を付ける（サイレント PASS を避ける）。
  audit は他の検査を実行し、FAIL / TIMEOUT / UNKNOWN は隠蔽しない。crosscheck を
  PASS 条件から外すため、通常の sign-off 条件は成立するが**crosscheck を含まない
  スコープ付き** sign-off となる。crosscheck 必須なら step の `detail.ran == true`
  を別途確認する。単体 `rtllink audit` にこのフラグはなく、従来どおり実行する。
* **エラー規約（issue #8）**: 入力変換層（`config.py` / `ir.py` / `emit_lean.py`）で
  `ConfigError` / `Refusal` / JSON デコード・シェイプエラー / 読めない入力ファイルを
  設定エラー（exit 2）に正規化し、CLI 境界（`main()` / `_timed()`）で
  `error: <1 行>` に統一する。出力 I/O・実行時エラーは exit 1。
  生 traceback は出さず、`RTLLINK_DEBUG=1` のときだけ正規行の後ろに付ける。
  単体コマンドと `check` の ERROR step は同一文字列を共有し、`report.json` の
  step に `error_kind`（`config` / `runtime`）を追加する（既存キーは不変）。
  config エラー step がある `check` は exit 2 で sign-off 不可。
* **`--lean-timeout <秒>`**: `audit` / `check` に追加。優先順位は
  `--lean-timeout` > 環境変数 `RTLLINK_LEAN_TIMEOUT` > `[audit] lean_timeout_s` >
  既定値 300。範囲は 1〜3600 秒で、外れると exit 2。`report.json` の
  `detail.timeout_s` / `detail.timeout_source` に必ず記録する。
* **`--audit-jobs <数>`（issue #4 PR2）**: `audit` / `check` に追加。process
  backend が `lake env` を 1 回解決した後に起動する `lean` worker 数。優先順位は
  `--audit-jobs` > 環境変数 `RTLLINK_AUDIT_JOBS` > `[audit] jobs` >
  既定値 `min(対象ファイル数, CPU 数, 8)`。範囲は 1〜32 で、非整数・範囲外は
  ConfigError（exit 2）。UNKNOWN / killed には流さない。`timeout_source` と同じ
  語彙で process backend の `detail.audit_jobs` / `detail.audit_jobs_source`
  （`cli` / `env` / `design.toml` / `default`）に記録し、lean-meta には足さない。
  `[audit] jobs` は known key なので #11 の未知キー警告は出ない。`--json` は
  stdout 1 オブジェクト、警告は stderr ではなく `warnings` 配列という既存の
  チャネル契約は不変（#10 / #11）。監査は相変わらずファイルを書かない。
* **全 example A/B（issue #4 残作業、opt-in）**: `RTLLINK_AUDIT_AB=1 python3 -m
  unittest tests.test_audit_ab -v` が 5 example（`prim_fifo_sync` /
  `prim_arbiter_ppc` / `prim_fifo_async` / `skid_buffer_x` /
  `prim_arbiter_wide`）で process ⇔ lean-meta を実走比較する。比較キーは
  `pass` / `status` / `vacuity_ok` / `mutants_killed` / `mutants_evaluated` /
  `mutants_unknown` に加え、各 mutant の status/killed/exit_code と CLI exit
  code。性能キー（backend, wall_s, `audit_jobs` など）は差を許容し、壁時計と
  ともに issue #4 コメントに記録する。既定は skip、
  `RTLLINK_AUDIT_AB_EXAMPLES` で対象を絞れる。設計詳細は issue #4 のみに置き、
  設計書は repo に commit しない。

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

issue #187 で TCB の記述と checker 実体の記録を additive に強化した
（既存の TCB 項目・frozen digest・gate 判定は不変）。

- `cli/rtllink/signoff.py` の `TCB_SPEC_REGISTRY` が全 TCB ID（既存 4 件 +
  証跡系 6 件）の version / guarantees / non_guarantees / assumptions /
  `spec_sha256` の正本を持ち、manifest は参照 ID の spec を digest-bound な
  `body.tcb_spec` に射影する。`verify-signoff` は registry を再計算して
  改ざん・未知 ID・欠落を検出し、pre-#187 manifest は後方互換で検証する。
- `body.tools.lean` は additive に resolved binary path、`binary_sha256`、
  `kernel_variant`（標準 Lean 実行を `"lean-standard"`、取得不能は
  `"unknown"`）、replay 情報を記録する。stage 2 は環境依存項目を再計算せず、
  digest で改ざんを検出する範囲と記録値の範囲を分ける。
- `scripts/kernel_replay.py` が standalone proof を Lean で実行して
  `rtllink.kernel-replay` transcript を生成し、CI の `lean-proof` job が実
  proof を replay して `kernel-replay-transcripts` artifact に残す。
- trust の層は分離する: `KERNEL_TYPECHECKED` は pinned toolchain の Lean
  checker が受理した記録、`#print axioms` は依存 axiom の whitelist 照合の
  記録であり論理体系の一貫性証明ではない。論理体系の consistency/soundness は
  仮定で rtllink は証明せず、外部検証済みカーネル（Rocq4All 等）は未統合・
  TCB 縮小を主張しない。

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

issue #71 で FAIL 時のデバッグ体験を補強した。共有の VCD writer (`xcheck.py`)
が標準 VCD (`$timescale` / `$var` / `$dumpvars` / `$comment`) を決定的に書き、
xcheck の FAIL・crosscheck の不一致（Lean probe 対 Python 評価器のベクタ差）
・`sat_model` / `model` として渡された bv_decide SAT モデル反例を同じ
`counterexample.vcd` に落とす。Yosys JSON の cell `src` 属性は `file:line` に
正規化して failure 文字列（stderr / report）と VCD コメントに載せ、
`emit_generic` の Refusal にも付く。report の `counterexample.path/sha256` は
signoff の `body.counterexample_vcd` に additive に束ね、`verify-signoff` が
再ハッシュする（VCD は #47 の生成物のまま source input には入れない）。
`--json` 単一 JSON と exit 0/1/2/3 は不変。VCD の identifier は base-92 の
dual 符号（先頭 92 個は従来の 1 文字、以降は複数文字）なので 64-bit probe の
130 信号でも重複しない。複数 step が FAIL すると同じ `counterexample.vcd` は
後続の step で上書きされ、report ルートの record も最後のものを指す
（step detail には各 step の SHA が残る）。canonical src 行は human / `--json`
の両方で stderr に出し、`--json` の stdout は 1 JSON のまま。issue #99 は
この受け口に Lean 自身の bv_decide 反例 diagnostics を接続した（§21）。

## 21. issue #99: bv_decide 反例 diagnostics → VCD

**方式選定。** 生成 Lean に `#eval` witness 探索や補助関数を足す案は、生成
バイト（と frozen SHA pin）を変え、定理ごとの列挙が必要で、新たな TCB を
作るため採らなかった。Lean 4.36 の `bv_decide` は SAT 反例を見つけると
`Lean.Meta.Tactic.BVDecide.Main.bvDecide` から
`Counterexample.explainCounterExampleQuality` の整形エラーを投げ、stderr に

```
file.lean:L:C: error: The prover found a counterexample, consider the following assignment:
x = 15#4
b = false
```

を出す（実機 probe で確認）。つまり代入は既に構造化テキストとして存在し、
trace オプションも証明書改変も要らない。**diagnostics パースを選定**した。

`cli/rtllink/bv_decide_cex.py` の `parse_assignments()` が marker 後の
`name = value` 行だけを取り、`N` / `N#W` / `0xH#W` / Bool を幅付き bit list
にする（bit list にすることで既存 `xcheck.model_signals()` が `$var wire W`
の幅を保持する）。`attach()` は FAIL のときだけ #71 の `record_vcd()` を呼び、
`kind = "bv_decide-counterexample"` で `counterexample.vcd` を書く。`src`
は `xcheck.cell_sources()` → `src_location()` で `file:line` に正規化し、
VCD `$comment` と failure の `[src: ...]` に載せる。report の 5 フィールド
投影・signoff の `body.counterexample_vcd`・`verify-signoff` の再ハッシュは
#71 のまま（additive）。

接続点は 3 つ: `generic_xcheck` が failing probe の diagnostics を保持し
`crosscheck._attach_counterexample()` が SAT モデルとして解釈する経路、
`audit` が vacuity 証明 FAIL の diagnostics から反例を束ねる経路、
`spec --sva --verify` が生成 `Spec.lean` を typecheck して FAIL 時に VCD を
出す経路。dead mutant の FAIL は成功なので反例を出さない。

**安全な fallback。** bv_decide 由来と分かる FAIL で代入が読めない場合
（unsupported BitVec fragment、出力欠落・不正）は `UNKNOWN` + root cause
（`bv_decide_counterexample_unavailable`）とし、VCD を書かない。PASS /
UNKNOWN / TIMEOUT も同様に非生成。`lake` 起動不能 / heartbeat / signal death
は既存の #91 / #93 の語彙を保ち、FAIL と混同しない。exit 0/1/2/3 と `--json`
単一オブジェクトは不変。frozen hash が指す Lean / RTL / JSON 入力は変更
しないため再 pin は不要。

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

### 10.1 issue #2 / PR3 前半: helper 定理と Mask link

`PrimArbiterPpcN8Helpers.lean` に `n8_arb_req_mask_top` / `n8_arb_req_idx_lock` を追加し、4 つの `HELPER_LEMMAS` pin すべてに実体を与えた。両補題は 8-bit `arb_req` 語 1 語だけを `decide +revert`（256 点）で量子化する。`cone_eq` を置き換えたのは **Mask link のみ**である。Backpressure link は依然 `cone_eq`（131072 点）のままで、issue #2 の設計コメントが PR3 の本質的目的とした Backpressure 置換は**未達**である。Helpers には `n8_arb_req_idx_lock_full`（と補助の `n8_arb_req_and_self_ne_zero` / `n8_arb_req_lock_bridge` / `idxOfW'` / `winner8`）を用意したが、link 側への配線は次 PR（PR3 後半）の必須項目として残す。なお `n8_arb_req_lock_bridge` は 2^16 点の決定であり、「8 bit・256 点」の主張はこの補助補題には当てはまらない。

`stage_cases=256` は helper 語だけの空間で、`link_atoms`（mask/req/ready）は link 側が負う（PR #30 review の注意どおり）。axiom / `native_decide` / `bv_decide` の追加はない。

### 10.2 issue #2 / PR3 後半: Backpressure link の helper 配線

`PrimArbiterPpcN8BackpressureLink.lean` も `cone_eq` をやめ、`model_reduce` の後に生成 `index` を `n8_gen_index_eq_helper`（`simp` だけの定義的橋渡し、列挙なし）で helper の語レベル decoder に書き換え、`n8_arb_req_idx_lock_full mask req hM hreq` を適用する。4 つの N8 link から `cone_eq`（131072 点 / OOM）は消えた。ここでの点数は **helper 本体 2^8 = 256（`BitVec 8` 1 語）/ bridge `n8_arb_req_lock_bridge` 2^16（`m`, `r` 2 語）/ 置換前の link 2^17（mask × req × ready）** の 3 層であり、`stage_cases=256` は helper 語だけを数える。`link_atoms`（mask/req/ready）は従来どおり link 側が負う。Gnt / IdxGnt / Mask / emitter / crosscheck / example は無変更。

### 10.3 issue #2 最終: 制御/データ分離（Python 側の明示分類）

`emit_lean.py` の `PORT_CLASSES` が port ごとの class を明示する
（`req_i` / `sel_i` / `rst_ni` / `ready_i` 等 = control、`data_i` / `data_o` =
data、reg Q (`mask`) と helper (`arb_req`) も control）。未知 port は Refusal。
`bit_ast(..., role="control")` は data port を source で拒否し、
`control_ast()` は memo をまたいだ漏れも `split_atoms()` の事後検査で止める。
`cones.py` は additive に `control_atoms` / `data_atoms` を返し、6 つの
control-only コーンに data atom が混ざったら ValueError（テストでも固定）。
N4/EDP1 の `data_o` だけが data atom を持ち、select の control atom は消さない。
生成 Lean・checks・既存 JSON キーは不変で、Lean の `alpha` 2 層化 /
payload 補題は [設計コメント](https://github.com/kyama17/rtllink/issues/2#issuecomment-7489178500)
のとおり後続 PR（生成モデルは今回触らない）。

## 11. issue #3 / PR2: wide crosscheck の bit-slicing

`cli/rtllink/bitslice.py` は「パターン = 任意精度 int の 1 bit」を `CHUNK=4096`
でまとめ、and/or/xor/not/mux/reduce_or/logic_* と語内シフトをスライスで評価する
（add/sub/mul/eq/shift は scalar fallback）。`crosscheck.py` の wide evaluator だけが
これを使い、各チャンクの期待値/実測値スライスが完全に一致した場合に限り
`checks += len(chunk)` を一括で加算する。少しでも不一致なら元の per-pattern ループへ
戻すため、checks=62,744・failure ラベル・sabotage 検出は不変である。
emitter / Lean / 他の evaluator / JSON キャッシュ / ProcessPool は今回の範囲外。

### 11.1 issue #2 §4 / issue #3 残作業: crosscheck のハイブリッド探索

`crosscheck.py` の `vector_selection()` が product ループの共通入口で、
`space = Π len(dim)` と `exhaustive_limit` を比較する。`None` または
`space <= limit` なら `itertools.product` をそのまま返し、**メタを返さない**
ため既存 5 example の checks 数（3,884 / 38,270 / 598 / 7,344 / 62,744）と
failure ラベル、report キーは一切変わらない。閾値超過時だけ次を選ぶ。

* **境界値**: **int 次元のみ**に `0 / 1 / all-ones / MSB-only / LSB-only` と
  「1 次元だけ境界、他は 0 または all-ones」の skew 組合せを足す（bool と、
  fifo の `(w, r)` のような opaque タプル次元は两端だけ）。加えて frozen
  killing witness（wide の `req=1` / 上位ビット / `req=0b11` / 非 top-closed
  `mask=1,3`、fifo の `w=r+3` / under_rst / wrap / full pop、arbiter の
  `req=0b1000 / 0b0011 / 0b1111`）を必ず含める。witness の data `0x3C` /
  `0xAA` は宣言 `payloads` 外、`(0,3)` は invariant 外の `pairs` 外であり、
  **宣言ドメイン外の追加カバレッジ**として選ばれる（`selected` が `space` を
  超えることがある）。
* **ランダム**: `vectors`（既定 2000）**回**の抽選を自前の 32-bit LCG
  `x = (1103515245*x + 12345) & 0xffffffff` で行い、`seed`（既定 1）から
  決定的に選ぶ。`random.Random` の序列はバージョン依存なので使わない。
  `vectors` は抽選回数であってユニーク数ではない。重複と境界/witness 既出を
  除いた新規数を `random_selected`、実際に検査したユニーク総数を `selected`
  と呼び、`selected == boundary_count + random_selected` が成り立つ。
* **対象**: `prim_fifo_sync` の state×input×data、`prim_arbiter_ppc` の
  mask×req×ready、`prim_arbiter_wide` の mask×req×ready。BFS を持つ
  `prim_fifo_async` と 4 値ドメインの `xcheck` は product 次元を持たないので
  従来ループのまま。ProcessPool の worker には選択条件を JSON 文字列で渡し、
  `str` / `bool` 以外を pickle しない契約（issue #3 follow-up §2）を維持する。
* **レポート**: hybrid の結果にのみ `mode`, `space`, `exhaustive_limit`,
  `vectors`（抽選回数）, `selected`, `random_selected`, `seed`,
  `boundary_count`, `exhaustive=false` を記録する。`cli.py` の `bv_decide`
  注記に加え、crosscheck 自身が `notes` で「抽選回数≠ユニーク数」「境界
  パターンは int 次元のみ／witness は宣言ドメイン外」を説明する。
  `report.md` / README には「網羅性の根拠は Lean の `bv_decide`（SAT + LRAT、
  カーネル検査）証明であり、Python の crosscheck は選択ベクタに対する反例
  検出器にすぎない（`pass=true` は全空間の証明ではない）」と明記する。
  exhaustive のキー集合・sign-off 条件は不変。

## 12. issue #7: 未知ブロックの P0 修正（PR-A + PR-B、互換期間なし）

### 12.1 `design.name` はラベル、動作は明示キーで選ぶ

旧コードは `name` を辞書のキーにして emitter を選び、未知 name を
`PrimFifoD2Image` にフォールバックしていた。未知 name の design で `gen` を
実行すると**同梱モデルが上書きされる**という P0 を修正するため、name からの
推論・fallback・deprecation warn を 1 箇所も残さない。

`cli/rtllink/config.py` の `EMITTERS` が唯一のレジストリである。

| `design.emitter` | 実体 | 期待 `netlist.module` | 挙動 |
| --- | --- | --- | --- |
| `fifo_d2` | `emit_lean.emit` | `prim_fifo_sync` | 49-cell / 128 checks |
| `arbiter_ppc_n4` | `emit_lean.emit_arbiter` | `prim_arbiter_ppc` | N=4 / EDP=0 |
| `fifo_async_d4_w8` | `emit_lean.emit_async` | `prim_fifo_async` | 59-cell |
| `arbiter_wide` | `emit_lean.emit_ppc_wide(params=cfg.params)` | `prim_arbiter_ppc` | key は params/JSON から決定 |
| `skid_x` | `emit_lean.emit_skid` | `skid_buffer` | 書き込みなしの SKIP |
| `none` | なし | 任意（識別子バリデーションのみ） | 書き込みなしの SKIP |

* `emitter` 欠落・enum 外 → `ConfigError` (exit 2)。未知 name 単独では決めない。
* `netlist.module` 欠落・空・不正識別子 → exit 2。既知 emitter では期待 module
  との不一致も exit 2（例: `fifo_d2` + `my_block`）。`none` のときだけ任意。
* `report.json` の `design` は `cfg.name`（表示ラベル）、`module_dict()["name"]`
  は crosscheck target（`[crosscheck] target`、省略時 `design.name`）である。
  `module_dict()["module"]` が解析対象の `netlist.module`。

既存 5 例は同じ PR で移行した。`sha256` / `yosys` / `pipeline` / `params` /
`[lean] model` は不変で、追加したのは上記 3 キーと `examples/<name>/gen/`
への同梱モデルのバイトコピーだけ（skid は SKIP なのでコピーなし）。

### 12.2 出力先ガード（fail-closed）

`[gen] out` は必須の相対パス。`config.py` が `base = design.toml の親.resolve()` と
`out = (base / raw).resolve()` を計算し、次をすべて満たさないと exit 2:

1. `out.is_relative_to(base)`（`..` と symlink は `resolve()` で潰す）
2. `base` も `out` も repo の `lean/` 配下でない
3. 絶対パスでない、`out != base`、`out.is_dir()` でない

`cmd_gen` と `cmd_check._gen` は書き込み／`--check` の直前で
`assert_gen_out_safe(cfg)` を再適用する（defense-in-depth）。`--check` でも
違反時は 1 byte も書かず exit 2。`emit_lean.Refusal`（画像 pin 不一致）は
`gen` で `ConfigError` に正規化して exit 2 にする（`check` の step 内は
従来どおり ERROR=1）。同梱モデルを意図的に再生成する保守作業は
`python3 -m rtllink.emit_lean --module ... --out lean/RTLLink/Spec/Gen/...`
を使う。`rtllink gen` に escape hatch は存在しない。

### 12.3 unpinned sentinel と #6（init / synth）への契約

`netlist.sha256` は 64-hex または `"unpinned"`、`yosys` / `pipeline` も
`"unpinned"` を正当な値として許可する。`load_config` は sha256 が unpinned の
とき画像の存在チェックをスキップする。

* `rtllink doctor` は unpinned を通し、「run `rtllink synth`」を note に出す。
* `inventory` / `gen` / `crosscheck`（および `check`）は unpinned を exit 2 で拒否。
* `init` は空文字 (`""`) を書かず、次の必須キーを生成する:
  `design.emitter = "none"`、`netlist.module = normalize(top)`、
  `[gen] out = "gen/<Module>.lean"`、`[lean] model = "gen/<Module>.lean"`。
  **同梱モデルへのパスを絶対に書かない**。`design.name` は識別子として使わず、
  `target.name.replace('-', '_')` は Spec namespace 専用に限定する。
  `rtl/<top>.sv` / `data/` / `contract.json` / `audit/` を作るが `gen/` の
  ファイルは作らない。最後のメッセージは
  `next: rtllink synth design.toml, then rtllink check --no-write design.toml`。
* `rtllink synth <design.toml>` は画像を `netlist.image`（§12.2 と同じ project
  ガード）へ書き、`sha256`（64-hex）/ `yosys` / `pipeline` / `module`（JSON から
  検出した top）を design.toml に反映する。`design.name` / `emitter` /
  `[gen] out` / `[lean] model` は書き換えない。

### 12.4 未知ブロックの inventory / crosscheck

`ir.inventory(json_path, module=..., emitter=..., sha256=...)` は
`cfg.netlist.module` を明示値として受け取る。`emitter = "none"` のときは
**generic inventory** を返す: 指定 JSON の SHA-256 を `netlist.sha256` と照合し、
cell census / レジスタ（`$adff` / `$dff` の Q と netname）/ クロックドメイン /
undriven を列挙するだけで、P1–P9 の既知 law は適用しない
（`generic = true`, `laws_applied = []`, `checked_assignments = 0`）。
`unsupported` は「評価 rule が無い cell 型」を正直に報告する。
既知 emitter と未知 module の組み合わせは config validation で exit 2 であり、
サイレントに既知画像として解析しない。

`crosscheck.run()` は `[crosscheck] target`（省略時 `design.name`）で dispatch し、
`target = "none"` のときは SKIP、未知 target は FAIL（サイレント PASS はしない）。
`arbiter_wide` は `module = "prim_arbiter_ppc"` を共有するため、`emitter` を
追加引数として受け取り wide 画像を正しく選択する。

## 13. issue #6: `init` が読める design.toml を出し、`synth` でピン留めする

§12.3 の契約を往復で完結させる。`examples/` と `lean/RTLLink/**` は変更しない。

### 13.1 `init` のテンプレートと生成範囲

`init -d my-block` は `<top> = my_block`、`<Module> = MyBlock` を派生し、次を書く。

* `design.name` はディレクトリ名そのまま（表示ラベル、ハイフン可）。
* `design.emitter = "none"`、`design.top` / `netlist.module` = 正規化 top。
  `design.top` / `module` は明示 `--top` が無ければディレクトリ名から自動正規化、
  明示 `--top` は既に識別子であることを要求し、不正なら exit 2（黙って書き換えない）。
* `netlist.sha256` / `yosys` / `pipeline` = `"unpinned"`（空文字は絶対に書かない）。
* `[gen] out` と `[lean] model` の両方 = `"gen/<Module>.lean"`（同梱 tree へのパスを
  継承させない）。`[crosscheck] target = "none"`、`[audit] enabled = false`。
* `frontend = "yosys"`、clock/reset は `clk_i` / `rst_ni`。
* `[audit] max_mutants = 64` / `vacuity_traces = 3` を書くが、削除済みの
  `emit_templates` は書かない（issue #11）。audit はファイルを書かない。

`_sv_identifier()` は `[^A-Za-z0-9_]` → `_`、連続 `_` の畳み込み、先頭数字への
`_` 付加を行う。結果に英数字が無い（`!!!` など）／空なら `ConfigError`。
Spec namespace はディレクトリ名の正規化値 + `.Spec`（`design.name` は参照しない）。
`<Module>` は top を `_` で分割し各要素の先頭を大文字化する。

生成物: `design.toml` / `Spec.lean`（`--force` のときだけ再生成）、
`rtl/<top>.sv`（`read_verilog -sv` が通る `always_ff` スタブ）、`data/`（空）、
`contract.json`（`lint_contract()` の必須キーを満たす TODO。禁止語なし、30 文字以上）、
`audit/` と `audit/mutants/`。`gen/` にはファイルを書かない。
RTL / data / contract / audit の既存ファイルは `--force` でも保持し
`kept existing <path>` を表示する。生成先が repo の `lean/` 配下なら
1 byte も書かず exit 2（生成した config が §12.2 のガードで即座に読めなくなるため）。

### 13.2 `rtllink synth <design.toml> [--json]`

処理順（途中失敗で片方だけ pin が進まない fail-closed 設計）:

1. `_load()`（unpinned 可、再 synth も可）。`config.py` の
   `_resolve_gen_out()` を `_project_path()` に一般化し、`[gen] out` と
   `[netlist] image` の両方に適用する（絶対パス禁止、`resolve()` 後
   `is_relative_to(example_dir)`、repo `lean/` 配下禁止、ディレクトリでないこと）。
   `cmd_synth` の直前でも `assert_image_out_safe(cfg)` を再適用する。
2. `yosys.synthesize(cfg, tmp, pipeline_path=cfg.netlist_image_raw)`。
   Yosys の `write_json` 先は `data/` 内の一時ファイルで、
   記録する pipeline 文字列だけを最終の相対パスに差し替える（API に
   `pipeline_path` kwarg を追加、既存呼び出しはデフォルトで互換）。
3. 一時 JSON の `modules` から module を決定する。`netlist.module` が存在すれば
   維持、無くて 1 つならその名前、複数なら曖昧なので exit 2。
   既知 emitter と両立しない runtime 結果は exit 1 で synth を失敗させ、
   既知 emitter の design を書き換えない。
4. `sha256 = hashlib.sha256(tmp.read_bytes()).hexdigest()`。
   `yosys_version` は `yosys --version` の 1 行目（空ならエラー）、
   `pipeline` / `yosys` は空文字と改行を拒否する。
5. 一時画像を `os.replace()` で配置し、`design_toml.patch_values()` で
   `[netlist]` の `module` / `sha256` / `yosys` / `pipeline` **4 行だけ**を更新。
   `tomllib` で事前検証し、各キーが対象テーブルに 1 回だけ存在することを確認、
   インデント・行末コメント・他行はバイト不変。書き戻しも同ディレクトリの
   一時ファイル → `flush()` + `os.fsync()` → `os.replace()`（symlink 拒否、
   失敗時は `finally` で一時ファイル削除）。画像が先に配置されるため、
   2 番目の replace が失敗した瞬間は sha 不一致となり consumer は PASS しない。
6. human 出力は
   `synth: wrote data/<top>.json (module=..., sha256=..., yosys=...)` /
   `pinned design.toml: netlist.module/sha256/yosys/pipeline  (other keys unchanged)` /
   `next: rtllink inventory design.toml, then rtllink check --no-write design.toml`。
   `--json` なら `{"image", "module", "sha256", "yosys", "pipeline"}`。

Yosys 未検出は exit 1: `stderr` に `error: synth: yosys is not installed; ...` と
install ヒントを出し、design.toml も画像も書き換えない（`synthesize()` が
`write_json` 前に `shutil.which` をチェックする）。`ConfigError`（パスガード違反・
TOML 不正・module 曖昧）は exit 2。`main()` の ConfigError → 2 契約は不変。

### 13.3 推奨フローと非干渉

`init → doctor → synth → inventory → gen(SKIP) → crosscheck(SKIP) → audit(SKIP)
→ check --no-write` の順で、最後は **1 PASS + 4 SKIP**、exit 0、
`TIMEOUT=0 UNKNOWN=0`。既存 5 example は `4 PASS + 1 SKIP` のまま変わらない。
`synth` 前に 3〜7 を走らせると `require_pinned()` で exit 2 になる（意図した順序強制）。
後から既知 emitter に変更する場合は `[crosscheck] target` / `[audit] enabled` も
実値に替え、vacuity / mutant を揃えてから `check` を再実行する。

`tests/test_init_synth.py` は Yosys を in-process で mock し、4 キー以外の
golden diff、SHA と画像の一致、未検出・パスガード・atomicity・既知 emitter
不一致・bundled/example 非改変を検証する。Lean に依存する example の
`check --no-write` は環境で実行できる場合のみ確認する。

## 14. epic #14 / PR-S1: sign-off manifest と gate

`report.json`（schema_version 2）は不変のまま、独立 `signoff.json`
（schema_version 1）を追加する。manifest は `design.toml` / `contract.json` /
ピン済み画像 / `report.json` の**射影**であり、新しい真実源を作らない。
`body` を `canonical()`（sort_keys / 区切り固定 / ensure_ascii=False）で
ハッシュして `digest` とし、`generated_at` と再計算可能な `assessment` は
除外する。各 step の `detail_hash` は決定論的フィールドのホワイトリスト
だけを対象にする。

`rtllink signoff <design.toml> [--gate] [--from -] [--json]` が生成、
`rtllink verify-signoff <signoff.json>` が Lean なしで再検証する。gate policy
`signoff-v1` は `inventory/gen/crosscheck/audit` の `PASS && ran`、
未判定ゼロ、定理・vacuity・mutant・許容 axiom・非主張・pin 整合を要求し、
全 SKIP は拒否、TIMEOUT/UNKNOWN は exit 3、stale report / unpinned /
manifest 不正は exit 2。チェックリストと例ごとの必須定理は
[`docs/SIGNOFF.md`](SIGNOFF.md) を参照。`check` / `report.py` / contract /
Lean / emitter / example は変更しない。S2 では CI の 2 段ゲート
（`signoff --gate` → artifact → `verify-signoff`）と stdin 由来
`report_ref`（`source` / `inline` を記録し verify が実ファイルなしで照合）
を追加する。`inline` は `timestamp` / `elapsed_s` / step `message` を除いた
`canonical_report()` 射影で、digest の再現性を保つ。ゲート対象は証拠が揃った
`prim_fifo_sync` のみ。第 2 画像差分、SVA（S3/S4）、構成スイープ（S5）は
同じスキーマに追記する後続 PR の対象。

S3 では `rtllink.equivalence`（独立 Python 評価器）を opt-in の
`rtllink equivalence <design.toml> [--against PATH] [--json]` として追加する。
比較するのは全 output port ビットと storage の D（次状態）だけの**観測境界**で、
Yosys / patch / shim / emitter の正しさは主張しない。同じ RTL・同じ params の
第 2 画像は repo に無く、既存の 2 画像は別 params なので自動比較しない。
`--against` を渡さなければ SKIP、未対応 cell / 不正な interface は fail closed。
`signoff --equivalence` は additive な証拠として `body.equivalence` に載せる
だけで、digest 計算と gate policy は不変。SVA は v1 非対象（assertion は
netlist に残らず contract が out of scope）で、外部ログ/coverage 証拠と
証明済みプロパティ coverage で代替する。残作業は Lean の `alpha` 2 層化と
payload 補題（#2）、第 2 画像からの Lean 等価証明、SVA 部分集合変換。
詳細は [`docs/SIGNOFF.md`](SIGNOFF.md)。

issue #51（#48 addendum）では `tools.lean.toolchain` / `tools.mathlib.revision`
/ `tools.rtllink.version`（pyproject / lakefile / `__init__.py` の 3 宣言照合）
を `tools.pins_sha256` で束ね、生成時の不一致は config error、verify 時の
drift は exit 2 とする。#47 の `pins.inputs` / `source_dirty` 契約は不変。

issue #53（Phase A）では `signoff --triage FILE.json` が X/CDC 反例のレビュー
証跡を `body.triage` に additive に載せる。反例 id は witness の canonical
SHA-256、waiver は netlist / cone（netlist + #47 の全ローカル入力 + 反例 id）の
SHA-256 で束ね、未レビュー／ハッシュ不一致は UNRESOLVED（exit 3）、
`real-defect` は FAIL。`digest` / `assessment` 再計算と #47 / #51 の契約は不変。

issue #57（Phase B）は `design.toml` の `[matrix].configs`（id + params 上書き、
任意の netlist pin / report / triage）を `load_matrix()` で検証し、各構成に
`dataclasses.replace()` した cfg で `check` → `build_manifest()` を実行する。
`signoff-matrix <design.toml> --out-dir <dir>` が `<id>/report.json` /
`<id>/signoff.json` / `matrix.json` を書き、`verify-matrix` が各 manifest を
構成 cfg 付き `verify()` で再検証する。個別 manifest の body / digest /
`signoff-v1` assessment / exit 語彙は不変で、#47 / #51 / #53 の束込みも維持。
集約 `matrix-v1` は 1 構成でも FAIL / UNRESOLVED なら行列 FAIL（exit 1）、
config 不正は exit 2、全 PASS のみ exit 0 とする。

issue #59（Phase B）は SVA を Lean 化せず、外部ツールの結果 JSON とログ /
coverage DB を `body.coverage.sva.evidence` に SHA-256 束込みする。
`signoff --sva-evidence` が結果 status / `generated_at` / tool とファイル hash
を記録し、`contract.signoff.sva_evidence_required` が true のときだけ
欠落・hash 不一致・FAIL を gate に反映する（UNKNOWN は UNRESOLVED）。
`signoff --sva-waiver` は reviewer / reason / 代替手順 / netlist hash を必須
とする機械可読な non-goal 宣言で、`OUT_OF_SCOPE` だけのサイレント PASS を
許さない。`verify-signoff` はファイルを読み直して再ハッシュ・再射影する。
SVA→Lean 直接変換は #58（Phase C）で実装した（下記）。形式と gate 表は
[`docs/SIGNOFF.md`](SIGNOFF.md)。

issue #58（Phase C）は単一クロック / 2 値の SVA 部分集合
（`!p || q`、`p |-> q`、固定 `##1`）を直接 Lean 化する。`signoff.emit_sva_lean()`
が **emitter と同じ `emit_lean.PORT_ATOMS` 信号マップ**で RTL ポートを Lean atom に
対応させ、フレーム列上の `sva_not_or` 命題と antecedent-reach witness 付き
定理を生成する。同梱の `lean/RTLLink/Spec/SvaLeanFixture.lean` は fixture で、
実 RTL assertion / 複数クロック / X / `$past` 等は非_target。`signoff
--sva-lean` は証跡 JSON（定理名、Lean sha、部分集合フラグ、信号マップ、
witness bytes の sha）を `body.evidence.sva_lean` に束ね、`TCB-SVA-LEAN` を
追加する。required 宣言下では witness 欠落 / `reached:false` が UNRESOLVED、
証跡・証明・witness 改変が FAIL で、#59 の外部証拠と独立に併用できる。
`verify-signoff` は Lean を実行せず bytes / 定理宣言 / emitter 由来の
信号マップを再射影する（後方互換の declaration-only 投影）。lowering を
`emit_lean.py` に追加すると contract の `frozen_hashes` が失効するため、
実装は `signoff.py` に置き、emitter の表のみを import する。

issue #62（Phase C）は `GenA.step ~ GenB.step` の Lean 定理を hash 束込みの
必須証拠へ昇格する。`signoff --lean-equiv` は定理名、Lean path/sha、2 画像の
sha256、変換器 TCB を `body.evidence.lean_equivalence` と `body.tcb` に記録し、
`contract.signoff.lean_equivalence_required` が true のときだけ欠落 /
sha 不一致 / 定理不在を FAIL / UNRESOLVED にする。`verify-signoff` は Lean を
実行せずファイル bytes と定理宣言を再計算する。repo に同構成の第 2 画像が
無いため同梱定理は fixture（同一 JSON の再 emission）であり、実第 2 画像の
等価性は未達・今後の再 pin が必要である。

## 15. issue #2 残作業: スケールベンチ（opt-in、sign-off 外）

`scripts/bench_scale.py` は **stdlib だけ**の決定的合成ベンチ生成器。Yosys /
Lean / emitter / `rtllink check` を一切呼ばず、N ∈ {8, 16, 32, 64, 128}
（DW=8、`sel` 幅 = log2 N）の prefix-OR ツリー（`or` セル）＋制御 mux ツリー
＋ペイロード mux ツリー（`mux` セル）風の JSON 画像を生成する。

```
python3 scripts/bench_scale.py --n 8                  # 1 点の SHA と集計
python3 scripts/bench_scale.py --all                  # 5 点すべて
python3 scripts/bench_scale.py --all --out DIR        # n<N>.json を書き出し
python3 scripts/bench_scale.py --all --json           # 機械可読 JSON
python3 scripts/bench_scale.py --all --measure        # 実测（opt-in）
python3 scripts/bench_scale.py --all --measure --out docs/benchmark_scale.md
```

集計は `cells`（80 / 184 / 408 / 888 / 1912）、`cones`（観測ビット単位の
cone of influence: 17 / 25 / 41 / 73 / 137）、`checks`（各コーンの入力 atom 数
`w` に対する全列挙比較回数 `2^w` の合計、**予測値であって実測ではない**）、
`vector_space`、`cell_census` とコーンごとの atom 内訳。正規化 JSON
（`sort_keys` / 区切り固定 / `ensure_ascii`）の SHA-256 と集計値は
`tests/test_bench_scale.py` で pin する。`prefix_o` / `mux_o` は制御 atom だけ、
`data_o` だけがデータ atom を持ち、制御/データ分離の設計対象をそのまま
ベンチ構造にも反映している。

**運用は完全に opt-in**。`check` / `inventory` / `gen` / `audit` から呼ばず、
`examples/` と `design.toml` は変更しない（新 emitter dispatch も増やさない）。
別 CI job でタイムアウト付きの参考測定として走らせ、結果は
`docs/benchmark_scale.md` などの**ゲート外の記録**に留める。**sign-off ゲート
には入れない**: `exit == 0 && TIMEOUT == 0 && UNKNOWN == 0` は不変で、
ベンチ結果は既存 example の checks / SHA / pass 条件に影響しない。
ベースラインが固まってからゲート化を別途検討する。

`--measure` は明示指定時だけ、生成した N=8..128 の画像を stdlib の Python
評価器（`$or` / `$mux`、memo 化）で実際に走らせ、閉形式の gold と比較する。
ベクタは 4 つの境界値 + pin 済み 32-bit LCG、`--vectors`（既定 32）で本数を
指定する。wall time は `time.perf_counter`、peak RSS は
`resource.getrusage(RUSAGE_SELF).ru_maxrss`（Linux KiB、プロセス高水準値）から
取得し、`checks`（予測値）とは別に `measured_checks` / `mismatches` を記録する。
`--out FILE.md` で `docs/benchmark_scale.md` に markdown を書き出す
（`--out DIR` は従来どおり N.json）。 timings / RSS はホスト依存なので pin
しない。**sign-off ゲートには入れず**、`exit == 0 && TIMEOUT == 0 &&
UNKNOWN == 0` と既存 example の checks / SHA は不変。

**モジュール境界/COI 分割による Assume-Guarantee の検討（issue #156 Task 5 前半）**
は [`docs/plans/issue-156-assume-guarantee.md`](plans/issue-156-assume-guarantee.md)
に記録した。Yosys の hierarchy 保持/selected/blackbox/submod/expose 実測、
COI 分割が等価性を保つ条件と落とし穴、Lean 側 `step_refines` / `init_refines` /
`compose` の証明構造案、未実測点と非主張を含む。standalone の構造解析 PoC は
`scripts/issue156_ag_poc.py` で、default の `check` / `gen` / `signoff`・v0.5.8・
frozen digest・既存ゲートは変更しない（AG 証明・階層 emitter は未実装）。

**JSON ↔ Lean 1-step 検証 / emitter 意味論補題の検討（issue #156 Task 2 中長期）**
は [`docs/plans/issue-156-json-lean-validation.md`](plans/issue-156-json-lean-validation.md)
に記録した。Yosys `write_smt2` と z3 の実測、案 A（JSON→SMT2 と emitted
Lean 1-step の突き合わせ）と案 B（`cell_semantics` の Lean 移植・保存補題）の
比較、段階ロードマップ、未実測・非主張を含む。standalone / opt-in の PoC は
`scripts/issue156_json_lean_poc.py` で、issue101_counter の限定 1-step 検証を
実走したが、default の `check` / `gen` / `signoff`・v0.5.8・frozen digest・
既存ゲート・卒業済み主張は変更しない（一般検証機能・Lean 証明への統合は
未実装、TCB は縮小しない）。

**1-step / サイズ・回数帰納の再利用テンプレート（issue #165 項目 2）** は
`lean/RTLLink/Spec/InductionTemplate.lean` と
`lean/RTLLink/Spec/InductionApplications.lean` に additive に追加した
（`RTLLink.lean` から import、`lean-proof` CI で bare `lean` 型チェックと
`#print axioms` whitelist 検査）。`Transition` / `System` / `Refinement`
で 1-step の init/step/out 義務を分離し、`invariant_induction` /
`invariant_induction_list` / `Refinement.run` / `Refinement.runList` /
`Refinement.eval_eq` で任意長ストリームと有限入力列へ帰納する。サイズ・回数
依存の部分は `Count`（`iterateBoundedInc_eq_min`、`countStep_le`、
`wrapNext_eq_mod`、`iterateWrap_eq_mod`）に分離し、`k ≤ cap` / `0 < N` /
`p < N` の明示仮定を置く。適用例は既存 `issue101_counter` の
`init`/`step`/`out` 等式から `counter_refinement` を構成して
`counter_run_refinement` / `counter_finite_trace_refinement` /
`counter_eval_eq` を再導出する（既存証明・evidence・contract は不変）。
これは template と一般化のための補助定理であり、既存 `Depth=2 / Width=8`
証明の自動パラメータ化や他パラメータ・X/Z・timing・SVA の証明ではない。
RTL/JSON/emitter/Yosys/slang/Lean kernel は trusted base のまま。

## 16. issue #63（Phase C）: bv_decide 証明戦略の gate 化

§15 のベンチ自体はゲート外のまま、その空間を証明で畳み込む戦略を追加する。

- `cones.bv_decide_plan(cones, copies=N)` が pure に証明計画を作る。
  `Cone.control_atoms` / `data_atoms` で control/data を分離し、各 cone の atom を
  `copies` グループへ分割して、各 `(cone, role, copy)` を 1 本の固定幅定理に
  対応させる。元の `2 ** atom_width` 全列挙の代わりに、小さくなった各義務を
  `bv_decide`（SAT + LRAT、kernel-checked）で閉じる。emitter / crosscheck /
  audit 本体とベンチ生成器は変更しない。
- `signoff --bv-decide-proof RESULT.json` は `rtllink.bv-decide-proof` 証跡を
  `body.evidence.bv_decide` に束ね、`TCB-BV-DECIDE` を追加する。束ねるのは
  定理名、Lean path/SHA、生成 axiom 名（例
  `<theorem>._native.bv_decide.ax_1_6` / `_native.bv_decide.ax_1_5`）とその
  `#print axioms` attestation、戦略フラグ、advisory ラベル。contract が
  `signoff.bv_decide_required` を宣言した時だけ gate 入力で、未宣言なら
  manifest の bytes は不変（#47 / #51 / #53 / #57 / #59 / #62 と同じ加法則）。
- `verify-signoff` は Lean を再実行せず、証跡 / Lean / attestation の bytes、
  定理宣言、contract 束、自己ハッシュを再射影する。axiom の実測は attestation
  依存で verify は再計測しない。
- **限界**: 同梱 fixture（`tests/fixtures/bvdecide/`）は N=4 / DW=2 の小規模
  デモで、N=128 / 1912 cells の実証明ではない。実ベンチは opt-in の参考記録。
  Python サンプリング crosscheck は「advisory / 補助証拠」に留め、網羅性の根拠は
  Lean 証明だけに置く。fixture は常に note として可視化し、実 large-scale
  証明や第 2 独立画像を主張しない。形式と gate 表は
  [`docs/SIGNOFF.md`](SIGNOFF.md)。

## 17. issue #73: 汎用エミッタ（`emitter = "generic"`）

同梱 5 例の閉形式 emitter（`emit_lean.py`）は**不変**のまま、自作 RTL を
`init → synth → gen → check` に流せる機械的エミッタを追加する。
`cli/rtllink/emit_generic.py` が Yosys JSON の標準セルを Lean 4 `BitVec` の
`step` / `out` / `init` へ落とす。`config.EMITTERS["generic"]` が唯一の選択肢で、
`design.name` は相変わらず表示ラベルだけである（`modules = ()` なので任意の
`netlist.module` を許す）。`init` テンプレートは従来どおり `emitter = "none"` を
書き、利用者が `generic` に書き換える（README に手順を記載）。

### 17.1 変換と出力

* net bit / word は issue #145 以降**純粋 BitVec AST** で表現する:
  `BitVec` リテラル、`++`、`BitVec.extractLsb'`、word 単位の `let`、
  bitwise/算術演算、`BitVec.ult`/`ule`/`slt`/`sle` と `==`/`!=` 比較、
  Bool 条件は `bif`。`BitVec.ofBoolListLE` と `.toInt` 比較は出力しない。
  レジスタ 1 組につき `GState` の `BitVec` フィールドを
  1 つ作り、`$adff` / `$sdff` のリセット値が `init`、D 入力とリセット／イネーブル
  判定が `step` になる。出力ポートは `out`、入力ポートは `Input` フィールド。
  clock は `step` が 1 edge を表すため `Input` には残すが参照しない。
* 対応セル: 状態 `$dff` / `$adff` / `$sdff` / `$dffe`（`+ $adffe` / `$sdffe`）、
  `$mux` / `$pmux`、基本論理 (`$and` / `$or` / `$xor` / `$not` / `$nand` /
  `$nor` / `$xnor` / reduction (`$reduce_and` / `$reduce_or` / `$reduce_bool` /
  `$reduce_xor` / `$reduce_xnor`) / `$logic_*`)、算術 (`$add` / `$sub` /
  `$mul` / `$neg`)、比較 (`$eq` / `$ne` / `$lt` / `$le` / `$gt` / `$ge` / `$ult` /
  `$ule` / `$ugt` / `$uge`)、シフト (`$shl` / `$shr` / `$sshl` / `$sshr` /
  `$shift` / `$shiftx`)。`$mux` は `S ? B : A`。`$pmux` は Yosys の actual
  port（`P` は存在しない）に従い、`A` = `WIDTH` bit の既定値、`B` = `S_WIDTH`
  個の `WIDTH` bit arm、`S` = one-hot select、`Y` = `WIDTH` bit 出力として
  arms を取り出す（`len(B) = len(S) * WIDTH`）。`A` を初期値に `S[i]` が立つ
  と `B[i*WIDTH +: WIDTH]` で上書きし、複数 select が立った場合は Yosys
  `simlib.v` と同じく後ろ（添字が大きい）の arm が優先する（#119）。
  #135 で `$bwmux` / `$bmux` / `$demux` / `$aldff` も追加した。`$bwmux` は
  `Y[i] = S[i] ? B[i] : A[i]` の 1-bit mux 列（ビットマスク選択）、`$bmux`
  は `Y = A[S*WIDTH +: WIDTH]` のバイナリ decode slice、`$demux` はその逆で
  `Y[S*WIDTH +: WIDTH] = A`、他スライスは 0（いずれも符号非依存）。
  `$aldff` は ALOAD が `ALOAD_POLARITY` なら `Q <= AD`、さもなくば clock edge
  で `Q <= D` とする非同期 load 付きレジスタで、既存 reset 表現に ad 条件を
  吸収した（init は 0、優先度は aload > reset > enable > D）。
  符号付き比較は `.toInt`、符号なしは `.toNat`、`$shift` と `$shiftx`
  の負の B（`B_SIGNED = 1`）は左シフト、範囲外は 2 値読みで 0 を返す。
  元の SRAM 等と同じく、入力 port 名のサニタイズ後に衝突する
  （例: `b-i` と `b_i`）場合は `Refusal` で、暗黙にフィールドを統合しない。
* 対応セルの幅制約（issue #114）: 次の acceptor は `GenericImage`（`gen`）と
  `ir.inventory`（generic census）が `emit_generic.cell_width_problem()` として
  共有する。gen が受理する画像は inventory も PASS し、gen が拒否する画像は
  `unsupported` / ERROR になる。配列幅は Yosys JSON の connection（宣言された
  `*_WIDTH` パラメータと一致）を見る。

  | セル | operand 幅 | lowering / 制約 |
  | --- | --- | --- |
  | `$logic_and` / `$logic_or` | **multi-bit OK**（`A=1, B=8, Y=1` など。各 operand は幅 1 以上） | Verilog の `&&` / `||` は truth value 演算なので、各 operand を reduce-or（`|operand`）で「non-zero か」の Bool に落としてから `&&` / `||` を適用。1-bit のときは従来と同じ式。`Y_WIDTH=1`。 |
  | `$logic_not` | multi-bit OK（幅 1 以上） | 既存どおり reduce-or の否定。 |
  | `$reduce_bool` / `$reduce_or` | `$reduce_or` と同じ（専用の幅制約なし） | `$reduce_bool` は Yosys の `Y = (A != 0) = |A`。真理値 reduce-or として lowering し、`A_SIGNED` は参照せず、`Y_WIDTH` は reduce_or と同じく `_ext` で揃える（#121）。独立 evaluator も `any(a)` で同じ真理値规则。 |
  | `$mux` | `S` は 1 bit | `S ? B : A`。 |
  | `$pmux` | `A` と `Y` は同幅（`WIDTH`）、`len(B) = len(S) * WIDTH` | `A` を初期値に `S[i]` が立つと `B[i*WIDTH +: WIDTH]` で上書き（後ろの arm が優先）。`P` は読まない。 |
  | `$bwmux` (#135) | `len(A) = len(B) = len(S) = len(Y)` | `S[i]` ごとに `B[i]` / `A[i]` を選ぶ 1-bit mux 列。 |
  | `$bmux` (#135) | `len(A) = len(Y) * 2**len(S)` | `S` を符号なし index として `A[index*WIDTH +: WIDTH]` を `_ite` で選択（`len(S)=0` は pass-through）。 |
  | `$demux` (#135) | `len(Y) = len(A) * 2**len(S)` | `Y[index*WIDTH +: WIDTH] = A`、他は 0。 |
  | `$aldff` (#135) | `len(AD) = len(D) = len(Q)`、`ALOAD` 1 bit | ALOAD 成立時に AD を Q へ非同期ロード（`ALOAD_POLARITY` で極性指定）。init は 0。 |
  | `$and` / `$or` / `$xor` / `$nand` / `$nor` / `$xnor` | `A` と `B` は同幅 | bit ごとの論理演算（符号拡張は `A_SIGNED` / `B_SIGNED`）。 |

  空の operand（幅 0）は truth value を reduce できないため Refusal。
* `$` で始まらない cell（SRAM 等のブラックボックス）は抽象ポート: 出力 net を
  `Input.abstract_*` として露出させ、関数を主張しない。ブラックボックスの
  `parameters` は Yosys 2 値リテラルとは限らない（例: `"0xDEADBEEF"`）ため
  `parse_bin` による検証をスキップし、文字列のまま許す。connection の x/z は
  従来どおり拒否する。ヘッダには module / cell / netname の `src` 属性を
  生成コメントとして残す。
* `check` は既存の `_emit_image` と同じく生成テキストの byte 一致だけを検証し、
  不一致・ファイル欠落は `Refusal`（exit 2）。

### 17.2 fail-closed の境界

未知セル、`x` / `z` 定数（connection と parameter の両方）、複数クロック
（異なる CLK net、または `[clock] ports` が 2 以上）、非 rising edge、
multi-driven / undriven net、組合せサイクル、幅不一致は全て `Refusal` で、
`gen` / `inventory` / `check` は exit 2（config error）。途中まで書かれた
Lean は残さない。`ir.inventory` は `emitter = "generic"` のとき
`GenericImage` を構築してから law-free census（`generic = true` /
`laws_applied = []`）を返す。cell 種別・x/z・幅制約の acceptor は
`emit_generic.cell_width_problem()` を共有し、census も `ACCEPTED_CELLS`（＋
宣言済み blackbox）だけを受理する。したがって gen が受理する画像は inventory も
PASS し、gen が拒否する画像は `unsupported > 0` または ERROR になる
（#114: 従来は census が画像内の全 cell を受理とみなしていた不整合を修正）。

### 17.3 独立 crosscheck

`crosscheck.run()` は `[crosscheck] target = "generic"`、または
`cfg["emitter"] == "generic"` のとき `generic_xcheck` に dispatch する。
この dispatch は `target = "none"` の SKIP より**前**に置く。`rtllink init` が
書く `target = "none"` が残っていても暗黙 SKIP で exit 0 にならず、生成 Lean
が無ければ FAIL する（明示的な `--skip-crosscheck` だけが SKIP）。
このモジュールは emitter の lowering コードを一切共有せず、JSON を別の
pure-Python 2 値評価器で回し、生成 Lean に付けた `probe` を `lake env lean`
の `#eval` で実行して、次状態語と全出力語をベクタ単位で突き合わせる。
`[crosscheck] vectors` はベクタ数として使うが、1..32 に制限する（copied-in の
2000 ベクタ設定で Lean が何時間も回らないようにするためで、実数は
`vectors` / `vectors_requested` / `vectors_capped` に記録する）。
`[crosscheck] seed`（既定 1）はこの probe ベクタ生成の自前 LCG のシードである。
したがって generic では `exhaustive_limit` 未設定でも `vectors` / `seed` は
実際に効く値であり、no-effect 警告は出さない（issue #83）。警告は hybrid を
使えない既存 target の non-default 値に限る。判定は `design.emitter` と
`crosscheck.target`（未指定なら `design.name`）のみで行う。`module_dict()` は
常に target / name を渡すため `design.top` は dispatch の fallback にならず、
`top = "generic"` だけでは警告は消えない。
不一致と通常の probe の `returncode > 0`（構文エラー／型エラー）は FAIL
（サイレント PASS しない）。ただし heartbeat 枯渇（issue #93）は
`maximum number of heartbeats` / `(deterministic) timeout at ...` を
stderr/stdout に出しつつ `returncode = 1` で終わるため、rc だけを見ると
偽の FAIL になる。このパターンを検出した場合は resource 枯渇として
`UNKNOWN`（exit 3、VCD なし）に分類し、通常の rc=1 は従来どおり FAIL にする。
シグナル死（例 `returncode = -9` / SIGKILL、OOM 推定）・timeout・`lake` 起動不能は
audit と同じ語彙の `UNKNOWN` / `TIMEOUT`（unresolved、`check` exit 3）で、
FAIL とは区別する（issue #91）。Unresolved には VCD 反例を出さない。
`#eval` はベクタ単位に分割して subprocess を実行する（issue #91）。巨大な
生成 term を 1 プロセスに閉じ込めるため逐次実行・`LAKE_JOBS=1` を維持し、
最初の unresolved で打ち切る。`[crosscheck] words_per_probe`（非負整数、既定 0）
は 1 probe あたりの出力語数で、0 ならベクタ単位（従来どおり）、1 なら
1 ベクタ × 全語数だけ subprocess を起こす。ベクタ数・checks・単一 JSON 契約は
変わらない。最初に失敗した probe の `probe_returncode` / `probe_signal` も
JSON に載せる。既存 6 target の dispatch と pin は不変。

### 17.4 fixture と限界

`tests/fixtures/generic/my_ctrl.json` は手書きの小さな 6-cell 画像
（`$xor` / `$add` / `$mux` / `$adff` / `$eq` / `$and`、`src` 付き）。Yosys は
`synth` を in-process mock して置換し、`gen --check` / Lean typecheck /
inventory / crosscheck / 拒否 / `--json` / 既存 5 例の回帰を
`tests/test_generic_emitter.py` が検証する。もう一つの
`tests/fixtures/generic/all_cells.json` は対応セル全 41 個を網羅する中間
fixture で、生成 Lean の typecheck と独立 crosscheck に使う（同梱 example の
6 番目ではなく、テスト専用画像）。`blackbox.json` は非 `$` の SRAM と
文字列 parameter を含む画像で、抽象入力として lowering されることを検証する。
共有 `.lake` を symlink し
`LAKE_JOBS=1` で typecheck する（無環境では skip）。

**限界**: 単一クロック・2 値・ブラックボックス抽象の第一段であり、
複数クロック、非同期 RAM の読み書き順序、X 伝播、階層、遅延、SVA / 証明は
対象外。`probe` は crosscheck 用の平坦化ヘルパで、署名や contract を置き換える
ものではない。audit の vacuity / mutant は従来どおり利用者が用意する必要が
あり、`generic` にしただけでは sign-off は完了しない（issue #72 の auto-mutants
で生成できるようになったが、証明対象は引き続き利用者の contract 次第）。

### 17.5 synth の don't-care 正規化（issue #115）

`rtllink synth` の Yosys pipeline は
`read_verilog → chparam → hierarchy → proc → opt_clean → flatten → write_json`
（slang は `read_slang` / `hierarchy -check`）で、既定では変更しない。
`[design] setundef = "zero"`、または `synth --setundef-zero` を付けると
`flatten` と `write_json` の間に `setundef -zero; opt_clean` が入る。
`yosys.yosys_script()` が実際に実行する文字列をそのまま作り、`cmd_synth` は
その文字列を `netlist.pipeline` に、生成画像の SHA-256 を `netlist.sha256` に
pin する。

* 部分的代入を含む RTL は `setundef = "zero"` で synth してから inventory /
  gen / check を回す。emitter の x/z fail-closed は維持するので、`x` の残った
  画像は拒否されたままで、正規化は合成側の入口で行う。
* 既定 `"none"` は無変更で、同梱 5 例の digest / gate は不変。CLI フラグは
  今回の実行だけに効き、`design.toml` は書き換えない。
* `[netlist] pipeline` の上書き実行は採用しない。pipeline は記録用のレシピで、
  CLI は自前スクリプトで atomic に画像を置き換える。任意の文字列を実行すると
  `write_json` の宛先がズレて画像・SHA pin・sign-off gate が壊れるため、
  README の手順とこの入口を使う。

**スケールの実測と改善（issue #91 / #95）**: 30 セル級の standard-cell netlist
（SERV ALU ラッパ W=16 / W=64）では、旧 emitter が bit 単位に展開した生成モデル
は約 52,838,081 bytes（≒50 MiB）になり、probe の `#eval` が 1 ベクタだけでも
max RSS ≒5.96 GiB・約 2 分で RC=137（SIGKILL / OOM kill）に達した（#91 の実測）。
さらに 16-bit `$add` 30 段 + `$dff` のチェーンでは **生成処理自身** が
Python EXIT=137 で KILL され、モデルが書き出せなかった（#95）。原因はセルごとの
Bool 式文字列が利用側で毎回インライン展開され、チェーンで指数的に増えること
だった（Python の `_cmemo` は文字列キャッシュにすぎない）。

issue #95 で、各セルの出力語を生成 Lean 内で
`let w_<cell> : BitVec W := <1 回だけの式>` として定義し、利用側は
`(w_<cell>)` の語そのもの / `BitVec.extractLsb'` で参照するように
変更した。bit 式の意味、cell lowering の判定、Refusal 契約、`step` / `out` /
`init` / `probe` の API と crosscheck 契約は不変で、生成テキストは
O(#cells × W²) に低下する。同じ 30 段 × 16-bit チェーンのモデルは
**5,083 bytes** で生成され（Python の peak RSS ≒19 MiB、0.2 秒）、
`gen --check` は 2 回目で byte 同一、Lean typecheck と generic crosscheck
（`vectors = 2`）も PASS する。`tests/test_issue95.py` が 1 MiB 上限と意味一致を
回帰する。**生成側の OOM は解消した**。

**残る resource 枯渇**: 生成モデルが小さくなった分、probe 側の分割・上限の話が
残る。`[crosscheck] words_per_probe`（1 probe あたりの出力語数、既定 0）は
`#eval` を 1 プロセスに閉じ込める粒度を調整する設定で、1 なら 1 ベクタ ×
全語数だけ subprocess を起こす。分割は 1 プロセスあたりの peak を下げるが、
単一 probe の term 自体を縮めるわけではない。SIGKILL / OOM 推定・timeout・
`lake` 起動不能は audit と同じ `UNKNOWN` / `TIMEOUT`（exit 3、VCD なし）で
FAIL とは区別し、エラーに return code / signal / 出力の先頭を残す。
実利用規模では `words_per_probe` と `[crosscheck] vectors`（1..8 程度）の
併用に加え、§16 の M3 戦略である word-level `BitVec` + `bv_decide` 経路への
移行を検討する（generic の生成モデル自身は `bv_decide` を使わない契約のまま）。

**heartbeat 枯渇（issue #93）**: 30 セル SERV ALU を `words_per_probe = 1`
で回すと、OOM は避けられるが `#eval` が Lean の heartbeat 上限（200000）に
達し、`(deterministic) timeout at 'whnf', maximum number of heartbeats (200000)
has been reached` を stderr に出して `returncode = 1` で終わる。これは証明の
偽ではなく resource 枯渇なので、出力パターンを見て `UNKNOWN` / exit 3 / VCD なし
に分類する（通常の rc=1 は FAIL のまま）。`[crosscheck] max_heartbeats`（正の
整数）を設定すると、一時 `Probe.lean` の import 直後（`import` より前の
`set_option` は Lean が拒否するため）に `set_option maxHeartbeats N` を書き、
この上限を引き上げられる。**未指定なら設定行を書かず、probe は従来と
バイト同一**（Lean の既定 200000 がそのまま適用される）。上限を上げても
term のサイズや peak RSS は変わらず、typecheck 時間が増えるだけなので、
スケール解消と誤解してはならない。この設定は generic crosscheck 専用で、
`module_dict()` では `crosscheck_max_heartbeats` として渡す。audit の
vacuity / mutant 用 manifest（`options.maxHeartbeats`）には渡さないため、
audit の heartbeat 枯渇時の `UNKNOWN` 判定は変わらない。恒久的な生成モデル
（`gen` の出力）や frozen hash で pin されたファイルは変更しない。

## 18. issue #72: SVA 起点の仕様入力とミュータント自動生成

**SVA 入口** `rtllink spec --sva FILE [--out DIR | --config design.toml]
[--module NS] [--json]` は `.sv` / `.sva` の `assume` / `assert` / `cover`
property を読む。受け付けるのは #58 と同じ直接 SVA 部分集合
（`p |-> q`, `p |-> ##1 q`, `!p || q`）、issue #100 で追加した
`p |=> q` / `$past(sig[,n])` / `$rose` / `$fell` / `$stable`、および
`cover property (sig)` の到達要求（後述）。信号は `SVA_LEAN_PORTS` に限定し、
`signoff.sva_signal_map` → `emit_lean.PORT_ATOMS` の既存マップを再利用する
（新しい信号命名は作らない）。`disable iff` / 可変遅延 / 複数クロック / X /
2 サイクルを超える `$past` は `ConfigError`（exit 2）。

**issue #100: 過去状態の補助レジスタ展開** `p |=> q` は `p |-> ##1 q` と同じ
次サイクル含意として `delay = 1` に正規化する。`$past(sig)` は
`$past(sig, 1)` の別名で、n は 1 または 2 のみ。各演算子は
`signoff._sva_property(raw, extended=True)` が antecedent / consequent の両方で
解析し、port 名と operand 記述を返す（#58 の fixture 既定モードは変更せず、
`$past` などを従来どおり拒否する）。emitter の `step` は 1 クロック = 1 フレーム
なので、生成 Spec.lean に `DelayFrame`（`q1 := tr (t - 1)`, `q2 := tr (t - 2)`）
を補助レジスタとして追加し、各 atom の過去値・エッジ値を Bool の補助 def
（`sva_past1_<atom>`, `sva_past2_<atom>`, `sva_rose_<atom>`, `sva_fell_<atom>`,
`sva_stable_<atom>`）に落とす。フィールドは PORT_ATOMS 由来で、別の信号マップは
作らない。t = 0 の履歴は Nat の saturating 減算で cycle 0 のフレームを繰り返し、
X は導入しない。含意本体は既存の `sva_not_or p q := p = false ∨ q = true` を
再利用し、各定理は到達 witness を引き数に `bv_decide` で証明する。
vacuity と `sva_*` ミュータントは同じ時間軸の具体的フレームを使い、後件反転
ミュータントは typecheck FAIL（kill）を確認する。`audit/sva.json` の
`properties[]` は operand 記述を追加するだけで、4 成果物のパス・canonical
digest・`--json` 単一 JSON・exit 0/1/2/3・digest/gate 契約は不変。
`subset` には `past_operator` / `past_max_cycles = 2` /
`consecutive_implication` / `edge_operators` を記録する。制限は 1〜2 サイクル、
単一クロック、2 値のままである。

**issue #156 Task 5: 有界遅延と SBY ハイブリッド方針** `spec --sva` の
extended subset は固定遅延 `##N` と有界区間 `##[m:n]`（`0 <= N,m,n <= 8`、
`|=>` は base 1 を加算）を受理し、固定は `sva_not_or`、区間は
`sva_not_or_range` / `sva_bounded_delay`（`∃ k ∈ [m,n]` の有限有界
disjunction）へ lower する。unbounded / 変数遅延（`##[1:$]`, `##[*]`,
`##[+]`）、逆転・上限超過区間、nested `##`、複数クロック、4 値、
`disable iff` は exit 2 で拒否する。`subset` には `bounded_delay` /
`bounded_delay_max = 8` / `bounded_delay_range` を additive に記録する。
複雑な SVA・複数クロック・4 値・大規模 BMC/PDR は直接 Lean 化せず、
SBY 等の外部ツール結果を `--sva-evidence` の hash-bound 外部証跡として
受け入れる（rtllink による直接証明ではない）。#58 の `--sva-lean` fixture
subset は変更しない。

生成物は `<dir>/Spec.lean`（`import Std.Tactic.BVDecide`、各定理に明示的な
antecedent 到達 witness を引き数として要求）、`<dir>/audit/vacuity.lean`
（cover 由来の witness、`decide` で typecheck OK）、
`<dir>/audit/mutants/sva_*.lean`（後件反転ミュータント、typecheck FAIL）、
`<dir>/audit/sva.json`（canonical SHA-256 で束ねた machine-readable 記録）。
Spec の定理は `bv_decide` で証明するが、これは部分集合の Bool 命题に対する
証明であり、実 RTL アサーションの証明ではない。`--json` は単一 JSON、
exit は 0/2（生成成功 / 入力・引数エラー）。

**backend の同期（issue #86）** `init` は `[lean] backend = "decide"` を書くため、
生成側 `bv_decide` と一致せず `audit.scan_axioms()` が `bv_decide_allowed: false`
で FAIL していた。`spec --sva --config design.toml` は生成成功後に
`design_toml.patch_values()` で `[lean] backend` を `bv_decide` に原子的更新する
（既に同値なら no-op、他キー・コメントは保持）。`--no-update-config` は明示的な
オプトアウトで、config を変更せず「audit には backend=bv_decide が必要」という
警告を stderr と `--json` の `warnings` に出す。`--config` が無い場合も同様に
警告する。更新前の TOML 検証は生成前に行い、生成が失敗した場合は config を
書き換えない。`audit` / `check` の exit 契約、`audit/sva.json` の canonical
digest、manifest digest は不変である。

**自動ミュータント** `rtllink audit --auto-mutants [config] [--json]` は
ピン留め済み Yosys JSON に 4 演算子を注入する: `mux_branch_invert`
（`$mux` の A/B 交換）、`compare_change`（`$eq` → `$ne`）、`mask_drop`
（`$and` の片側を all-ones にしてマスクを落とす）、`reset_drop`
（`$adff` → `$dff` で ARST を無効化）。kill 判定用の witness は
`generic_xcheck._Netlist`（emitter lowering とコード非共有の独立 Python
評価器）で原画像と変異画像を同じベクタ評価し、当該セル出力 / レジスタ次状態
の差を探す。差が見つかった変異だけを `auto_<op>_<cell>.lean` として書き、
LEAN ファイルは「演算子の意味 + 実画像から得た concrete な値」の等式を
`by decide` で主張するため、no-op 変異は kill されず監査が落ちる（正直な
判定）。全記録は `<dir>/audit/auto_mutants.json` に
（image SHA、generator self-SHA、各変異の operator / cell / before / after /
witness / file SHA、canonical digest）。

`auto_` プレフィックスは implementer 作成を表し、`indep_` を生成しないため
signoff の `required_independent_mutants`（#70）は不変。自動ミュータントは
既存の `audit.detail.mutants` に載り、`max_mutants` の author round-robin cap
もそのまま適用される。`--json` 単一 JSON と exit 0/1/2/3 は不変。

## 19. issue #75: 現場 RTL の取り込みやすさ

### 19.1 filelist の構造化取り込み

`cli/rtllink/filelist.py` がシミュレータ形式の filelist を読み、既存の 3 つの
`[design]` フィールドへ統合する。入口は 2 通りで、どちらも同じ結果になる。

* `design.filelist = "rtl/filelist.f"`（文字列または配列）
* `design.sources` に `-f rtl/filelist.f` をそのまま書く（`+incdir+...` /
  `+define+...` も同所で可）。これらは sources から除去される。

`-f` / `-F` は再帰展開するが、同一ファイルの再訪と深さ 16 超は `ConfigError`。
パスは**それを書いた filelist の親**を基準に解決し、design.toml 親相対の POSIX
表記へ正規化する（`../` は許容）。`+incdir+X+Y` / `-I` / `-y` は
`include_dirs`、`+define+NAME=VALUE` は `defines`（`NAME` だけなら `"1"`）、
`.v` / `.sv` / `.vh` / `.svh` / `-v <file>` は `sources` になる。未知の
simulator switch は捨てて `cfg.filelist_ignored` に記録し、`--json` の
`warnings` と human モードの stderr に 1 行で出す。filelist が参照する
ファイル／ディレクトリが無い場合は fail-closed（exit 2）で、古い list が
RTL を黙って落とさない。マージは「明示 TOML が優先・出現順を保持・重複除去」。

`yosys.synthesize()` はこの `defines` を `-D NAME=VALUE` として
`read_verilog` / `read_slang` の両方へ渡し、design ディレクトリを cwd に
して source / include の相対パスを正しく解決する（ファイルパイプライン文字列
の記録形式は従来どおり）。`signoff._input_paths()` が design 相対の
`cfg.sources` / `include_dirs` を pin する契約も変えない。

### 19.2 汎用エミッタの設定接続

`#73` が実装した `$sdff` / `$dffe`（+$adffe / $sdffe）と非 `$` cell の
抽象ポート化は、新設定から使えるようになった。

* `design.blackbox = ["sram_1rw"]`: 宣言した型だけを抽象入力として
  `Input.abstract_*` に露出する。空（既定）は従来どおり全ての非 `$` cell を
  抽象化する後方互換モード。宣言があるのに未宣言の非 `$` cell が残れば
  `Refusal`（exit 2）。値は識別子でなければ ConfigError。
* `blackbox` は `cli.py` の `gen` / `inventory` / `check` と `ir.inventory()`
  を通して `GenericImage` へ渡す。生成 Lean のヘッダに宣言型を載せるため、
  同じ画像でも blackbox 宣言が違えば生成バイトは変わる（`--check` が検出）。
* `design.memory_blackbox = ["mem"]`（#130）: Yosys の memory cell
  (`$memrd` / `$memrd_v2` / `$memwr` / `$memwr_v2` / `$mem` / `$meminit`) を
  `cell_semantics.MEMORY_CELLS` の宣言に従って抽象 port bundle として扱う。
  read-data は抽象 `Input` となり、**保持値の等価性は主張しない**
  （read-after-write / MEMID 共有 / 初期化値は non-goal）。未宣言なら
  fail-closed で拒否する。`blackbox` と同じ 3 経路で `GenericImage` /
  `generic_xcheck._Netlist` / `ir.inventory()` へ渡し、単一情報源を維持する。
* `$adffe` / `$sdffe` は「リセットがイネーブルより優先」という Yosys
  意味論に合わせた。`emit_generic._next_reg()` と独立評価器
  `generic_xcheck._Netlist.evaluate()` の**両方**を同じ順番に直したので
  crosscheck は従来どおり一致する。`$sdff` / `$dffe` 単体の意味論は不変。

### 19.3 fixture と限界

`tests/fixtures/issue75/` に filelist（本体 + nested + 2 include dir + 2 RTL
source）と `$sdff` / `$dffe` の小さな netlist、`sram_1rw` の blackbox
netlist を置く。`tests/test_issue75.py` が
`init → synth(mock) → gen → check --json`、Lean typecheck、独立 crosscheck、
blackbox の許可／拒否、`-D` と cwd の受け渡し、`--json` 単一オブジェクトと
exit 契約を検証する。既存 5 example と生成モデルは変更しない。

**非対象**: ファイルリスト内の `-P` / `-L` 等の simulator 固有オプションの
完全エミュレーション、`$value$plusargs` 由来の define、複数クロック、
非同期 RAM の read/write 順序、Docker イメージの CI ビルド（下記）。

### 19.4 Docker / devcontainer

ルートの `Dockerfile` と `.devcontainer/devcontainer.json` が 1 本の環境を
定義する。OS CAD Suite 2025-01-20（yosys + slang.so）、elan / Lean 4.36.0、
mathlib、editable な rtllink を含む。**本 PR の作業ディレクトリは Docker
デーモン側から見えず `docker build` が実行できなかったため、イメージのビルド
成功は未検証**である（Dockerfile と README の使い方のみを提供する）。
利用者はリポジトリを daemon から読める場所に置いてビルドすること。

## 20. issue #74: 既存 CI ダッシュボード接続（advisory JUnit / SARIF）

`cli/rtllink/ci_formats.py` が `report.json` / `signoff.json` を読み、
JUnit XML と SARIF 2.1.0 を生成する。`build_junit()` / `build_sarif()` は
純粋関数、`write_junit()` / `write_sarif()` は atomic write を行う。CLI の
`rtllink report` は入力パス解決と出力先既定値だけを担う（netlist / Lean は
読まないので、ピン留め前の sandbox でも動く）。

制御 FSM (`RTL0001`) / ハンドシェイク (`RTL0002`) / CDC 境界 (`RTL0003`) /
X-optimism (`RTL0004`) を固定ドメインとし、step 名と witness / notes の
トークンから機械的に写像する。SARIF の `ruleId` と JUnit の `classname` は
同じ id を共有する。status は `PASS`/`SKIP` → `note`、FAIL/ERROR → `error`、
TIMEOUT/UNKNOWN → `warning`（JUnit では unresolved も `<failure>` とし、
緑の PASS にしない）。signoff の triage / assessment / digest 整合性も
`RTL0000` の advisory finding として可視化する。signoff triage は当該 cid
だけを抑制し、部分的 triage / 古い entry / 未レビュー反例は warning として残す。

生成物は新しい真実源ではなく sign-off 入力でもない。`report.json` /
`signoff.json` の bytes、`signoff-v1` の digest、`pins.inputs`、gate 判定は
不変で、`.sarif` と `report.junit.xml` は生成物として #47 の入力除外リスト
に入れる。`--json` は 1 オブジェクト、exit code は入力 report の 0/1/2/3
（入力不正 2 / 出力 I/O 失敗 1）を維持する。完全なマッピング表とテスト
契約は [`SIGNOFF.md`](SIGNOFF.md) を参照。
