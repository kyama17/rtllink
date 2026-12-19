# sign-off（`signoff-v1` / epic #14 PR-S1 + S2/S3）

`report.json` は毎回書き換わる運用ログ（schema_version 2）で、`exit_code == 0`
だけでは sign-off にならない（全ステップ SKIP でも 0 が返る）。代わりに
**独立した `signoff.json`（schema_version 1）** を成果物とし、コミット済み
入力の決定論的射影とゲート判定を 1 枚でレビューする。`contract.json` /
`design.toml` / 画像 / `report.json` が唯一の真実源で、manifest は新しい
真実源を作らない。

## 先に読むこと（v0.3.0 の「5/5 green」の意味）

- **`skid_buffer_x` は triage 必須。** 実 run は conservative な Stateful X/CDC
  反例を 1 件記録する。レビュアーのレビュー証跡を `--triage` で付けない限り、
  gate は `triage_unreviewed:cx-48d1443d094c8bfa` で **UNRESOLVED（exit 3）**。
  これは正常な fail-closed 動作であり、回帰ではない。同梱の
  [`docs/evidence/triage/skid_buffer_x.json`](evidence/triage/skid_buffer_x.json)
  を付けた場合だけ PASS / verify PASS になる。fixture report には反例が出ない
  ため、fixture ベースのテストは triage なしでも PASS するが、実 run の
  代用にはならない。
- **証明系の証跡は optional / fixture / 部分集合だが、4 ブロックが実画像を
  卒業した。** Lean 等価性（#62 + issue #101 + issue #145 + #156 Task 4）は
  `examples/issue101_counter`（未改変 4-bit counter）で yosys 通常 frontend と
  yosys-slang の **2 つの独立画像**を pin し、`Gen_slang.step ~ Gen_yosys.step`
  （＋ init / out）を `decide` でカーネル証明して required gate を通した。
  `examples/prim_fifo_sync` も issue #145 で、未改変 `prim_fifo_sync` の 2 画像
  （Yosys 0.48 slang 53 cells / Yosys 0.71 slang + rename 47 cells）の emitted
  21-bit モデルに対する完全な `init`/`step`/`out` 等価性を `primfifo_step_eq`
  ほかでカーネル証明し、independent-image required gate を通した（#145 の 2
  画像間は flow-level 独立性で frontend 独立ではない）。さらに issue #156 Task 2
  で、sv2v+`read_verilog` 画像と slang 2 画像の emitted モデル間の全 21-bit
  状態・全入力 `step`/`out` 等価性を別モジュール
  `PrimFifoSyncFrontendEquiv.lean` でカーネル証明した（init は emitter の
  `$adff ARST_VALUE`/`$aldff` 取扱差により生の等式が成立せず、reset-state
  init 等式と差分証拠のみ。下記 Task 2 節参照）。さらに #156 Task 3 で、
  未改変 3 モデルの全入力（`clr_i` を含む）を量化する既存 step/out 等価性
  とは別に、`clr_i=1` の 1-step 次状態を明示的にカーネル証明した（下記
  Task 3 節参照。storage flush ではなく、Pass/Secure/NeverClears/X-Z 等の
  除外条件は残る）。`examples/prim_arbiter_ppc` も issue #156 Task 4 で、
  未改変 upstream (`N=4, EnDataPort=0, DW=32`) の 2 画像（Yosys 0.48 slang
  19 cells / Yosys 0.71 slang + rename 19 cells）の emitted モデルに対する
  全 4-bit mask 状態・全入力 `init`/`step`/`out` 等価性を
  `primarbiterppc_step_eq` ほかでカーネル証明し、independent-image required
  gate を通した（下記 Task 4 `prim_arbiter_ppc` 節参照。2 画像間は
  flow-level 独立性で frontend 独立ではない）。`examples/prim_arbiter_wide`
  も issue #156 Task 4 で、未改変 upstream (`N=4, EnDataPort=1, DW=8`) の
  2 画像（Yosys 0.48 slang 23 cells / Yosys 0.71 slang + rename 23 cells）の
  emitted モデルに対する全 4-bit mask 状態・全入力 (32-bit `data_i` を含む)
  `init`/`step`/`out` 等価性を `primarbiterwide_step_eq` ほかでカーネル証明し、
  independent-image required gate を通した（下記 Task 4 `prim_arbiter_wide`
  節参照。flow-level 独立性で frontend 独立ではない）。他の 2 bundled example
  (`prim_fifo_async`, `skid_buffer_x`) の等価性証跡は従来どおり fixture の
  ままである。大規模
  `bv_decide`（#63、#130 段階 5）は小規模 fixture に加えて **opt-in の実証跡
  スクリプト**（`scripts/bvdecide_large.py`）があり、CI は軽量 fixture のみ、
  実 large-scale は手動 opt-in で実行する（下記「opt-in の実証跡スクリプト」）。直接
  SVA→Lean（#58/#100/#156）は単一クロック・2 値の部分集合 fixture であり、
  `spec --sva` は固定長 `##N` と有界区間 `##[m:n]`（いずれも上限 8）までを
  有限の bounded 意味論で lower するが、**その直接 lowering 自体は実 RTL
  assertion の証明ではない**。複雑な SVA・複数クロック・4 値・大規模
  BMC/PDR は SBY 等の外部証明の結果を **hash-bound evidence として gate 入力に
  できる** #59 の経路へ委ねるハイブリッド方針とする（外部証跡は rtllink による
  直接証明ではなく、SBY 等の実行結果と bytes を束ねるだけ）。下記の known
  non-goals と同じ粒度で、ここにも先に記載する。
- **memory は抽象 port bundle としてのみ扱う（issue #130 段階 1）。** Yosys の
  `$memrd` / `$memwr` / `$mem` 系 cell は `design.memory_blackbox` で宣言した
  ときだけ受け付け、read-data を外部入力として露出する。**保持値の等価性は
  主張しない**: read-after-write、MEMID による共有、書き込みと読み出しの
  順序、初期化値や timing はすべて non-goal。`axi_fifo` の `check` PASS は
  周辺ロジックに対するものであり、FIFO memory の中身が正しいという証明ではない。
  境界と拒否理由は `docs/cell_coverage.md` に記載する。
- **X/Z・timing・SVA の担当境界は分離したまま維持する（#156 Task 3）。**
  X/Z（4 値 stateful X）は `xcheck`（`skid_buffer_x` 契約の 7,344 checks、
  conservative false positive、`--sabotage` による感度確認、`--triage` 連携）が
  担当し、通常の 2 値 Lean モデル / 等価性証明の対象外である。timing /
  synthesis は rtllink の Lean / `check` の対象外で、STA 等の外部ツールで
  別途実行する。`signoff` には **timing 用の証跡 kind / schema / CLI flag /
  contract gate はまだ無い**（`--sva-evidence` は `rtllink.sva-evidence` の
  SVA 専用で、timing/STA には流用できない）。外部 STA の結果とログを gate に
  載せる場合は `rtllink.sta-evidence` のような additive schema 追加が将来必要で
  あり、現状は外部成果物として別途 hash / レビューで管理する。
- **example ごとに証跡強度が異なる。** 独立作者 mutant の要求件数は
  `prim_fifo_sync` 2、`prim_arbiter_ppc` 2、`prim_fifo_async` 1、
  `skid_buffer_x` 3、**`prim_arbiter_wide` 2**（レビュアーが書いた
  `indep_*.lean` 2 件を追加し、0 件の scope reduction を解消）。各例の
  一覧は下記の gate 表を参照。

## コマンド

```bash
./rtllink check examples/prim_fifo_sync/design.toml
./rtllink signoff examples/prim_fifo_sync/design.toml \
  --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json --gate
./rtllink verify-signoff examples/prim_fifo_sync/signoff.json

# report.json を書かずに stdin から射影する
./rtllink check examples/prim_fifo_sync/design.toml --json --no-report \
  | ./rtllink signoff examples/prim_fifo_sync/design.toml --from - --gate \
      --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json

# 第 2 画像との観測境界差分（opt-in、S3。証明ではなく追加証拠）
./rtllink equivalence examples/prim_arbiter_wide/design.toml \
  --against /path/to/second_independently_built_image.json --json > eq.json
./rtllink signoff examples/prim_arbiter_wide/design.toml --equivalence eq.json

# Lean 等価性証明の証跡（issue #62 / #145 / #156 Task 4。prim_fifo_sync と prim_arbiter_ppc と prim_arbiter_wide は independent-image）
./rtllink signoff examples/prim_fifo_sync/design.toml \
  --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json --gate
./rtllink verify-signoff examples/prim_fifo_sync/signoff.json
./rtllink signoff examples/prim_arbiter_ppc/design.toml \
  --lean-equiv examples/prim_arbiter_ppc/evidence/lean/independent.json --gate
./rtllink verify-signoff examples/prim_arbiter_ppc/signoff.json
./rtllink signoff examples/prim_arbiter_wide/design.toml \
  --lean-equiv examples/prim_arbiter_wide/evidence/lean/independent.json --gate
./rtllink verify-signoff examples/prim_arbiter_wide/signoff.json

# sv2v vs slang モデル等価の additive 証跡（issue #156 Task 2）
./rtllink signoff examples/prim_fifo_sync/design.toml \
  --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json \
  --frontend-equiv examples/prim_fifo_sync/evidence/lean/frontend_equivalence.json --gate

# clr_i=1 明示定理の additive 証跡（issue #156 Task 3）
./rtllink signoff examples/prim_fifo_sync/design.toml \
  --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json \
  --clr-condition examples/prim_fifo_sync/evidence/lean/clr_condition.json --gate

# 実第 2 画像（issue #101）。2 sha + Lean ファイル + 定理宣言を再計算して verify
./rtllink signoff examples/issue101_counter/design.toml \
  --lean-equiv examples/issue101_counter/evidence/lean/independent.json --gate
./rtllink verify-signoff examples/issue101_counter/signoff.json

# 大規模ブロック向け bv_decide 証明戦略（issue #63 / #130 段階 5。CI は軽量 fixture のみ、実規模は手動 opt-in）
./rtllink signoff examples/prim_fifo_sync/design.toml \
  --bv-decide-proof evidence/bvdecide/fixture.json \
  --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json --gate

# X/CDC 反例のレビュー証跡を添付（古い waiver は自動失効する）
# 同梱レビュー証跡を付けない skid_buffer_x は UNRESOLVED（exit 3）が正常
./rtllink check examples/skid_buffer_x/design.toml --json --no-report \
  | ./rtllink signoff examples/skid_buffer_x/design.toml \
      --from - --triage docs/evidence/triage/skid_buffer_x.json --gate
./rtllink verify-signoff examples/skid_buffer_x/signoff.json

# SVA 外部証拠（issue #59）。required 宣言下では欠落/不一致/FAIL が gate を落とす
./rtllink signoff examples/prim_fifo_sync/design.toml \
  --sva-evidence evidence/sva/sby_d2_w8/sva.json \
  --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json --gate

# SVA を non-goal とする場合: 理由と代替手順を機械可読に宣言する
./rtllink signoff examples/prim_fifo_sync/design.toml \
  --sva-waiver evidence/sva/non-goal.json \
  --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json --gate

# SVA→Lean 直接証明（issue #58。単一クロック/2 値の小さな部分集合のみ）
./rtllink signoff examples/prim_fifo_sync/design.toml \
  --sva-lean evidence/sva_lean/fixture.json \
  --lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json --gate

# パラメータ行列: 各構成の check → signoff.json と集約 gate（issue #57）
./rtllink signoff-matrix examples/prim_fifo_sync/design.toml --out-dir /tmp/matrix-out
./rtllink verify-matrix examples/prim_fifo_sync/design.toml --out-dir /tmp/matrix-out

# 独立プロジェクトで再 synth / re-pin した後の明示的な再署名（issue #89）
./rtllink signoff /path/to/project/design.toml --from - --allow-input-change --gate

# 既存 CI ダッシュボード向けの advisory 出力（issue #74）
./rtllink report examples/prim_fifo_sync/design.toml \
  --junit out.junit.xml --sarif out.sarif
```

- `signoff` の既定入力は `<design dir>/report.json`。`--from PATH` / `--from -`
  で差し替えられる。`--gate` を付けない場合、生成自体の成功で exit 0（判定
  FAIL も生成は成功）。`--json` は stdout に manifest 1 オブジェクト。
- `--lean-equiv PATH` は下記の Lean 等価性証跡を `body.evidence.lean_equivalence`
  と `body.tcb` に **additive** に束ねる。contract が required を宣言した時だけ
  gate 入力になる。fixture は note として残り、実画像の等価性は主張しない。
  `proof_kind = "independent-image"` の証跡は異なる 2 画像 sha を要求され、
  `lean_equivalence_independent_image_required` を宣言した contract では
  fixture が拒否される（issue #101 の `issue101_counter` が実例）。
- `--sva-lean PATH` は下記の SVA→Lean 部分集合の証跡を
  `body.evidence.sva_lean` と `body.tcb` に **additive** に束ねる。contract が
  `sva_lean_required` を宣言した時だけ gate 入力になり、witness 欠落 /
  vacuity は UNRESOLVED（exit 3）。#59 の外部証拠と併用できる。
- `--triage PATH` は下記の X/CDC 反例トリアージ証跡を `body.triage` に
  **additive** に添付する。証跡ファイルの不正は config error（exit 2）。
- `verify-signoff` は Lean を実行しない。digest 再計算、`report_ref` の照合、
  sibling `design.toml` / `contract.json` からの射影再計算、`assessment` の
  再計算のみ行う。
- `--from PATH` で作った manifest の verify には `report_ref.path` のファイル
  が必要（example dir 内のパスは manifest 所在 dir からの相対パスに正規化
  される）。`--from -`（stdin）で作った manifest は report の**時刻非依存の
  射影**（`canonical_report()`: schema / design / top / exit_code / summary /
  各 step の `detail_hash`）を `report_ref.inline` に保持するので
  **verify に `report.json` は不要**。生の stdout bytes（`timestamp` /
  `elapsed_s` / `message` を含む）は入れないため、同じ検査結果なら実行時刻が
  違っても digest は変わらない。assessment には note
  `report_source:stdin` が入り（判定は変えない）、verify は inline の再計算と
  hash 照合、および `report_ref` / `decisions` との整合を検査する。
  `report_ref.source` の無い PR-S1 形式は `file` として扱い、従来どおり
  sibling の `report.json` を照合する（後方互換）。
- `report.json` の additive `diagnostics`（issue #165 項目 4）は失敗・
  error・未解決 step がある時だけ出る表示専用の構造化診断で、成功レポートには
  キー自体が無い。各要素は `schema_version=1` / `kind`（`crosscheck_fail`,
  `bv_decide_fail`, `vacuity_fail`, `mutant_survived`, `mutant_unknown`,
  `xcheck_fail`, `contract_error`, `axiom_error`, `config_error`,
  `runtime_error`, `unresolved`, `step_fail`）/ `severity` / `status` / `step`
  / `message` と、取得可能な範囲の `sources`（RTL `file:line`）・`signals`・
  `counterexample`（VCD path/kind/sha256）・`mutant`（file/status）・
  `vacuity`（status/reason）・決定論的 `hints` を持つ。空文字の optional
  field は省略される。`canonical_report()` と `signoff-v1` ゲート入力には
  **入らない**ため、診断の有無でゲート判定・canonical projection は変わらない。
  一方 file source の `report_ref.sha256` は既存どおり `report.json` 実バイトを
  束縛し `verify()` もその実バイトを照合するので、診断が付いた失敗 report では
  ファイル SHA と manifest digest は変わり得る（PASS report は byte 同一なので
  既存 frozen digest と既存検証結果は不変）。`hints` は一般的な確認手がかりで
  あり、RTL / `Spec.lean` の修正成功や正しさを保証しない。
- `report.md` の additive `Assurance summary`（issue #165 項目 5）は `check`
  の既存 step 結果を人間向けに射影した**表示専用**の節で、netlist pin / model
  generation・独立 Python crosscheck・Lean/model audit（vacuity / mutants /
  axiom policy）・X / 4-valued behavior を、実 step の `PASS`/`FAIL`/`SKIP`/
  `ERROR`/`TIMEOUT`/`UNKNOWN`（または不存在）のまま表示する。SKIP・不存在・
  未解決は「NOT verified / unresolved」と明記して PASS に昇格させず、SVA /
  Frame 条件 / Liveness / external evidence は `rtllink check` の対象外として
  `NOT CHECKED` と表示する（`spec --sva` / `--sva-evidence` や signoff の外部
  証跡を参照）。`contract.json` があれば `required_steps` / `skipped_steps` /
  `non_claims` を表示用に転記する。この節は新しい証明や安全性・X-free・
  liveness の主張を追加せず、`report.json` / `check --json` の JSON contract、
  `canonical_report()`、`signoff-v1` ゲート入力、manifest digest、frozen hash
  には一切影響しない（`report.md` 自体が gitignored な表示生成物）。正しさの
  主張は既存の contract / Lean 証跡 / signoff manifest のみを情報源とする。
- exit code は既存語彙: `0` PASS / `1` FAIL / `2` config・manifest 不正 /
  `3` UNRESOLVED（`3` は PASS にしない）。

### CI の 2 段ゲート（epic #14 S2）

1 段目（`m0`）は `lake build` の exit code を記録し（失敗時は job を失敗させ
る）、現時点では 4 つの independent-image example（`prim_fifo_sync` /
`issue101_counter` / `prim_arbiter_ppc` / `prim_arbiter_wide`）をそれぞれ
`check --json --no-report | signoff --from - --gate --lean-equiv <evidence>
--lake-build-exit …` でゲートし、4 つの `signoff.json` artifact を upload
する。`prim_fifo_sync` だけは `--lean-equiv` に加えて
`--frontend-equiv` / `--clr-condition` / `--spec-connection` の additive
証跡も常時添付して検証する。artifact 名はそれぞれ `signoff-artifacts` /
`signoff-artifacts-issue101` / `signoff-artifacts-prim-arbiter-ppc` /
`signoff-artifacts-prim-arbiter-wide`。残る 2 つの bundled example
（`prim_fifo_async` / `skid_buffer_x`）は fixture 証跡のままで、この 4
artifact の gate には含めない。

2 段目（`signoff-verify`）は checkout + setup-python のみ（Lean 不要）で 4
artifact をそれぞれの example dir に戻し、
`verify-signoff examples/prim_fifo_sync/signoff.json` /
`examples/issue101_counter/signoff.json` /
`examples/prim_arbiter_ppc/signoff.json` /
`examples/prim_arbiter_wide/signoff.json` の 4 本を実行する。inline 方式
なので stage 2 に `report.json` は不要で、artifact は各 example の
`signoff.json` 1 枚ずつ。sibling `design.toml` / `contract.json` と pin 済み
入力は両ジョブで同じ commit の checkout から取る。

1 段目の `check` は 5 例すべてを実行する（`issue101_counter` は
`--no-write` 付きの別 example として追加実行）。歴史的な経緯として、issue
#52 時点では `signoff --gate` の artifact は `prim_fifo_sync` 1 枚だけで
残り 4 例は fixture ベースの `tests/test_signoff.py` が検証していたが、
v0.5.9 現在は上記のとおり 4 independent-image example が stage 1/2 の gate
対象で、fixture 証跡のまま残るのは `prim_fifo_async` / `skid_buffer_x` の
2 例だけである。fixture が反例を出さないため triage 未添付でも PASS だが、
実 run の `skid_buffer_x` は証跡が必要。
Lean 未ビルドの環境では
`check` の `audit` が `vacuity=FAIL`（`unknown module prefix 'RTLLink'`）に
なるため、実 `check` の exit 0 は `lake build` 済み環境でのみ期待する。

## パラメータ行列の証跡とゲート（issue #57 / Phase B）

`params`（例 `Depth × Width`）ごとに手で `synth` → 再 pin しなくて済むように、
`design.toml` に `[matrix]` を宣言して各構成の `check` → `signoff.json` を
個別に出力し、集約 gate で全構成を検証する。

```toml
[matrix]
configs = [
  { id = "d2_w8", params = { Depth = 2, Width = 8 },
    image = "data/prim_fifo_d2_w8.json", sha256 = "7be1...",
    report = "reports/d2_w8.json", triage = "triage/d2_w8.json" },
  { id = "d4_w8", params = { Depth = 4, Width = 8 },
    image = "data/prim_fifo_d4_w8.json", sha256 = "1abc..." },
]
```

- `id`（必須、一意、`[A-Za-z0-9_-]+`）と `params`（必須、int の table）だけが
  必須。`id` は任意のラベル（`alpha` / `beta` など）で、成果物ディレクトリ名と
  集約文書の識別子に使う。manifest 側の
  `design.configurations[0].id` は params 由来（`d2_w8` など）の別値で、
  verify はその整合も params から再計算して照合する。
  `params` は `[design].params` を上書きし、**base の `design.toml` は
  書き換えない**。
- `image` / `sha256` / `module` は任意の netlist pin 上書き（省略時は base を
  継承）。`image` は design.toml 所在 dir 相対、`sha256` は 64 hex。
- `model` / `gen_out` は任意の生成 Lean モデル上書き（issue #156 Task 3、
  同 dir 相対・内包チェック）。`[lean].model` と `[gen].out` を構成ごとに
  切り替えるので、netlist の `module` ごとに別 namespace のモデルを生成・
  `gen --check`・generic crosscheck できる。未宣言の旧 `[matrix]` 宣言は
  projection / `Matrix.sha256` が従来と byte-identical（additive）。
- `report` は任意の `check --json` 出力（同 dir 相対）。省略時は
  `signoff-matrix` がその構成の cfg で `check` を実行する（`gen` は `--check`
  モード、report は example dir に書かない）。指定時はファイルをバイト単位で
  保持し、manifest の `report_ref.sha256` を verify で照合する。
- `triage` は任意の X/CDC 証跡（下記 #53 と同じ形式）。構成ごとに添付できる。

実 RTL の workflow 例は `tests/fixtures/prim_fifo_sync_matrix/`（bundled
example には追加しない）。未改変 OpenTitan RTL を Yosys 0.71+164 + slang.so
（oss-cad-suite 2026-12-01、binary/slang SHA-256 と RTL SHA-256 を
`scripts/build-images.sh` に pin）で `Depth=2/Pass=0`（47 cells）、
`Depth=4/Pass=0`（51 cells）、`Depth=2/Pass=1`（53 cells）の 3 画像にし、
各構成で `model` / `gen_out` を別ファイルに出力して
`signoff-matrix` → `verify-matrix` を通す。contract は
`required_steps = ["inventory", "gen", "crosscheck"]`、`audit` / `xcheck` を
理由付き `skipped_steps` として宣言し、**matrix gate は inventory / gen
byte-check / generic crosscheck のみを検証し、各構成の two-image Lean
等価性・抽象 FIFO 仕様・Lean audit・`Secure=1` / `NeverClears=1` /
`clr_i=1` / X/Z / timing を主張しない**（`non_claims` に明記）。既存
`examples/prim_fifo_sync` の #145 required gate・frozen hashes・evidence は
不変。

contract が `signoff.skipped_steps` に `audit` を明示し `required_steps`
から外している場合に限り、`signoff-v1` gate は audit 由来の
vacuity/mutants/axioms/lake_build 検査を適用せず、宣言済みの
`required_steps`（例: inventory/gen/crosscheck）を全 PASS/ran で要求する。
`audit` を宣言なく SKIP した report は従来どおり `undeclared_skip:audit`、
required と skip の衝突は `skip_declaration_mismatch:audit` で FAIL する。
audit を required とする既存 contract の判定・digest は変わらない。
- 未知キー・重複 id・空の `configs`・不正なパス/ハッシュは config error
  （exit 2）。`[matrix]` 宣言自体は `Matrix.sha256`（宣言の canonical hash）で
  集約文書に束ねられ、宣言を書き換えたら再実行が必要。declare はコミット済み
  であること（#47 の `source_dirty` が従来どおり効く）。

`signoff-matrix <design.toml> --out-dir <dir> [--json]` の成果物:

```
<dir>/
  matrix.json                 # 集約文書（kind: rtllink.signoff-matrix）
  <id>/report.json            # 各構成の check report（verify 用にコピー）
  <id>/signoff.json           # 各構成の signoff.json（kind: rtllink.signoff）
```

各 `signoff.json` は単一構成の `signoff` と **同じ** `build_manifest()` /
`evaluate_gate()` で作られ、body スキーマ・`digest = sha256(canonical(body))`・
`assessment`（`policy = signoff-v1`）・exit 語彙（0/1/2/3）は不変。
したがって各 manifest は #47 の `pins.inputs`、#51 の
`tools.pins_sha256`（lean-toolchain / mathlib rev / 3 宣言照合）、#53 の
`body.triage`（entries / counterexamples / evidence と自己ハッシュ）を従来どおり
束ねる。未レビュー反例はその構成だけ UNRESOLVED になり、行列を落とす。

`matrix.json` の形（manifest と同じく `generated_at` / `assessment` は digest 外）:

```jsonc
{
  "schema_version": 1,
  "kind": "rtllink.signoff-matrix",
  "digest": "sha256(canonical(body))",
  "generated_at": "...",
  "assessment": {"policy": "matrix-v1", "result": "PASS|FAIL", "reasons": [...]},
  "body": {
    "design": {"name": "...", "top": "...", "design_toml": "...",
               "matrix_sha256": "sha256(canonical([matrix]))"},
    "configs": [
      {"id": "d2_w8", "params": {...}, "manifest": "d2_w8/signoff.json",
       "digest": "sha256(canonical(manifest.body))",
       "assessment": {"policy": "signoff-v1", "result": "PASS", "reasons": []}}
    ],
    "sha256": "sha256(canonical(body without sha256))"
  }
}
```

集約ゲート契約（`matrix-v1`）:

| 条件 | 結果 / exit |
|---|---|
| 全構成が `signoff-v1` PASS（`configs` 非空、宣言 id と manifest の集合が一致） | PASS / `0` |
| 1 構成でも manifest が FAIL **または UNRESOLVED** | 行列全体を **FAIL** / `1`。理由 `config_failed:<id>` / `config_unresolved:<id>` |
| 構成の manifest に `config:` 理由（digest / report_ref / #47 / #51 / #53 の不整合、宣言変更、欠落、不正パス） | FAIL / `2`。理由 `config:matrix_config_error:<id>` など |
| 集約文書の digest / `matrix_sha256` / assessment 再計算が不一致 | FAIL / `2` |

- 個別 UNRESOLVED（exit 3）は行列では FAIL（exit 1）に畳み込む。issue #57 の
  「1 構成でも FAIL / UNRESOLVED なら行列全体を FAIL」に従う。
  **個別 manifest の exit 3 と `signoff-v1` 判定は変わらない**。
- `signoff-matrix` は書き出した manifest をディスクから読み直し、各々
  `verify(cfg=構成cfg)` で #47 / #51 / #53 を再検証してから集約する。
- `verify-matrix <design.toml> --out-dir <dir>` は Lean / `check` を再実行せず、
  `matrix.json` の digest と全 manifest を同じ契約で再検証する（CI の 2 段目
  相当）。`--json` は stdout に verdict 1 オブジェクト、`signoff-matrix --json`
  は `matrix.json` そのもの 1 オブジェクトだけを出力する。

## manifest の形

```jsonc
{
  "schema_version": 1,
  "kind": "rtllink.signoff",
  "digest": "sha256(canonical(body))",
  "generated_at": "...",              // メタデータ。digest から除外
  "assessment": {"policy": "signoff-v1", "result": "PASS|FAIL|UNRESOLVED",
                 "reasons": [...]},   // 再計算可能。digest から除外
  "body": {
    "report_ref": {"source": "file|stdin", "path": "report.json|<stdin>",
                   "sha256": "sha256(inline)",         // file は bytes の hash
                   "inline": "...",                    // stdin のみ。時刻非依存の射影
                   "exit_code": 0, "summary": {...}},
    "design": ...,
    "tools": {"rtllink": {"version": "<3 declarations reconciled>", ...},
              "lean": {"toolchain": "<lean-toolchain>",
                       "version": "<lean --version>", "lake": "<lake --version>",
                       "binary_path": "<resolved lean path or null>",
                       "binary_sha256": "<64 hex or null>",
                       "kernel_variant": "lean-standard|unknown",
                       "identity_command": "lean --version",
                       "replay": {"tool": "scripts/kernel_replay.py", ...}},
              "mathlib": {"revision": "<mathlib rev>", ...},
              "pins_sha256": "sha256(canonical(lean+mathlib+rtllink.version))", ...},
    "pins": {..., "inputs": {"files": [{"path": "<repo-relative>", "sha256": "..."}],
                             "sha256": "sha256(canonical(files))"}},
    "proofs": ..., "decisions": ..., "audit": ..., "coverage": ...,
    "triage": {"entries": [...], "counterexamples": [...],
               "evidence": {...}, "sha256": "sha256(canonical(entries+counterexamples+evidence))"},
    "tcb": ..., "tcb_spec": {"schema_version": 1,
                             "registry_sha256": "<sha256(canonical(registry))>",
                             "entries": [/* referenced TCB specs, id sorted */]},
    "non_claims": ..., "gates": ..., "scope": ...
  }
}
```

`canonical(x) = json.dumps(x, sort_keys=True, separators=(",", ":"),
ensure_ascii=False)`。`generated_at` / `assessment` と、各ステップの
`message` / `reason` / `elapsed_s` / `timestamp` は digest と `detail_hash`
の両方から除外する。`detail_hash` は
`name, status, ran, skipped, pass, excluded_from_pass, sha256, cells, census,
checks, checks_run, mutants_killed/evaluated/total/unknown, vacuity_status/ok,
crosscheck.{pass,checks,ran}, axioms.{ok,custom_axioms,native_decide,bv_decide,
bv_decide_allowed}` のホワイトリストのみ。`pin_sha256` は
`{netlist, source, artifacts}` の canonical ハッシュ。`proofs` は設計文中の
`theorems` に相当するキー（PR-S1 では `proofs` 名を採用）。stdin の
`report_ref.inline` は `canonical_report()` の出力で、`timestamp` /
`elapsed_s` / step `message` を除外した `detail_hash` ベースの射影なので、
生の `check --json` stdout をそのまま入れた場合より digest が再現可能。

`body.design.claim_target` は常に `adapted-netlist`（patch + vbits shim を
通した改変済み netlist）。`pins.netlist.modified = true`、`tcb` は
Yosys JSON / patch+shim / emitter P1–P9 / Lean カーネルの 4 エントリ、
`non_claims` は `contract.json` の verbatim コピー（空は FAIL）。SVA は
v1 では証明対象外で、`coverage.sva.status = OUT_OF_SCOPE` と理由を記録する。

## TCB と入力同一性（issue #47 / #51）

**netlist pin だけではソース同一性を保証しない。** `pins.netlist.sha256` は
pin 済み JSON のバイトを束ねるだけであり、その JSON を生成したローカルの
RTL / shim / patch / ビルドスクリプトを変更しても pin は動かない。
「改変済み netlist に対する証明」が成り立っても、その netlist がどの入力から
来たかは pin だけでは主張できない。そこで `pins.inputs` が次を SHA-256 で
束ねる（repo root 相対パス、path 昇順の正規配列）:

- `design.sources` / `design.shims` の各ファイル、
- `design.include_dirs` 配下の全ファイル（再帰、重複は path で除去）、
- `source_pin.patch` / `shim` / `build` のうち実在するパス（散文は対象外）、
  および `frozen_hashes` の `external/opentitan/patches/`,
  `external/opentitan/shim/`, `scripts/build-*.sh`、
- `scripts/build-*.sh` の全ファイル。

生成時と `verify-signoff` 時に同じ集合を再計算し、`pins.inputs` との不一致
または `frozen_hashes` との不一致は `config:input_hash_mismatch`（exit 2、
result FAIL）。manifest が作られた後で RTL にコメントを足すだけでも verify は
FAIL し、古い pin / 古い証明は有効と表示されない。`pin_sha256` は従来どおり
`{netlist, source, artifacts}` のみ（旧 manifest の後方互換）。`pins.inputs`
が無い pre-#47 manifest は入力再計算をスキップする。

`tools.rtllink.dirty` は「source dirty」を記録する。走査対象は signoff 入力と
`design.toml` / `contract.json` だけに限定し、`gen/`・`signoff.json`・
`report.json/md`・`*.vcd`・`.lake`・`build/` のような生成物／gitignored な
ファイルは一切 dirty に数えない（生の `git status --porcelain` は使わない）。

issue #71 の反例 VCD も同じく生成物として `pins.inputs` / dirty 監視には入れず、
`body.counterexample_vcd`（`path` / `sha256` / `step` / `kind` / `sources`）だけが
digest に束ねられる。report に VCD が無い場合はこのフィールド自体が無く、
旧 manifest とバイト同一。`verify-signoff` はフィールドがあるときだけ実ファイルを
再ハッシュし、欠落・改変を `config:vcd_missing` / `config:vcd_sha256_mismatch`
（exit 2）で拒否する。digest アルゴリズム・gate policy・#47 / #51 / #53 の
射影は不変（additive）。

issue #99 の `bv_decide` 反例も同じ経路を通る。`crosscheck` / `audit` の FAIL
と `spec --sva --verify` は Lean 4.36 の diagnostics
（`The prover found a counterexample, consider the following assignment:` と
`name = value` 行）から代入を取り出し、`kind = "bv_decide-counterexample"` の
record を同じ 5 フィールド（`path` / `sha256` / `step` / `kind` / `sources`）で
束ねる。ベクタ不一致と異なり未判定は反例ではない: PASS / UNKNOWN /
TIMEOUT には VCD も `body.counterexample_vcd` も無い。bv_decide 由来の FAIL で
代入を抽出できない場合は `UNKNOWN` + root cause（exit 3、VCD なし）とし、
FAIL と混同しない。mutant の「殺された」FAIL は成功なので VCD を出さない。
`spec --verify` の `verification` / `counterexample` は manifest の additive
な出力で、既存の `audit/sva.json` digest と gate 判定は変わらない。
dirty なら生成時に config error (`source_dirty`, exit 2)、manifest の gate は
`config:source_dirty` で FAIL、verify も作業ツリーを再計算して拒否する。
`source_dirty` は `pins.inputs` を持つ manifest にだけ適用する。pre-#47 の
manifest が記録した `dirty=true` は生成物を数えた旧調査値なので、新コードの
gate では落とさず従来どおり verify できる（後方互換）。ただし旧 manifest は
ソース同一性を束ねていないため、継続してゲートに使うなら再生成して
`pins.inputs` を付けること。

### 独立プロジェクトの再署名ガード（issue #89）

**git 管理外の独立プロジェクトでは、再 synth / re-pin を伴わずに signoff を
再生成してはいけない。** `verify-signoff` が古い manifest を正しく拒否しても、
`signoff` で改ざん後の入力ハッシュを再署名すれば古い netlist pin のまま新しい
digest が出て PASS してしまう。#47 の `source_dirty` は git が無いと働かず、
`init` の `contract.json` にも `frozen_hashes` は無い（下記「採用しない案」参照）。

`signoff` / `signoff-matrix` は書き込み先に sibling `signoff.json` があるとき、
今回作る manifest と次を比較する。

- `body.pins.inputs`（入力ハッシュ集合そのもの）
- `body.pins.netlist`（netlist image の pin: path / sha256 / module / yosys / pipeline / frontend など）
- `body.pins.pin_sha256`（netlist + source + artifacts を束ねる既存 pin）

差分があれば **`--allow-input-change` を明示しない限り上書きしない**（exit 2、
`config:input_hash_mismatch` / `config:source_dirty`、**ファイル未書き込み**）。
`pins.inputs` が変わった場合は `input_hash_mismatch`、netlist pin だけが変わった
場合は `source_dirty` を主理由とする。sibling が破損していて比較できない場合も
`config:resign_manifest_invalid` で拒否する。拒否理由と必要フラグは人間モードの
stderr 1 行と `--json` の `reason` / `changed` / `required_flag` に出る。

**正当な再署名の手順**: まず `rtllink synth` で netlist image と design.toml の
pin を更新し、check → signoff を **`--allow-input-change` 付き**で実行する。これは
「改革をレビューした上で pin の変更を宣言した」という明示オプトインであり、
暗黙の再署名は行わない。古い manifest は消さずに `verify-signoff` で拒否される
ことを確認する（再署名で改ざんを隠蔽しない）。フラグを使って通した場合も、
changed フィールドと使用フラグが出力に出る（表示専用で digest には入らない）。

- ガードは CLI の書き込み境界だけに置く。`build_manifest()` は pure projection
  のままなので、API として直接呼ぶ経路はガード対象外。
- pre-#47 の `inputs` が無い manifest はそのフィールドを比較しない（後方互換）。
  初回署名と pin が完全に同一な再生成は従来どおり通る。
- `verify-signoff` の挙動・digest アルゴリズム・gate policy は一切変えない。
- これは事故防止のガードレールであり、sibling `signoff.json` を書き換えられる
  攻撃者に対する暗号学的保証ではない。

**採用しない案**: `init` の `contract.json` に `frozen_hashes` の TODO 雛形を入れる
案は採用しない。synth 前にはハッシュを知ることができず、TODO を「未記入」として
無視すれば何も守らず、権威ハッシュとして扱えば初回署名から正当な再署名まで
全て失敗する（安全な auto-fill は別作業）。bundled 例の実 `frozen_hashes` は
変更しない。

### ツールチェーン pin（issue #51 / #48 addendum）

**判定を行ったツールチェーン自体も固定する。** 第三者が同じ判定を再現できる
ように、`body.tools` に次を記録し（manifest の `digest` で束ねる）、3 値の
canonical SHA-256 を `tools.pins_sha256` に載せる。

- `tools.lean.toolchain` … `lean-toolchain` ファイルの内容
- `tools.mathlib.revision` … `lake-manifest.json` の `packages[name=mathlib].rev`
- `tools.rtllink.version` … `pyproject.toml` / `lakefile.toml` /
  `cli/rtllink/__init__.py` の **3 宣言を照合した値**（`tests/test_version.py`
  と同じ 3 箇所）

生成時は、pin ファイルの欠落・空・不正、および 3 宣言の不一致を config error
（`version_mismatch` / `toolchain_pin_missing` /
`mathlib_revision_missing`、exit 2）で拒否する。片方だけ更新した古い
バージョン宣言で signoff を作ることはできない。`verify-signoff` は sibling
checkout から同じ 3 値を再計算し、記録値との不一致を
`config:toolchain_drift` / `config:mathlib_revision_drift` /
`config:version_drift`（いずれも FAIL / exit 2）として報告する。3 宣言同士が
割れた場合も `version_drift` になるので、`__init__.py` だけを書き換えて古い
manifest を PASS にすることはできない。`pins_sha256` を持たない pre-#51
manifest は 3 値の照合だけが行われ（後方互換）、`pins.inputs` /
`source_dirty` の定義・走査対象は一切変えない。ツールチェーン pin ファイルを
`pins.inputs` には追加しないため、生成物や CLI 開発中の変更が dirty に数え
られることもない。

#### checker identity と stage 2 の検証範囲（issue #187）

`body.tools.lean` には既存の `toolchain` / `version` / `lake` を維持したまま、
additive に次を記録する（すべて manifest の `digest` 内）:

- `binary_path` … `lean` を PATH から解決し、`lean --print-prefix` が成功すれば
  `<prefix>/bin/lean` を resolved path として記録。取得不能時は `null`。
  （manifest 生成では `lake env which lean` を呼ばない: 依存の materialize を
  誘発し得るため。）
- `binary_sha256` … resolved Lean binary ファイルの SHA-256（64 hex）。未解決・
  読み取り不能時は `null`。
- `kernel_variant` … 標準 Lean 実行を `"lean-standard"` と記述する正直なラベル。
  version プローブ不能時は `"unknown"`。`verified` 等の主張ラベルは使わない。
- `identity_command` … `"lean --version"`。
- `replay` … standalone replay transcript の位置づけ
  （`tool: "scripts/kernel_replay.py"`, `schema_version: 1`,
  `kind: "rtllink.kernel-replay"`, 実行例 command、stage 2 では再計算しない旨）。

**stage 2（`verify-signoff`）の検証範囲**: stage 2 には Lean が無く、環境依存の
checker identity を再計算できない。再計算するのは既存 3 pin
（`tools.lean.toolchain` / `tools.mathlib.revision` /
`tools.rtllink.version`）と `tools.pins_sha256` のみであり、
`binary_path` / `binary_sha256` / `kernel_variant` / `identity_command` /
`replay` および既存の `version` / `lake` は**記録された測定値であり stage 2 で
再検証しない**。manifest digest は body 全体を束ねるため、これらの記録値の
改ざんは `config:digest_mismatch`（exit 2）で検出される（digest を再計算した
改変は stage 2 の環境非依存検証では再導出しない）。既存の toolchain drift
チェック（`toolchain_drift` / `mathlib_revision_drift` / `version_drift` /
`tool_pins_sha256_mismatch`）は不変。Lean 不在・取得失敗時は `binary_path` /
`binary_sha256` が `null`、`kernel_variant` / `version` / `lake` が
`"unknown"` となり、テスト環境でも決定的に動く。

### TCB spec manifest（issue #187）

`body.tcb` の各 TCB ID の意味（バージョン・保証・非保証・仮定）を機械可読に
するレジストリを `cli/rtllink/signoff.py` の `TCB_SPEC_REGISTRY`
（`TCB_SPEC_SCHEMA_VERSION = 1`）を正本として定義する。登録済み ID は既存
ベース 4 件 + 証跡系 6 件の計 10 件:
`TCB-YOSYS-JSON` / `TCB-PATCH-SHIM` / `TCB-EMITTER-P1-P9` / `TCB-KERNEL` /
`TCB-LEAN-EQUIV` / `TCB-FRONTEND-EQUIV` / `TCB-CLR-CONDITION` /
`TCB-SPEC-CONNECTION` / `TCB-BV-DECIDE` / `TCB-SVA-LEAN`。

各 entry は `{id, version, guarantees, non_guarantees, assumptions,
spec_sha256}` を持ち、`spec_sha256 = sha256(canonical(entry - spec_sha256))`。
`registry_sha256 = sha256(canonical(registry mapping))` は全 entry を含む。
特に `TCB-KERNEL` の guarantee は「pinned toolchain の Lean kernel による型検査と
`#print axioms` の axiom whitelist 照合・`KERNEL_TYPECHECKED` 記録」であり、
論理体系の consistency/soundness や Lean kernel 実装バグ非存在は非保証
（下記「trust の層」参照）。

manifest には実際に `body.tcb` から参照される ID の spec を id 昇順で射影する:

```jsonc
{
  "schema_version": 1,
  "registry_sha256": "<64 hex>",
  "entries": [
    {"id": "TCB-KERNEL", "version": "1",
     "guarantees": ["..."], "non_guarantees": ["..."],
     "assumptions": ["..."], "spec_sha256": "<64 hex>"}
  ]
}
```

`body.tcb_spec` は manifest の `digest` で束ねられる。`verify-signoff` は
registry から `registry_sha256` と各 entry / `spec_sha256` を再計算し、schema
不正（`config:tcb_spec_invalid`）、registry 不一致
（`config:tcb_spec_registry_mismatch`）、未知 ID
（`config:tcb_spec_unknown_id:<id>`、`body.tcb` 側の未登録 ID も含む）、欠落
（`config:tcb_spec_missing_entry:<id>`）、余剰
（`config:tcb_spec_unexpected_entry:<id>`）、重複、entry / `spec_sha256`
改ざん（`config:tcb_spec_entry_mismatch:<id>` /
`config:tcb_spec_sha256_mismatch:<id>`）を exit 2 で検出する。`body.tcb_spec` を
持たない pre-#187 manifest は後方互換でスキップして従来どおり検証でき、
既存 `body.tcb` の 4 + 追加エントリの個数・ID・意味と `signoff-v1` gate 判定は
一切変えない。

### trust の層と standalone replay transcript（issue #187）

rtllink が主張する信頼の層を次のように分離する。新しい検証を Lean カーネルや
外部 checker の正しさの主張に拡大しない。

| 層 | 意味 | 非主張 |
|---|---|---|
| `KERNEL_TYPECHECKED` | pinned toolchain の Lean checker が proof module / theorem 宣言を受理した記録（audit / evidence の attestation）。 | Lean kernel・compiler・runtime・toolchain の実装バグ非存在や、論理体系の consistency/soundness の証明ではない。 |
| `#print axioms` whitelist | 証明が依存する axiom 名の記録と whitelist 照合（`sorryAx` / 手書き axiom / 不許可 `bv_decide` axiom の拒否）。 | 論理体系の一貫性証明ではなく、whitelist 内 axiom の soundness を rtllink が証明するわけではない。 |
| 論理体系の consistency / soundness | 方法論上の**仮定**。 | rtllink は証明しない。`KERNEL_TYPECHECKED` や axiom 記録から導出しない。 |
| 外部検証済みカーネル（Rocq4All 等） | 未統合。 | 統合していないため verified kernel の使用や **TCB 縮小**を主張しない。`kernel_variant = "lean-standard"` は標準 Lean 実行の記述ラベルにすぎない。 |
| standalone replay transcript | `scripts/kernel_replay.py` が standalone proof を実際に Lean で実行し、`rtllink.kernel-replay` JSON として記録する証跡。 | checked-in proof / generator / toolchain は trusted input のまま。stage 2 の `verify-signoff` は再実行・再導出せず、transcript は kernel の正しさや consistency を主張しない。 |

**replay transcript ツール**:
`python3 scripts/kernel_replay.py PROOF [--root PATH] [--lean BIN]
[--output PATH] [--timeout SECONDS] [--json]` は repo 内の standalone proof を
Lean で実行し、`schema_version: 1` / `kind: "rtllink.kernel-replay"` /
`toolchain` / `lean_version` / `binary_path` / `binary_sha256` /
`kernel_variant` / `proof`（repo 相対 `path` + `sha256`）/ `command` 配列 /
`exit_code` / `stdout`・`stderr`（正規化 text・`sha256`・bytes）/ `non_claims`
を JSON 出力し、`--output` でファイル保存できる。 stdout / stderr は
CRLF/CR→LF、各行末尾空白除去、末尾空行除去で正規化する。Lean 実行不能時は
`exit_code: null` と `error` を正直に記録して非ゼロ終了する（偽 PASS にしない）。

CI の `lean-proof` job は既存の型チェック / `#print axioms` gate を維持した
まま、実 standalone proofs（`PrimArbiterPpcEquiv.lean` /
`PrimArbiterWideEquiv.lean` / `PrimFifoSyncFull.lean` /
`PrimFifoSyncFrontendEquiv.lean` / `PrimFifoSyncClr.lean` /
`PrimFifoSyncSpecLink.lean`）を replay し、既存と同じ
`actions/upload-artifact@v4` で `kernel-replay-transcripts` artifact を upload
する。transcript は記録された実行結果であり、stage 2 の検証を置き換えない。
unit test は subprocess mock で決定的に検証し、実 proof の replay は CI が
`lean-proof` job で行う。

### X/CDC 反例トリアージと Waiver 自動失効（issue #53）

`xcheck` は conservative な誤検知（x/z 選択が等価な既知 branch を選ぶため
検出器が `top` を出すケース）を 1 件 `report.json` の `xcheck` step detail の
`counterexample` に記録する。これを「レビュー済み」としてゲートに効かせるには
`--triage` で証跡を添付する。

```jsonc
{
  "schema_version": 1,
  "kind": "rtllink.triage",
  "entries": [{
    "id": "cx-48d1443d094c8bfa",   // witness の canonical SHA-256 先頭 16 hex
    "status": "accepted",          // accepted | real-defect | out-of-scope
    "reviewer": "reviewer@example.invalid",
    "rationale": "等価な既知 branch を選ぶ x 選択の保守的誤検知であり実害なし",
    "sha256": "<64 hex>",          // レビューした netlist / cone の SHA-256
    "target": "cone"               // "netlist" | "cone" | pins.inputs.files の repo 相対 path
  }]
}
```

- `schema_version: 1` と `kind: "rtllink.triage"` は必須。欠落・不一致は
  証跡ファイル不正として config error（exit 2）。
- `id` は witness の `canonical()` を SHA-256 し先頭 16 hex に `cx-` を付けた
  決定的な値。`body.triage.counterexamples[]` に id / witness / `detail_hash` を
  残すので、まず `--triage` なしで `signoff --json` を実行して id と下記 anchor
  を読み取り、証跡ファイルを作る（この時点の gate は exit 3 = UNRESOLVED）。
- `sha256` の比較対象は `body.triage.evidence` に記録する。`target: "netlist"`
  なら pin 済み画像 SHA-256（`design.toml` の `netlist.sha256`）、
  `target: "cone"` ならその反例のコーン anchor
  `sha256(canonical({netlist, inputs, counterexample}))`、repo 相対 path なら
  `pins.inputs.files` の当該 SHA-256 に一致する必要がある。コーン anchor は
  ネットリストに #47 の全ローカル入力（RTL / shim / include / patch /
  build script）を束ねるため、RTL を 1 バイトでも書き換えると値が変わる。
  RTL のみの変更も確実に失効させたい場合は `cone`（または RTL ファイルの
  repo 相対 path）を `target` にする。
- `status` の `accepted` / `out-of-scope` は反例を解決する waiver。`real-defect`
  は確認済み不具合として `triage_real_defect:<id>` で FAIL にする（waiver に
  しない）。reviewer と根拠は空にできない。
- report に無い id の entry（例: 修正されて消えた反例の古い証跡）は
  `triage_orphan:<id>` を **note としてだけ**記録し、PASS / FAIL / UNRESOLVED
  の判定は変えない（証跡の残骸を可視化するため）。逆に report 側の反例が
  manifest から消えていたり witness が変わっていたりすると verify が
  `config:triage_counterexample_set_mismatch` /
  `config:triage_counterexample_changed:<id>` で拒否する（exit 2）。反例は
  `counterexample` が `detail_hash` の whitelist に入るため `decisions[]` と
  `report_ref.inline` の両方で束ねられ、stdin 形式でも再射影できる。
- manifest は `body.triage`（entries / counterexamples / evidence と自己ハッシュ
  `triage.sha256`）を `digest` で束ねる。未レビューの反例は
  `triage_unreviewed:<id>`、記録ハッシュが現在の RTL / netlist / cone と
  不一致なら `triage_stale:<id>` の **UNRESOLVED**（exit 3）として gate を落とす。
  古い waiver だけで PASS し続けることはできない。
- `verify-signoff` は sibling checkout から evidence を再計算し、 drift を
  `triage_stale:<id>`（UNRESOLVED）として assessment にマージする。同時に
  RTL が書き換わっていれば #47 の `config:input_hash_mismatch`（exit 2）も
  従来どおり報告する。
- `body.triage` を持たない旧 manifest はトリアージ判定をスキップする。
  `digest` / `assessment` の再計算、`pins.inputs`（#47）と tool pins（#51）の
  定義・走査対象・後方互換は一切変更しない。

### X/Z と timing の役割分担（#156 Task 3）

| 対象 | 担当 | 現状の証跡 / gate | non-claim |
|---|---|---|---|
| X/Z（4 値 stateful X） | `xcheck` CLI / `RTLLink.XFreeRefinement`・`XOptimismCheck`・`XVal` | `xcheck` step を required step として実行（`skid_buffer_x` は 7,344 checks）。conservative witness は `report.json` の `xcheck.counterexample` と `xcheck_counterexample.vcd` に残り、`--triage`（`rtllink.triage`、cone/netlist anchor 束縛）が無い限り gate は `triage_unreviewed:<id>` で UNRESOLVED（exit 3）。`--sabotage` は 19 failures / exit 1 で非空文化を確認。 | 任意 RTL の汎用 X/Z 検証器ではなく、2 値 Lean 等価性証明の対象外。X/Z を 0/1 へ黙って近似しない。X-free の証明を主張しない。 |
| timing / synthesis | rtllink の対象外。外部 STA / 合成ツールで実行 | rtllink に timing 用 evidence kind / schema / CLI flag / contract gate は**未実装**。`--sva-evidence` は SVA assertion 専用（`kind: rtllink.sva-evidence`）で STA 結果は渡せない。STA の結果・ログ・制約・netlist/tool hash は外部成果物として別途保存・レビュー・hash 固定する運用であり、`pins.inputs` は rtllink 入力の hash であって STA 出力のバインディングではない。 | rtllink は timing を証明・検証・gate しない。STA ツールや制約の正しさ、タイミング収束、物理合成は外部前提。将来 gate 化するなら `rtllink.sta-evidence` 等の additive schema と optional gate を別途設計する。 |
| SVA property | 直接 `spec --sva` / `--sva-lean`（限定 subset）または外部 SBY + `--sva-evidence` | 直接 lowering は単一クロック / 2 値 / bounded delay `<= 8`（および #58 fixture）、複雑な SVA・multi-clock・4 値・大規模 BMC/PDR は `--sva-evidence` の hash-bound 外部証跡。 | `--sva-evidence` は外部ツールの PASS と bytes を束ねるだけで、rtllink が再証明するわけではない。4 値 SVA は直接 lowering の対象外であり、X/Z の記述は `xcheck` + `--triage` 側で扱う。 |

`--triage` の反例 ID・anchor・失効条件は上の「X/CDC 反例トリアージと Waiver
自動失効」を参照。`--triage` は保守的 X/CDC 反例のレビュー証跡であり、
timing/STA の証跡ではない。

## gate policy `signoff-v1` チェックリスト

| 項目 | 必要条件 | 判定 |
|---|---|---|
| 必須ステップ | `contract.signoff.required_steps`（未宣言時は `inventory, gen, crosscheck, audit`）が `PASS` かつ `ran == true`。`xcheck.enabled` なら `xcheck` も必須。 | `decisions[*]`。全 SKIP は `required_step_missing:*` で FAIL。`--skip-crosscheck` は `crosscheck_excluded` で FAIL。 |
| 正当な SKIP | `contract.signoff.skipped_steps[]` に `{step, status:"SKIP", reason}` を宣言した step だけを非対象として扱う。required との重複・宣言なき SKIP・宣言と report の不一致は不可。 | `skip_declaration_mismatch:*` / `undeclared_skip:*` で FAIL。SKIP は PASS に書き換えず、`gates.skipped_steps` と `scope` に理由を残す。 |
| 未判定 | `report_ref.exit_code == 0`、`summary.TIMEOUT == 0 && UNKNOWN == 0`。 | `3` は UNRESOLVED（exit 3）。FAIL があれば FAIL が優先。 |
| 必要定理 | `contract.formal.theorem`（+ contract 宣言分）が `proofs.proved` に `KERNEL_TYPECHECKED` で存在。 | module SHA が `frozen_hashes` と不一致なら exit 2。未判定は UNRESOLVED。 |
| vacuity | `audit.vacuity.ok == true`、witness SHA 記録済み。 | FAIL は exit 1、TIMEOUT/UNKNOWN は exit 3。 |
| mutant | `unknown == 0`、`evaluated == total`、`killed == total`、独立作者が `contract.signoff.required_independent_mutants`（未宣言時は既定 1 件、`acceptance.independent_mutants` はフォールバックに使わない）、`capped == false`。 | survived/capped/independent 欠落は FAIL、unknown は UNRESOLVED。分母は `killed + survived`。0 を宣言する場合は contract で代替証跡と「作者 Independent ではない」を明示（現在の bundled example に 0 宣言はない。旧 `prim_arbiter_wide` は issue #70 で 2 に引き上げ）。 |
| 許容 TCB | `tcb[]` 非空、`axioms.custom == []`、`native_decide == false`、whitelist 外 axiom なし。 | 違反は FAIL。`bv_decide` は backend が許可時のみ。 |
| 禁止操作 | 全 SKIP の exit 0、scope 付き SKIP の PASS 化、timeout 引き上げ、手書き axiom。 | `scope` / `timeout_source` / `axioms` を検査。timeout 引き上げは `timeout_source != default` を理由に記録して隠蔽しない。 |
| 非主張 | `contract.non_claims` が verbatim で 1 件以上。 | 空は FAIL。 |
| pin 整合 | 画像 SHA == `design.toml.sha256` == `contract.yosys_pin.json_sha256`、`pin_sha256` 再計算一致。 | 不整合・unpinned・古い report は exit 2。 |
| ツールチェーン pin (#51) | `tools.lean.toolchain` / `tools.mathlib.revision` / `tools.rtllink.version`（3 宣言照合）が現在の checkout と一致し、`tools.pins_sha256` が再計算一致。 | drift / 3 宣言不一致は `config:toolchain_drift` / `config:mathlib_revision_drift` / `config:version_drift` で exit 2。 |
| 入力同一性 | `pins.inputs` がローカル RTL / shim / include / patch / build script の SHA を記録し、生成・verify で再計算一致、`frozen_hashes` とも整合。 | `config:input_hash_mismatch` は exit 2。`pin_sha256` の定義は不変。 |
| source dirty | signoff 入力と `design.toml` / `contract.json` に未コミット変更なし（生成物は除外）。 | `config:source_dirty` は exit 2。 |
| X/CDC 反例 triage (#53) | report の各反例 id に status / reviewer / 根拠 / SHA-256 付き entry があり、そのハッシュが現在の netlist / cone / pin 済み入力と一致する。verify は report_ref から反例を再射影して id 集合・witness を照合。 | 未レビューは `triage_unreviewed:*`、失効は `triage_stale:*` で UNRESOLVED（exit 3）。`real-defect` は FAIL。反例の欠落・追加・改変は exit 2。旧 manifest は判定スキップ。 |
| SVA 外部証拠 (#59) | `contract.signoff.sva_evidence_required` が true のとき、`coverage.sva.evidence` に結果 JSON の SHA-256 とログ/coverage の SHA-256、result / `generated_at` が記録され、result が PASS。欠落・ FAIL・未判定・`OUT_OF_SCOPE` のみは不可。non-goal は reviewer / reason / alternative.procedure+evidence / design_sha256 を記録。 | 欠落 `sva_evidence_missing`、FAIL `sva_evidence_result_fail`、未判定 `sva_evidence_unresolved`（exit 3）、waiver のみ `sva_evidence_waiver_not_accepted` は FAIL / exit 1。不正 waiver と verify の再ハッシュ不一致は exit 2。required=false なら additive。直接 Lean 化は下記 #58。 |
| SVA→Lean 部分集合 (#58) | `contract.signoff.sva_lean_required` が true のとき、`body.evidence.sva_lean` に定理名・Lean path/sha・emitter 由来の `signal_map` / `subset` / `properties`・witness 情報・`TCB-SVA-LEAN` が記録され、status が `KERNEL_TYPECHECKED` **かつ** witness 到達。verify は Lean / 証跡 / witness の bytes と定理宣言を再計算。 | 証跡欠落 `sva_lean_missing`（FAIL / 1）、witness 欠落 `sva_lean_witness_missing` / `reached:false` の `sva_lean_vacuous` / `UNVERIFIED` の `sva_lean_unverified`（いずれも UNRESOLVED / 3）、改変・定理不在・信号マップ不一致・自己ハッシュ不一致は `config:sva_lean_*`（FAIL / 2）。fixture は `sva_lean_fixture` note。required=false なら additive。直接 lowering は実 RTL assertion の証明ではない（実 RTL の外部証明は上記 #59 の gate 経路）。 |
| manifest | `digest` 再計算、`report_ref.sha256` 一致、`assessment` 再計算。 | `verify-signoff` が行う。不一致は exit 2。 |
| TCB spec manifest (#187) | `body.tcb_spec` があるとき、`schema_version` / `registry_sha256` / 参照 ID 集合 / 各 entry の `spec_sha256` を registry から再計算。 | 改ざん・未知 ID・欠落・余剰は `config:tcb_spec_*`（exit 2）。pre-#187 manifest は後方互換でスキップ。gate 判定は不変。 |
| checker identity (#187) | `tools.lean.toolchain` は従来どおり再計算し、`pins_sha256` を照合。`binary_path` / `binary_sha256` / `kernel_variant` / `replay` は生成時の記録値。 | 環境依存の記録値は stage 2 で再検証しない（改ざんは `config:digest_mismatch`）。Lean 不在時は `null` / `"unknown"`。 |
| frontend 等価性 (#156 Task 2) | contract が additive な `lean_equivalence_frontend_*` pins を宣言するとき、`body.evidence.frontend_equivalence` に 3 画像 SHA・frontend・Lean path/sha・定理一覧・`axioms_observed`・`proof_kind: frontend-independent-image`・`TCB-FRONTEND-EQUIV` を記録。verify は evidence/Lean/3 画像 bytes と全定理宣言・axiom whitelist を再計算。 | 添付時の自己ハッシュ不一致・改ざん・定理不在・画像不一致は `config:frontend_equivalence_*`（FAIL / 2）。`--frontend-equiv` なしの既存呼び出しと #145 required gate は不変。`lean_equivalence_frontend_required` を true にした場合のみ欠落 `frontend_equivalence_missing`、未判定 `frontend_equivalence_unverified`。prim_fifo_sync は CI で常時添付・検証、required は false のまま additive。init は生の等式が偽のため reset-state 等式+差分のみで、未達を明記。 |
| clr_i=1 定理 (#156 Task 3) | contract が additive な `lean_equivalence_clr_*` pins を宣言するとき、`body.evidence.clr_condition` に 3 画像+3 モデル SHA・Lean path/sha・15 定理一覧・`axioms_observed`・`proof_kind: unmodified-emitted-model-clr`・semantics・`TCB-CLR-CONDITION` を記録。verify は evidence/Lean/3 画像/3 モデル bytes と全定理宣言・axiom whitelist を再計算。 | 添付時の自己ハッシュ不一致・改ざん・定理不在・画像/モデル不一致は `config:clr_condition_*`（FAIL / 2）。`--clr-condition` なしの既存呼び出しと #145 required gate は不変。`lean_equivalence_clr_required` を true にした場合のみ欠落 `clr_condition_missing`、未判定 `clr_condition_unverified`。prim_fifo_sync は CI で常時添付・検証、required は false のまま additive。storage 非クリアを含む 1-step 意味論のみで抽象 flush 仕様や他パラメータは非主張。 |
| 機能仕様接続 (#156 Task 4) | contract が additive な `lean_equivalence_spec_connection_*` pins を宣言するとき、`body.evidence.spec_connection` に 3 画像+3 モデル SHA・legacy D2/link SHA/定理名・Lean path/sha・32 定理一覧・generic 4 定理・`axioms_observed`・`proof_kind: spec-transfer-connection`・assumptions/mapping/legacy/measurement/non_claims・`TCB-SPEC-CONNECTION` を記録。verify は evidence/Lean/3 画像/3 モデル/legacy 2 ファイル bytes と具体 32 定理の宣言・`axioms_observed` 全件（generic 4 定理含む）・axiom whitelist を再計算。 | 添付時の自己ハッシュ不一致・改ざん・定理不在・画像/モデル/legacy 不一致は `config:spec_connection_*`（FAIL / 2）。`--spec-connection` なしの既存呼び出しと #145 required gate・#156 Task 2/3 証跡は不変。`lean_equivalence_spec_connection_required` を true にした場合のみ欠落 `spec_connection_missing`、未判定 `spec_connection_unverified`。prim_fifo_sync は CI で常時添付・検証、required は false のまま additive。`clr_i=0`/`rst_ni=1`/invariant 下の 1-step と run のみで `clr_i=1`・reset 中 storage・他パラメータ・import-level legacy bridge は非主張。 |
| Lean 等価性証明 (#62 / #101) | `contract.signoff.lean_equivalence_required` が true のとき、`body.evidence.lean_equivalence` に定理名・Lean path/sha・2 画像 sha・`proof_kind`・tcb_ids・bundle sha が記録され、status が `KERNEL_TYPECHECKED`。verify は Lean / 画像 / 証跡 JSON の bytes と定理宣言を再計算。 | 欠落 `lean_equivalence_missing`（FAIL / 1）、未判定 `lean_equivalence_unverified`（UNRESOLVED / 3）、改変・定理不在・自己ハッシュ不一致は `config:lean_equivalence_*`（FAIL / 2）。fixture は `lean_equivalence_fixture` note。required=false なら additive。issue #101 の `issue101_counter`（yosys / yosys-slang + カーネル `decide`）、issue #145 の `prim_fifo_sync`（未改変 2 画像 53/47 cells + カーネル `simp`/helper lemma 証明）と issue #156 Task 4 の `prim_arbiter_ppc`（未改変 2 画像 19/19 cells + カーネル `simp`/1-bit helper lemma 証明、`lean_equivalence_first_image` で sibling pin を束縛）および `prim_arbiter_wide`（未改変 2 画像 23/23 cells, `N=4/EnDataPort=1/DW=8` + カーネル `simp`/1-bit helper lemma 証明）が independent-image で PASS（`lean_equivalence_independent_image_required` 下では fixture を拒否）。他の 2 example は fixture のまま。 |
| パラメータ行列 (#57) | `[matrix].configs` 各構成に個別 `signoff.json` と `report.json` があり、全 manifest が `signoff-v1` PASS。宣言 hash / manifest digest / 集合に加え、`configs[].params`（base + 上書きの実効値）、`<id>/signoff.json` パス、manifest の `configurations[0].id` が宣言 id と一致。重複 id は拒否。 | 不一致は `config:matrix_config_params_mismatch:<id>` など exit 2（digest を再計算しても不可）。1 構成でも FAIL / UNRESOLVED なら行列 FAIL（exit 1）。`signoff-matrix --json` / `verify-matrix --json` は 1 JSON。 |
| bv_decide 証明 (#63) | `contract.signoff.bv_decide_required` が true のとき、`body.evidence.bv_decide` に定理名・Lean path/sha・生成 axiom 名（attestation 付き）・戦略・advisory ラベル・`TCB-BV-DECIDE` が記録され、status が `KERNEL_TYPECHECKED`。verify は Lean / 証跡 / attestation の bytes と定理宣言を再計算。 | 欠落 `bv_decide_missing`（FAIL / 1）、未判定 `bv_decide_unverified`（UNRESOLVED / 3）、改変・定理不在・自己ハッシュ不一致は `config:bv_decide_*`（FAIL / 2）。fixture は `bv_decide_fixture`、`scale-opt-in` は `bv_decide_scale_opt_in`、Python crosscheck は `bv_decide_crosscheck_advisory` note。required=false なら additive。実 large-scale proof は opt-in の実証跡スクリプト（`scripts/bvdecide_large.py --execute`）で生成可能で、CI は軽量 fixture のみ。 |

`lake build` の exit code は `tools.lake_build` に記録する。既定は report の
audit 結果から付与し、未判定なら `null`（UNRESOLVED）。CI で先に
`lake build` を実行している場合は `--lake-build-exit $?` で実績を渡す。
失敗を 0 と偽った manifest は PASS にしない。

## example ごとの必須定理・正当な SKIP・非主張

| example（`signoff --gate`） | 必須定理（`formal.theorem` @ `theorem_module`） | 独立 mutant 要件 | 証跡強度（作者／レビュー） | 正当な SKIP（`signoff.skipped_steps`） | 非主張 |
|---|---|---|---|---|---|
| prim_fifo_sync | `primFifo_one_step` @ `RTLLink.Spec.PrimFifoLink`（＋ #145 independent-image 証跡の `primfifo_step_eq` @ `RTLLink.Spec.Gen.PrimFifoSyncEquiv`、＋ additive #156 Task 2 証跡の `primfifo_sv2v_vs_indep_step_eq` @ `RTLLink.Spec.Gen.PrimFifoSyncFrontendEquiv`、＋ additive #156 Task 3 証跡の `primfifo_clr_step` @ `RTLLink.Spec.Gen.PrimFifoSyncClr`、＋ additive #156 Task 4 証跡の `primfifo_one_step_transfer_B` @ `RTLLink.Spec.Gen.PrimFifoSyncSpecLink`） | 2 | 2 件の独立レビュアー mutant（`indep_*`）。#145 で未改変 2 画像（53/47 cells）の 21-bit 全状態・全入力 `init`/`step`/`out` カーネル証明を independent-image として搭載（全入力は `clr_i` を含む）。Task 2 で sv2v 画像（49 cells）と slang 2 画像の emitted モデル間の全 21-bit `step`/`out` 等価を追加証明（init は under_rst 差で生等式が偽のため reset-state 等式+差分のみ、加えて証跡は additively 検証）。Task 3 で未改変 3 モデルの `clr_i=1` 1-step 挙動（pointer 0、storage 非クリア、under_rst/out 非依存）を別定理として追加証明。Task 4 で generic refinement 層と legacy 3 モデルへの `primfifo_one_step_transfer_*`/`primfifo_out_transfer_*`/`primfifo_refinement_*`（`clr_i=0`/`rst_ni=1`/invariant 下）を追加証明 | `xcheck`（`enabled = false`） | `contract.non_claims` 13 件（改変済み netlist の legacy 主張、Pass/Secure、Yosys TCB、emitter P1–P9、X/Z、2 画像は flow-level 独立性で frontend 独立ではない等）を verbatim。Task 2/3/4 証跡の non_claims は別 JSON に記載（TCB 未解消、JSON↔Lean/emitter 移植未実施、生 init 等式未達、clr_i は storage flush ではなく抽象 flush 仕様未接続、Task 4 の clr_i=1/reset 中 storage/import-level legacy bridge 非主張、他パラメータ等） |
| prim_fifo_async | `primFifoAsync_bin2gray_roundtrip` @ `RTLLink.Spec.CdcFifoAsync` | 1 | 1 件の独立レビュアー mutant（`indep_*`） | `xcheck`（`enabled = false`） | 各 contract の `non_claims` を verbatim |
| prim_arbiter_ppc | `primArbiterPpc_first` @ `RTLLink.Spec.PrimArbiterPpcLink`（＋ #156 Task 4 independent-image 証跡の `primarbiterppc_step_eq` @ `RTLLink.Spec.Gen.PrimArbiterPpcEquiv`） | 2 | 2 件の独立レビュアー mutant（`indep_*`）＋未改変 upstream 2 画像の全状態・全入力 `init`/`step`/`out` カーネル証明を independent-image required gate として搭載 | `xcheck`（`enabled = false`） | 同上。加えて Task 4 証跡の non-claims は別 JSON に記載（flow-level 独立性で frontend 独立ではない、Yosys/slang/emitter/JSON/Lean は trusted base、N=4/EnDataPort=0/DW=32 以外のパラメータ・X/Z/timing/assertion macro・legacy adapted 定理は対象外） |
| prim_arbiter_wide | `primArbiterPpcData_eq` @ `RTLLink.Spec.PrimArbiterPpcEdp1Link`（＋ #156 Task 4 independent-image 証跡の `primarbiterwide_step_eq` @ `RTLLink.Spec.Gen.PrimArbiterWideEquiv`） | 2（旧 0 の scope reduction は解消。issue #70） | 3 件の implementer mutant **＋ 2 件のレビュアー mutant**（`indep_edp1_backpressure_leak` / `indep_n8_gnt_prefix_or`、各々 `decide` 反例で FAIL）。Python crosscheck は独立評価器だが implementer 作成で独立証拠に算入しない。未改変 upstream 2 画像の全状態・全入力 `init`/`step`/`out` カーネル証明を independent-image required gate として搭載 | `xcheck`（`enabled = false`） | 同上。加えて Task 4 証跡の non-claims は別 JSON に記載（flow-level 独立性で frontend 独立ではない、Yosys/slang/emitter/JSON/Lean は trusted base、N=4/EnDataPort=1/DW=8 以外のパラメータ・X/Z/timing/assertion macro・legacy adapted 定理は対象外） |
| skid_buffer_x | `xHold_step` @ `RTLLink.XVal` | 3 | 3 件の独立レビュアー mutant（`indep_*`）＋ **`--triage` レビュー証跡が実 run の PASS 条件**。未添付は UNRESOLVED（exit 3） | `gen`（M2 は checkout 済み `RTLLink.XVal` をカーネル対象とし、netlist emitter が無い。report の SKIP と `ran == false` を gate が照合） | 同上。`xcheck` が conservative 反例を記録するため、実 run を PASS にするには `--triage` 証跡が必要（未添付は UNRESOLVED） |
| issue101_counter（#101、独立 2 画像） | `formal.theorem` は未宣言（必須定理は #62 証跡の `issue101_counter_step_eq` @ `RTLLink.Spec.Gen.Issue101CounterEquiv`） | 1 | 1 件の implementer mutant + 1 件の独立レビュアー mutant（`indep_reset_ignored`）、いずれも `decide` 反例で FAIL。**実独立 2 画像**（`read_verilog` / `read_slang`）+ カーネル `decide` の step/init/out 証明 | `xcheck`（1 クロック 2 値の small counter で CDC/X 非対象） | `contract.non_claims` 5 件（frontends / emitter は TCB、timing・X/Z・他ブロック非対象、slang の `setundef -zero` + rename は開示済み、この example の卒業は自身のみで他 example は各 contract の証跡強度に従い v0.5.9 時点の fixture は `prim_fifo_async` / `skid_buffer_x` の 2 例）を verbatim |

5 例すべてが `contract.signoff` を宣言し、fixture report から作った manifest は
gate PASS（exit 0）。`frozen_hash_mismatch` を避けるため、各 contract の
`frozen_hashes` / `theorem_module` は実行中の checkout に同期済み（issue #52）。
Lean / emitter / crosscheck / `design.toml` は変更していない。実 run では
`skid_buffer_x` だけ triage 証跡が必要で、他 4 例はそのまま gate PASS。
`prim_arbiter_wide` の独立 mutant 2 件は Lean で `LAKE_JOBS=1` +
共有 `.lake` symlink により `decide` 反例（exit 1）を確認済み。
`issue101_counter` は上記 5 例とは独立に追加した example で、既存 5 例の
pin / digest / gate は一切変更していない。

## テストと今後

`PYTHONPATH=cli python3 -m unittest tests.test_signoff tests.test_equivalence -v` が
決定性、改ざん、stale report、gate 真理値表、CLI 契約、stdin manifest の
verify（inline のハッシュ照合と後方互換）、CI の 2 段ゲート配線、および
`pins.inputs`（ローカル RTL / shim / patch / build script の改変で digest が
変わり gate が exit 2 になること／クリーンなら従来どおり PASS）、および
ツールチェーン pin（`lean-toolchain` / `lake-manifest.json` / 3 バージョン
宣言のいずれかの変更で旧 manifest が拒否され、宣言不一致が生成時 config
error になること）も fixture だけで検証する（Lean 不要）。`BundledExampleGateTests`
が 5 例すべてについて contract 宣言・frozen hash・必要定理・独立 mutant 要件と
fixture gate の PASS、宣言なき SKIP / 宣言と report の不一致の FAIL、`--json`
単一 JSON と exit 契約を固定する（CI の `unittest discover` で実行）。
`TriageTests` が triage 付き PASS、未レビュー反例と RTL 書き換え後の
UNRESOLVED、`real-defect` の FAIL、不正証跡の exit 2、digest / assessment
再計算、`--json` 単一 JSON と exit 0/1/2/3、#47 / #51 の不変を固定する。
`SvaEvidenceTests` が証拠あり PASS、result FAIL / 未判定、必須宣言下の
欠落、証拠ファイル改変時の verify FAIL、waiver の理由・代替手順と機械可読
検証、不正 waiver の exit 2、digest / assessment 再計算、`--json` 単一 JSON
と exit 契約、#47 / #51 / #53 の不変を fixture（Lean 不要）で固定する。
`tests/test_lean_equivalence.py` の `LeanEquivEvidenceTests` が fixture 証明あり
PASS、Lean ファイル改変 / 定理欠落 / digest 再計算偽造の verify FAIL、required
宣言下の欠落 FAIL、`UNVERIFIED` の UNRESOLVED、fixture の note 可視化、
independent-image 要求下の fixture 拒否、`--json` 単一 JSON と exit 0/1/2/3、
#47 / #51 / #53 / #57 / #59 の不変を fixture（Lean 不要）で固定する。
`tests/test_issue101.py` の `Issue101EvidenceTests` が **2 画像 sha の実 bytes
一致と相異**、independent-image 証跡の required gate PASS と verify 再計算、
証跡欠落 FAIL、fixture 証跡の拒否、画像 bytes / 定理宣言改変の verify FAIL を
固定し、`Issue101KernelTests` が real proof の `lake env lean` typecheck を
（ビルド済み環境でのみ）実行する。
`tests/test_sva_lean.py` の `SvaLeanEvidenceTests` が emitter の信号マップと
fixture Lean の一致、witness あり PASS、witness 欠落 / `reached:false` /
`UNVERIFIED` の UNRESOLVED、証明・witness 改変と偽造 witness の verify FAIL、
信号マップ / subset / 定理不一致の config error、fixture note、#59 外部証拠
との併用、`--json` 単一 JSON と exit 0/1/2/3 を固定する（Lean 不要）。
fixture 自身の typecheck は共有 `.lake/packages` を symlink し `LAKE_JOBS=1
lake env lean lean/RTLLink/Spec/SvaLeanFixture.lean` で確認する。
`ParamMatrixTests` が 2 構成（PASS + FAIL）の集約 FAIL、全 PASS の PASS、
UNRESOLVED 構成の集約 FAIL、構造体改ざん / 宣言 hash 不一致の exit 2、
構成別 triage 束込み、`--json` 単一 JSON と既存 `signoff-v1` 判定の不変を
fixture（Lean 不要）で固定する。

## 第 2 画像との観測境界差分（epic #14 S3 / opt-in）

**主張しないこと**: Yosys 自体、patch / shim、emitter、第 2 の生成経路の正当性。
2 つの画像はどちらも**入力**であり、「2 つの独立経路が観測境界で一致した」
という事実だけを記録する。

```bash
# 明示指定がないと SKIP（既存の別 params 画像を自動で比べない）
./rtllink equivalence examples/prim_arbiter_wide/design.toml --json

# 同じ RTL・同じ params を別経路で生成した pin 済み画像を明示して比較
./rtllink equivalence examples/prim_arbiter_wide/design.toml \
  --against /path/to/second_image.json --json
```

- 第 1 画像は `design.toml` の pin 済み画像、第 2 画像は `--against PATH` が
  唯一の入口。`prim_arbiter_wide` の `n4_edp1_dw8`（N=4/EDP=1/DW=8）と
  `n8_edp0_dw32`（N=8/EDP=0/DW=32）は **params が異なるため比較しない**。
  repo に同 RTL・同 params の 2 画像が無いので、検出器は汎用 API
  （`rtllink.equivalence.load_image()` / `compare()` / `vectors_for()` /
  `verify_result()`）として提供する。ライブラリからは任意の 2 画像と
  `witnesses` を渡せる。`witnesses` は「入力＋状態のフラット bit vector」か
  「入力だけの vector（状態ビットは 0 で埋める）」のどちらでも受け付けるので、
  crosscheck の concrete control assignments をそのまま再利用できる。
- **観測境界**: 全 output port の各ビットと、storage cell の D（次状態）ビット。
  同じ入力割当て・同じ状態割当てで独立 Python 評価器が両画像を評価し、
  境界ビットごとに一致を数える。評価器は emitter とコードを共有しない。
- **fail closed**: 未対応 cell / X,Z リテラル / 未駆動 bit / 組合せループは
  `UNSUPPORTED`（exit 1）。入力 port・出力 port・reg 幅の不一致は
  `FAIL`（exit 1、checks=0）。どちらもサイレント SKIP や PASS にならない。
  対応 cell は `$and/$or/$xor/$not/$mux/$reduce_or/$reduce_and/$logic_not/
  $logic_and/$eq` と storage `$adff/$dff` のみ。
- **ベクタ**: 全 0 / 全 1 / one-hot / `witnesses` / pin 済み 32-bit LCG の
  決定的サンプリング（既定 2000 ドロー、seed=1）。`exhaustive_limit` を
  明示し空間が収まる場合だけ全列挙。**既定は網羅ではない**。
- **非主張**: Yosys / 生成経路の正しさ、clock/reset control pin の意味、
  timing / synthesis / chparam 一般性、内部 storage 表現の同一性（平坦配列
  vs unpacked）、列挙外の reset・undef・X/Z。結果の `non_claims` に明記する。
  TCB は「Yosys 0.71 の出力が正しい」から「2 経路が観測境界で一致する」へ
  縮小した（`tcb_delta`）。
- 結果は `{schema_version, kind, digest, report}` の **1 JSON オブジェクト**
  （#10 契約）。`digest = sha256(canonical(report))`。exit code は
  `0` PASS/SKIP、`1` FAIL/UNSUPPORTED、`2` config 不正。
- `rtllink signoff ... --equivalence eq.json` は結果を `body.equivalence`
  に **additive** に載せるだけ。既存の `pins.netlist.modified` / `tcb` /
  `non_claims` / `digest` 計算 / `assessment` / gate policy は不変で、
  equivalence の成否は sign-off を PASS にも FAIL にもしない。
  `verify-signoff` は `body.equivalence.digest` を再計算して改ざんを検出する。
- **由来チェック**: 添付時に `images[0].sha256` を `design.toml` の
  `netlist.sha256`（= manifest の `pins.netlist.sha256`）と照合し、
  可能なら `module` も照合する。**必ず equivalence と同じ design.toml を
  使うこと**。別設計の証拠を付けた場合は config error（exit 2、
  `equivalence_image_mismatch`）で、`verify-signoff` も同じ照合を行う。
  `images[].path` は入力文字列をそのまま記録するので、画像の同一性は
  SHA-256 で判断する（path の綴りは主張に含めない）。

## Lean 等価性証明の必須証拠（issue #62 + #101）

### 実第 2 画像を卒業した範囲と残る non-claim（先に読むこと）

**issue #101 で 1 ブロックだけ実第 2 画像を達成した。**
`examples/issue101_counter/rtl/counter.sv`（未改変 4-bit counter）から
`scripts/build-issue101-images.sh` が 2 つの独立画像を生成する:
`data/counter_yosys.json`（yosys `read_verilog -sv`, sha256
`23c3e5f2…562ca60`）と `data/counter_slang.json`（yosys-slang `read_slang
--std 1800-2017`, sha256 `b7af5a2c…53b3d`）。後者は slang が出す x の
don't-care アームを `setundef -zero` で 0 に正規化し、モジュール名を
`counter_slang` に rename するだけ（RTL はバイト同一）で、generic emitter が
両画像から `CounterYosys` / `CounterSlang` を生成する。
`lean/RTLLink/Spec/Gen/Issue101CounterEquiv.lean` が
`issue101_counter_init_eq` / `issue101_counter_step_eq` /
`issue101_counter_out_eq` を `decide`（新規 axiom / native_decide なし）で
カーネル証明し、証跡は `proof_kind: "independent-image"` として required gate
を通る。verify は両画像・Lean・証跡の bytes と定理宣言を再計算する。
`#print axioms` の実測は
`examples/issue101_counter/evidence/lean/axioms.txt` に記録し、3 定理とも
`[propext, Quot.sound]`（whitelist 内、新規 axiom / sorryAx / native_decide /
bv_decide なし）であることを確認済み。

**残る範囲は変わらない。** 他の 2 bundled example (`prim_fifo_async`,
`skid_buffer_x`) の等価性証跡は fixture のままで、
`lean/RTLLink/Spec/Gen/LeanEquivFixture.lean` の `stepB` は同じ pin 済み JSON を
同じ emitter で再生成したモデルである。`prim_arbiter_wide` の legacy 2 枚
(`n4_edp1_dw8` と `n8_edp0_dw32`) は構成が異なり、上の `equivalence` 検出器でも
意図的に比較しない（Task 4 の独立 2 画像は別途 additive な generic config で
同じ `N=4/EnDataPort=1/DW=8` を比較する）。Yosys / yosys-slang / emitter の正しさ、timing、X/Z、
複数クロック、実 large-scale ブロックの証明は主張しない。fixture の manifest
は必ず `proof_kind: "fixture"` と assessment の `lean_equivalence_fixture` note
に残る。

### `prim_fifo_sync` の段階 3+4（stage 3+4）は卒業（issue #130 / #141 / #145）

`prim_fifo_sync` の未改変 RTL 2 画像等価性は issue #145 で**達成した**。
Yosys 0.48/0.71 の `read_verilog -sv` が未改変 `prim_util_pkg.sv` の function 内
`return` を parse できないブロッカーは変わらないため、画像 A は issue #141 の
文書化されたフォールバック（異なる Yosys リリース／slang.so build の
`read_slang` + rename）で作る。独立性は**フロー級**であり 2 つの異なる SV
parser ではない。

| | image B | image A |
| --- | --- | --- |
| path | `data/prim_fifo_sync_slang_unmodified.json` | `data/prim_fifo_sync_indep_unmodified.json` |
| sha256 | `3329472a20db4574a1b48e34fe8484b8b73d9ad4aab973fb97f09936a7ec9cea` | `041a735ca1551d79e250701a7f369ff8f809b863b39e7660b3f9013b28b26968` |
| flow | yosys-slang 0.48 `read_slang` | yosys-slang 0.71 `read_slang` + `rename` |
| module | `prim_fifo_sync` | `prim_fifo_sync_indep` |
| cells | 53 | 47 |

issue #145 で generic emitter (`cli/rtllink/emit_generic.py`) の既定出力を
**BVDecide-native な純粋 BitVec AST** に変更した。`ofBoolListLE` を使わず、
比較を `BitVec.ult`/`ule`/`slt`/`sle` と `==`/`!=` に、Bool 条件を `bif` に
lowering する（shift の量だけは `toNat` を使う）。全 12 generic モデル
（`examples/*/gen`・dogfood corpus 等）を再生成し、独立 Python evaluator /
crosscheck / Lean `#eval` probe の一致を確認している。旧 partial 証跡は
`PARTIAL_SUPERSEDED_BY_FULL`、旧 full attempt 記録は `SUPERSEDED_BY_FULL` として
履歴を保持する。

完全証明は `lean/RTLLink/Spec/Gen/PrimFifoSyncEquiv.lean`（standalone copy:
`examples/prim_fifo_sync/evidence/lean/PrimFifoSyncFull.lean`）にあり、
`primfifo_init_eq` / `primfifo_step_eq` / `primfifo_out_eq` を 21-bit 全状態
（storage 2×8-bit, wptr/rptr 2-bit, under_rst 1-bit）と全入力について量化して
カーネル型チェックする。53-cell 画像に残る冗長な `$ge`/`$lt` cell を
kernel-checked helper lemma で定数化すると両モデルは `simp` で等式まで還元され、
`bv_decide` の生成 axiom すら不要になる。実測 `#print axioms` は
`primfifo_init_eq` が `[propext]`、`step_eq`/`out_eq` が
`[propext, Classical.choice, Quot.sound]`（whitelist 内、新規 axiom /
native_decide / sorry / hand-written axiom なし）。実測 wall time は
全 3 定理で約 2.8 s（Lean 4.36.0）。証跡は
`examples/prim_fifo_sync/evidence/lean/independent.json`
（`proof_kind: "independent-image"`）で、`contract.json` の
`signoff.lean_equivalence_required` / `lean_equivalence_independent_image_required`
を `true` にした。legacy adapted-netlist design.toml の pin と両未改変画像の
first-image pin を明示的に分離するため、contract は
`lean_equivalence_first_image`（path/sha256/module）を宣言し、verify は
この pin と evidence 2 画像・Lean bytes・定理宣言を再計算する。
`check → signoff --gate --lean-equiv → verify-signoff` は PASS し、改ざんは
`config:lean_equivalence_*` で拒否される。CI には `lean-proof` job を追加し、
m0 / sign-off verify (stage 2, no Lean) は green を維持する。

non-claim は維持する: 2 画像の独立性は **flow-level**（異なる Yosys リリースと
slang.so build）で frontend 独立ではない。Yosys/slang/JSON/emitter/Lean kernel
は trusted base。`Pass=1`、`Secure=1`、`clr_i=1`、X/Z、合成 timing、assertion
macro は対象外。adapted netlist の `primFifo_one_step` 定理と patch/vbits shim
は別の legacy 主張として残るが、新 independent-image 証跡は未改変 2 画像の
emitted model 間の境界等価性のみを主張する。

### `prim_arbiter_ppc` の 2 画像 independent-image 卒業（issue #156 Task 4）

`prim_arbiter_ppc` は issue #156 Task 4 で、未改変 upstream RTL
（OpenTitan commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`、`N=4`,
`EnDataPort=0`, `DW=32` default）の 2 画像と full カーネル証明へ移行した。
patch / shim は使わず、`prim_arbiter_ppc.sv`（`19ab16fc…9f802`）、
`prim_leading_one_ppc.sv`（`5fd9c8bc…06c9`）、`prim_util_pkg.sv`
（`6c351089…19d1`）、未改変 assert/flop macro をそのまま読む。再利用 script は
`scripts/build-prim-arbiter-ppc-two-images.sh`（tool / RTL / image SHA を pin、
evidence logs は `examples/prim_arbiter_ppc/evidence/independent/`）。

| | image B | image A |
| --- | --- | --- |
| path | `data/prim_arbiter_ppc_slang_unmodified.json` | `data/prim_arbiter_ppc_indep_unmodified.json` |
| sha256 | `28ad1eb43dd504980e3bf4d5e12c1f1f14a8d4dbbe901891719df80be4a89ab6` | `11c9c5fc01439be5b5663582f00948852c7265ecf513af6c2ef61d770f2deb02` |
| flow | Yosys 0.48+80 + slang.so `read_slang` | Yosys 0.71+164 + slang.so `read_slang` + `setundef -zero` + rename |
| module | `prim_arbiter_ppc` | `prim_arbiter_ppc_indep` |
| cells | 19 | 19 |

`design.slang.toml` / `design.independent.toml` は additive な generic emitter
config で、`gen/PrimArbiterPpcSlang.lean` / `gen/PrimArbiterPpcIndep.lean`
を生成する（両方とも `gen --check` / `check --no-write --no-report` /
独立 Python crosscheck / Lean `#eval` probe PASS）。証明は
`lean/RTLLink/Spec/Gen/PrimArbiterPpcEquiv.lean`（byte-identical standalone
copy: `examples/prim_arbiter_ppc/evidence/lean/PrimArbiterPpcEquiv.lean`、
assembly script `scripts/build-prim-arbiter-ppc-equiv-proof.py --check`）:
`primarbiterppc_init_eq` / `primarbiterppc_step_eq` / `primarbiterppc_out_eq`
を全 4-bit mask 状態・全入力（128-bit `data_i` を含む）についてカーネル
証明する。補助 lemma は 1-bit `bit1_eq_zero_or_one` と `pad_cond_bit1` のみ。
実測 `#print axioms` は init が `[propext]`、step/out が
`[propext, Classical.choice, Quot.sound]`（whitelist 内、`bv_decide` /
`native_decide` / `sorry` / hand-written axiom なし、Lean 4.36.0 wall 約
2.6 s）。証跡は `examples/prim_arbiter_ppc/evidence/lean/independent.json`
（`proof_kind: "independent-image"`）、contract は
`lean_equivalence_required` / `lean_equivalence_independent_image_required`
を true にし、legacy adapted `design.toml` の 18-cell pin と未改変画像 B を
分離する `lean_equivalence_first_image` を宣言する。legacy の
`PrimArbiterPpcN4.lean` / `Spec.lean` / 18-cell JSON / frozen hashes は不変。
`check → signoff --gate --lean-equiv → verify-signoff` は PASS し、改ざんは
`config:lean_equivalence_*` で拒否される。CI は stage 1 / stage 2 に加え
`lean-proof` job で型チェック・axioms・standalone copy 一致を検証する。

non-claim: 2 画像の独立性は **flow-level**（Yosys 0.48/0.71 の `read_slang`
+ slang.so build 差）で frontend 独立ではない。Yosys / slang / JSON / generic
emitter / Lean kernel は trusted base。対象は `N=4`/`EnDataPort=0`/`DW=32` の
emitted model の `init`/`step`/`out` 境界のみで、他パラメータ、X/Z、timing、
assertion macro 意味論、legacy adapted-netlist の `primArbiterPpc_first` は
別扱い/対象外である。

### `prim_arbiter_wide` の 2 画像 independent-image 卒業（issue #156 Task 4）

`prim_arbiter_wide` は issue #156 Task 4 で、未改変 upstream RTL
（OpenTitan commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`、`N=4`,
`EnDataPort=1`, `DW=8`）の 2 画像と full カーネル証明へ移行した。
patch / shim は使わず、`prim_arbiter_ppc.sv`（`19ab16fc…9f802`）、
`prim_leading_one_ppc.sv`（`5fd9c8bc…06c9`）、`prim_util_pkg.sv`
（`6c351089…19d1`）、未改変 assert/flop macro をそのまま読む。再現 script は
`scripts/build-prim-arbiter-wide-two-images.sh`（tool / RTL / image SHA を pin、
evidence logs は `examples/prim_arbiter_wide/evidence/independent/`）。

| | image B | image A |
| --- | --- | --- |
| path | `data/prim_arbiter_wide_slang_unmodified.json` | `data/prim_arbiter_wide_indep_unmodified.json` |
| sha256 | `497726d018a655ec8adaf1b8e8364dd8a159418571a1161e1529a4b79a94b7ec` | `7e21df6fe1ffc8c8133351888eae5ec473c725f5148f51655762444c8869b12c` |
| flow | Yosys 0.48+80 + slang.so `read_slang` + rename | Yosys 0.71+164 + slang.so `read_slang` + `setundef -zero` + rename |
| module | `prim_arbiter_wide_slang` | `prim_arbiter_wide_indep` |
| cells | 23 | 23 |

`design.slang.toml` / `design.independent.toml` は additive な generic emitter
config で、`gen/PrimArbiterWideSlang.lean` / `gen/PrimArbiterWideIndep.lean`
を生成する（両方とも `gen --check` / `check --no-write --no-report` /
独立 Python crosscheck / Lean `#eval` probe PASS）。証明は
`lean/RTLLink/Spec/Gen/PrimArbiterWideEquiv.lean`（byte-identical standalone
copy: `examples/prim_arbiter_wide/evidence/lean/PrimArbiterWideEquiv.lean`、
assembly script `scripts/build-prim-arbiter-wide-equiv-proof.py --check`）:
`primarbiterwide_init_eq` / `primarbiterwide_step_eq` / `primarbiterwide_out_eq`
を全 4-bit mask 状態・全入力（32-bit `data_i` と 8-bit `data_o` datapath を
含む）についてカーネル証明する。補助 lemma は 1-bit `pad_cond_bit1` のみ。
実測 `#print axioms` は init が `[propext]`、step/out が
`[propext, Classical.choice, Quot.sound]`（whitelist 内、`bv_decide` /
`native_decide` / `sorry` / hand-written axiom なし、Lean 4.36.0 wall 約
3.35 s）。証跡は `examples/prim_arbiter_wide/evidence/lean/independent.json`
（`proof_kind: "independent-image"`）、contract は
`lean_equivalence_required` / `lean_equivalence_independent_image_required`
を true にし、legacy adapted `design.toml` の 22/26-cell pin と未改変画像 B を
分離する `lean_equivalence_first_image` を宣言する。legacy の `design.toml` /
`PrimArbiterPpcN4Edp1Dw8.lean` / `Spec.lean` / 22/26-cell JSON / frozen hashes
は不変。`check → signoff --gate --lean-equiv → verify-signoff` は PASS し、
改ざんは `config:lean_equivalence_*` で拒否される。CI は stage 1 / stage 2
に加え `lean-proof` job で型チェック・axioms・standalone copy 一致を検証する。

non-claim: 2 画像の独立性は **flow-level**（Yosys 0.48/0.71 の `read_slang`
+ slang.so build 差）で frontend 独立ではない。Yosys / slang / JSON / generic
emitter / Lean kernel は trusted base。対象は `N=4`/`EnDataPort=1`/`DW=8` の
emitted model の `init`/`step`/`out` 境界のみで、他パラメータ、X/Z、timing、
assertion macro 意味論、legacy adapted-netlist の `primArbiterPpcData_eq` は
別扱い/対象外である。

### 第 2 frontend 経路画像（issue #156 Task 1、画像生成・check まで）

issue #156 Task 1 は、**slang とは別系譜の SystemVerilog frontend** で未改変
`prim_fifo_sync` RTL からネットリスト画像を生成する経路を実測・追加した
（既存の 2 画像・contract・frozen hashes・sign-off 証跡・version は不変の
additive 追加）。

| 項目 | 実測値 |
| --- | --- |
| path | `examples/prim_fifo_sync/data/prim_fifo_sync_sv2v_unmodified.json` |
| sha256 | `ba518a83a4f702f3b04da8ad329418b1597086362ff489497b2f2826aadb4497` |
| module | `prim_fifo_sync_sv2v` |
| cells | 49（`$add 5, $adff 3, $and 7, $dff 1, $eq 3, $mul 2, $mux 11, $neg 2, $not 9, $or 1, $shift 2, $shiftx 1, $sub 2`） |
| frontend | `sv2v v0.0.13`（Haskell SV→Verilog-2005）+ Yosys 0.71 built-in `read_verilog` |
| tool pins | sv2v zip `552799a1…1ff8` / binary `b80a8ac6…b635`; Yosys 0.71+164 (9e75a4385) binary `7c3e3396…8d6`（oss-cad-suite 2026-12-01 tarball `0c8a46ef…bb93`） |
| reproduce | `scripts/build-prim-fifo-sync-sv2v-image.sh`、evidence `examples/prim_fifo_sync/evidence/sv2v/`（コマンド・バージョン・RTL SHA・ログ） |
| config / model | `examples/prim_fifo_sync/design.sv2v.toml` / `examples/prim_fifo_sync/gen/PrimFifoSyncSv2v.lean` |

`scripts/build-prim-fifo-sync-sv2v-image.sh` は未改変の upstream 3 RTL
（`prim_fifo_sync.sv` / `prim_fifo_sync_cnt.sv` / `prim_util_pkg.sv`、SHA-256 を
script と evidence に pin）を repo root 相対パスで `sv2v` に渡し、変換出力を
gitignored な `examples/prim_fifo_sync/build/sv2v/` に生成してから Yosys 0.71
`read_verilog -sv` → `chparam` → `hierarchy` → `proc` → `opt_clean` →
`flatten` → `setundef -zero` → `opt_clean` → `delete t:$scopeinfo` →
`opt_clean` → `rename prim_fifo_sync prim_fifo_sync_sv2v` → `write_json` を
実行する。`prim_util_pkg.sv` の upstream `return result;` function と 2-D
storage array は一切 patch / `vbits` shim / 手動書き換えせず、`sv2v` が
Verilog-2005 へ変換する。build 時のみ、未選択の `if (Secure)` 分岐の名前解決の
ため同一 OpenTitan pinned commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` の
未改変 `prim_count_pkg.sv`（sha256 `8e465ed2…18df`）を build ディレクトリへ
取得して渡す（`Secure=0` 展開後のネットリストには寄与しない）。

検証結果: `rtllink gen examples/prim_fifo_sync/design.sv2v.toml --check` PASS
（49 cells / 531 emitter checks）、`rtllink check examples/prim_fifo_sync/design.sv2v.toml
--no-write --no-report` PASS（inventory/gen/crosscheck; audit/xcheck は
`enabled = false` で SKIP）、`rtllink crosscheck ... --json` は
`crosscheck/generic` の独立 Python 評価器 2 vectors + Lean `#eval` probe
2 runs で PASS。`tests/test_issue156.py` が tool/RTL/image pin、再現 script、
生成モデルと既存 frozen 画像・version の不変性を検証する。

誠実な non-claim / Task 2 との切り分け: 本 Task 1 自体は **画像生成と
check/crosscheck まで**であり、Task 1 時点では新画像由来の
`PrimFifoSyncSv2v` モデルと既存 slang 由来モデル（`PrimFifoSync` /
`PrimFifoSyncIndep`）のカーネル等価証明は未実施だった。Task 2（下記）で
`step`/`out` の全 21-bit カーネル等価を追加したが、生の `init` 等式は
emitter の `$adff`/`$aldff` 差で成立しないため未達として明記している。
`sv2v`・Yosys・slang・JSON・generic emitter・Lean kernel は依然 trusted base で、
変換器自体の正しさや RTL の機能正しさは主張しない。対象は同じ 1 パラメータ
構成のみで、`Pass=1` / `Secure=1` / `clr_i=1` / X/Z / timing / 他パラメータ /
SVA は非対象。CIRCT `circt-verilog` は `sv2v` 経路の実測成功により不採用
（実測・比較は未実施）。

### 第 2 frontend と slang frontend の Lean モデル等価（issue #156 Task 2）

issue #156 Task 2 では、新画像 C（`PrimFifoSyncSv2v`, 49 cells）と既存 slang
画像 A（`PrimFifoSyncIndep`, 47 cells）/ B（`PrimFifoSync`, 53 cells）の
emitted generic Lean モデル間を、`lean/RTLLink/Spec/Gen/PrimFifoSyncFrontendEquiv.lean`
（standalone copy: `examples/prim_fifo_sync/evidence/lean/PrimFifoSyncFrontendEquiv.lean`、
byte-identical、assembly script `scripts/build-prim-fifo-sync-frontend-proof.py --check`）
でカーネル型チェックした。

| 項目 | 内容 |
| --- | --- |
| 公開定理（C↔A） | `primfifo_sv2v_vs_indep_step_eq` / `primfifo_sv2v_vs_indep_out_eq`（全 21-bit 状態・全入力） |
| 公開定理（C↔B） | `primfifo_sv2v_vs_slang_step_eq` / `primfifo_sv2v_vs_slang_out_eq`（全 21-bit 状態・全入力） |
| 状態写像 | 16-bit `storage` を slang 側の `storage_0 = extractLsb' 0 8` / `storage_1 = extractLsb' 8 8` に写す双射 (`toA_ofA`/`ofA_toA`/`toB_ofB`/`ofB_toB`) |
| 初期状態（正直な差分） | `PrimFifoSyncSv2v.init.under_rst = 1#1`（`$adff ARST_VALUE=1` を emitter が init に採用）に対し slang 2 モデルは `0#1`（`$aldff`）。**生の init 等式は偽**なので証明せず、`primfifo_sv2v_vs_indep_init_reset_eq` / `primfifo_sv2v_vs_slang_init_reset_eq`（reset-state init 等式）、`*_init_under_rst_diff`（1 vs 0 の差分）、`*_init_not_eq`（非等式証拠）を公開 |
| 戦略 | 2-bit pointer の 4×4=16 case 分解 + `simp` + カーネル検証済み BitVec/連接/shift/ite helper lemma。`bv_decide` / `native_decide` / `sorry` / 手書き axiom なし |
| 実測 `#print axioms` | step/out 4 定理は `[propext, Classical.choice, Quot.sound]`、init reset 等式は `[propext]`、差分/非等式は axiom なし（whitelist 内）。Lean 4.36.0、wall 約 3.9 s |
| 証跡 | `examples/prim_fifo_sync/evidence/lean/frontend_equivalence.json`（kind `rtllink.frontend-equivalence`、3 画像 SHA・frontend・cells、定理一覧、model pair、axioms_observed、whitelist、init_finding、non_claims、measurement） |
| signoff 統合 | additive な `signoff --frontend-equiv PATH` が manifest `body.evidence.frontend_equivalence` と `TCB-FRONTEND-EQUIV` を射影。verify は evidence/Lean/3 画像 bytes と定理宣言・axiom whitelist を再計算し改ざんを `config:frontend_equivalence_*`（exit 2）で拒否。既存 `--lean-equiv` / #145 required gate は不変（`--frontend-equiv` なしでも従来どおり PASS）、CI の `m0` signoff と `signoff-verify` は新 evidence を添付して常時検証 |

non-claim は維持する: 本証明は **3 画像の emitted Lean モデル間**の `step`/`out`
境界等価性（および reset-state init 等式/差分）のみで、`sv2v`・Yosys・slang・
JSON シリアライズ・generic emitter・Lean kernel は trusted base のまま。
JSON↔Lean の 1-step 等価性検証や emitter コアの Lean 移植は未実施
（Task 2 の中長期項目）。他の example・他パラメータ・`Pass=1`/`Secure=1`/
X/Z/timing/SVA・adapted patch/vbits shim の `primFifo_one_step` は対象外。
なお、本 Task 2 の `step`/`out` 等価定理（および #145 の 2 画像等価定理）は
`Input` に含まれる `clr_i` を含む全入力を量化しており、`clr_i=1` の具体的な
次状態は Task 3 の別定理で明示した（下記）。TCB が解消したとは主張せず、
単一 frontend/lowering の誤解釈リスクを低減した追加証跡として記載する。
version は v0.5.8 のまま、既存 frozen digest・`independent.json`・既存
signoff required gate は不変（additive 追加のみ）。

### `clr_i=1` の別定理（issue #156 Task 3）

`clr_i=1` を「除外」ではなく別定理として明示するため、
`lean/RTLLink/Spec/Gen/PrimFifoSyncClr.lean`（standalone copy:
`examples/prim_fifo_sync/evidence/lean/PrimFifoSyncClr.lean`、byte-identical、
assembly script `scripts/build-prim-fifo-sync-clr-proof.py --check`）で、未改変
3 画像の emitted generic モデル（`PrimFifoSync` 53 cells / `PrimFifoSyncIndep`
47 cells / `PrimFifoSyncSv2v` 49 cells）の `clr_i=1` 1-step 挙動を全 21-bit
状態・全入力でカーネル証明した。仮定は `i.clr_i = 1#1` のみで invariant は
不要、`rst_ni` は両方の値を含む。

RTL (`prim_fifo_sync.sv` / `prim_fifo_sync_cnt.sv`) と生成モデルの式から実測
した意味論は次のとおり:
- `clr_i=1` で次サイクルの `wptr` / `rptr` はともに `0#2`（`rst_ni=0` でも 0）。
- **storage はクリアされない**: 次 storage は `clr_i := 0#1` の step の storage
  と等しい。同サイクルで push 条件が成立すれば旧 write pointer 位置に
  `wdata_i` が書かれる。
- 次 `under_rst` は `clr_i` に依存せず `if rst_ni = 1#1 then 0#1 else 1#1`。
- `out` は `clr_i` を参照せず `out s i = out s {i with clr_i := 0#1}`。

| 項目 | 内容 |
| --- | --- |
| 公開定理（主） | `primfifo_clr_step` / `primfifo_indep_clr_step` / `primfifo_sv2v_clr_step`。`i.clr_i = 1#1` のとき `step s i` が、`clr_i:=0` の step の storage、pointer `0#2`×2、`under_rst = (if rst_ni=1 then 0 else 1)` に等しいことを全状態・全入力で主張 |
| 公開定理（補助） | 各モデルの `*_clr_pointers`（両 pointer が `0#2`）、`*_clr_under_rst`、`*_clr_storage_eq`（storage 非クリア）、`*_clr_out_eq`（out の `clr_i` 非依存）。計 15 定理 |
| 戦略 | `step`/`out` 展開、`clr_i=1` 書換、1-bit `under_rst` helper lemma、`simp`。状態空間 case 分割なし。`bv_decide` / `native_decide` / `sorry` / 手書き axiom なし |
| 実測 `#print axioms` | 全 15 定理が `[propext, Classical.choice, Quot.sound]`（whitelist 内）。Lean 4.36.0、wall 約 2.2 s |
| 証跡 | `examples/prim_fifo_sync/evidence/lean/clr_condition.json`（kind `rtllink.clr-condition`、3 画像 SHA/model SHA、定理一覧、axioms_observed、whitelist、semantics、measurement、non_claims） |
| signoff 統合 | additive な `signoff --clr-condition PATH` が manifest `body.evidence.clr_condition` と `TCB-CLR-CONDITION` を射影。verify は evidence/Lean/3 画像/3 モデル bytes と全定理宣言・axiom whitelist を再計算し改ざんを `config:clr_condition_*`（exit 2）で拒否。既存 `--lean-equiv` / `--frontend-equiv` / required gate は不変（`--clr-condition` なしでも従来どおり PASS）、CI の `m0` signoff と `signoff-verify` は常時添付・検証 |
| contract | additive な `signoff.lean_equivalence_clr_*` pins（theorem/theorems/module/lean_sha256/3 画像+3 モデル pin、required は false）。既存 `frozen_hashes`・required gate・frontend pins・version v0.5.8 は不変 |

non-claim: 本定理は **3 画像の emitted Lean モデル**の `clr_i=1` 1-step 次状態
と out 非依存を精密に記述するだけであり、抽象 flush 仕様への接続や複数
サイクル flush 定理、storage がクリアされる主張は行わない。`sv2v`・Yosys・
slang・JSON・generic emitter・Lean kernel は trusted base のまま。他の
Depth/Width・`Pass=1`/`Secure=1`/`NeverClears=1`/X/Z/timing/SVA は引き続き
対象外で、「除外条件がすべて解消した」とは主張しない。adapted patch/vbits
shim の legacy `primFifo_one_step` は `PrimFifoD2` に `clr_i` がなく emitter
law P8 で 0 結線のため、contract の当該 `clr_i=1` 非目標記述はこの legacy 主張
のスコープに残す。

### #156 Task 4 後半: 機能仕様の接続定理（generic refinement + legacy→未改変 3 モデル）

| 項目 | 内容 |
| --- | --- |
| 証明モジュール | `lean/RTLLink/Spec/Gen/PrimFifoSyncSpecLink.lean`（standalone copy `examples/prim_fifo_sync/evidence/lean/PrimFifoSyncSpecLink.lean`、byte-identical、`scripts/build-prim-fifo-sync-spec-link-proof.py --check` で再生成一致） |
| 汎用層 | `RTLLink.Spec.SpecTransfer`: `System`、`Refinement`、`Refinement.run` / `property_transfer` / `invariant_transfer` / `eval_transfer`（いずれも axiom 非依存） |
| 写像 | `decodeX : X.GState → D2State`（wptr/rptr 直接、`underRst := (under_rst == 1#1)`、mem 0/1 = storage_0/1、sv2v は 16-bit storage の extract）、`mapInputX`（`wvalid_i == 1#1`/`wdata_i`/`rready_i == 1#1`）、`mapOutputX`（`rvalid_o == 1#1`/`some rdata_o`/`wready_o == 1#1`） |
| 公開定理（主） | 3 モデル B/A/C の `primfifo_one_step_transfer_X`（`toRtl (decodeX (X.step s i)) = rtlFifoStep 1 (toRtl (decodeX s)) (mapInputX i)`）と `primfifo_out_transfer_X`（`mapOutputX (X.out s i) = rtlFifoOut 1 (toRtl (decodeX s)) (mapInputX i)`） |
| 公開定理（補助） | `primfifo_spec_step_X` / `primfifo_spec_out_X` / `primfifo_spec_inv_step_X` / `primfifo_spec_init_X` / `primfifo_spec_run_X` / `primfifo_spec_eval_X`、generic を使う `primfifo_refinement_X`、mirror 側 `d2_inv_post` / `d2_inv_step` / `d2_one_step` / `d2_out` / `d2Run_inv`（計 32 定理） |
| 仮定 | 1-step 接続は `clr_i = 0#1`、`rst_ni = 1#1`、到達可能不変条件 `syncInvX s := primFifoInv (decodeX s)`（`underRst = false` かつ `wptr = rptr / rptr+1 / rptr+2`）。slang A/B の raw init は legacy `gPost` に一致し、sv2v C は reset-deasserted 1 サイクル warm-up 後に一致（`primfifo_spec_init_C`） |
| 実測 `#print axioms` | 32 定理中 31 定理が `[propext, Classical.choice, Quot.sound]`、`d2_inv_post` は `[propext, Quot.sound]`、generic 4 定理は axiom 非依存（すべて whitelist 内）。`bv_decide` / `native_decide` / `sorry` / 手書き axiom なし。Lean 4.36.0、wall 約 15.6 s |
| 証跡 | `examples/prim_fifo_sync/evidence/lean/spec_connection.json`（kind `rtllink.spec-connection`、3 画像+3 モデル SHA、legacy D2/link SHA、32 定理+generic 4 定理、axioms_observed、assumptions、mapping、non_claims、measurement） |
| signoff 統合 | additive な `signoff --spec-connection PATH` が manifest `body.evidence.spec_connection` と `TCB-SPEC-CONNECTION` を射影。verify は evidence/Lean/3 画像/3 モデル/legacy 2 ファイル bytes と具体 32 定理の宣言・`axioms_observed` 全件（generic 4 定理含む）・axiom whitelist を再計算し改ざんを `config:spec_connection_*`（exit 2）で拒否。既存 `--lean-equiv` / `--frontend-equiv` / `--clr-condition` / required gate は不変（`--spec-connection` なしでも従来どおり PASS）、CI の `m0` signoff と `signoff-verify` は常時添付・検証 |
| contract | additive な `signoff.lean_equivalence_spec_connection_*` pins（theorem/theorems/module/lean_sha256/3 画像+3 モデル pin/legacy pin、required は false）。既存 `frozen_hashes`・required gate・frontend/clr pins・version v0.5.8 は不変 |

non-claim: 本接続は **Depth=2 / Width=8 / Pass=0 / Secure=0 / NeverClears=0** の
3 emitted モデルと legacy `PrimFifoD2` 公式 mirror に対する、`clr_i=0`・
`rst_ni=1`・不変条件付き 1-step/run のみを対象とする。`clr_i=1` の転送、
reset 中の 1-step storage 等式（未改変モデルの write は reset で gate されない
が legacy は mem を保持する）、他パラメータ、X/Z、timing/SVA は非主張。
standalone は bare-`Std` のため legacy 公式（`Function.update` 相当の `upd`
を含む）を mirror として再証明し、`RTLLink.Spec.PrimFifoLink` を import する
Lean レベルの bridge は置かない（legacy ファイルは SHA-256 pin）。抽象
`fifoCircuit` trace は pinned legacy 定理への代入で移り、本ファイルで再証明
しない。Yosys/slang/sv2v/JSON/emitter/patch/shim/Lean kernel は trusted base
のまま。既存 #145/#158/#160 の証跡・必須 gate・frozen digest・v0.5.8 は不変で、
本証跡は additive（required=false）。

### #165 項目 2: 1-step / サイズ・回数帰納の再利用テンプレート（additive）

issue #165 項目 2（#156 項目 3 と連携）として、既存証明を書き換えずに
再利用できる Lean テンプレートを追加した。新規 axiom / `native_decide` /
`bv_decide` / `sorry` は使わず、既存の evidence / contract / frozen digest /
v0.5.8 / signoff gate は不変。

| 項目 | 内容 |
| --- | --- |
| テンプレート本体 | `lean/RTLLink/Spec/InductionTemplate.lean`（`import Std` のみ、bare `lean` で型チェック可、`lean/RTLLink.lean` に additive import） |
| 1-step → 任意長帰納 | `Transition` / `System` / `InvariantTemplate` / `Refinement`。`invariant_induction` と `invariant_induction_list` は init と step 保存から `∀ n` の無限入力ストリームと `∀ xs : List I` の有限列の不変条件を導く。`Refinement` は `init` / `step` / `out` の 3 義務を分離し、`Refinement.run` / `runList` / `eval_eq` / `evalList_eq` で trace と出力一致を導出する |
| サイズ・回数層（`Count`） | `boundedInc_eq_min`、`iterateBoundedInc_eq_min (hk : k ≤ cap) : iterateBoundedInc cap n k = min cap (k + n)`、`iterateBoundedInc_from_zero (hn : cap ≤ n)`、飽和 push/pop の `countStep_le (hk : k ≤ cap)`、比較 wrap の `wrapNext_eq_mod`、`iterateWrap_eq_mod (hN : 0 < N) (hp : p < N) : iterateWrap N n p = (p + n) % N` |
| 小さな具体例 | シンボリック容量の飽和カウンタ `saturatingCounter` で 1-step 保存 `saturatingCounter_step_bound` と `saturatingCounter_invariant` / `saturatingCounter_all_push(_saturates)` を分離 |
| 実モデル適用 | `lean/RTLLink/Spec/InductionApplications.lean` が既存 `Issue101CounterEquiv` の `init`/`step`/`out` 等式を読み込み、`counter_refinement : Refinement ...` を構成して `counter_run_refinement` / `counter_trace_refinement` / `counter_finite_trace_refinement` / `counter_eval_eq` を導出。既存ファイルの bytes / SHA pin は不変 |
| 仮定 | 帰納は `init` と `∀ s i, Inv s → Inv (step s i)` が必要。refinement は `init` / `step` / `out` の 3 条件と input/output map（`issue101_counter` では既存の field-wise bridge）が必要。`Count` は `k ≤ cap`（飽和加算）、`0 < N`・`p < N`（wrap と mod 等式）が前提で、前提を外すと等式は成立しない |
| 実測 `#print axioms` | テンプレート全 33 定理・適用例 5 定理をファイル内で `#print axioms`。generic 帰納/refinement は axiom 非依存、算術補題と適用例は `[propext, Quot.sound]` または `[propext, Classical.choice, Quot.sound]`（すべて whitelist 内）。`sorryAx` / `_native.bv_decide` なし。Lean 4.36.0、bare `lean` wall 約 0.9 s（テンプレート）、適用チェーン全体 約 3.2 s |
| CI / tests | `ci.yml` の `lean-proof` に bare `lean` テンプレート型チェック + `#print axioms` whitelist 検査 + 一時 `olean` ディレクトリでの `issue101_counter` 適用チェーン型チェックを追加。`tests/test_issue165_induction.py` が定理名・禁止構文・CI wiring・非改変・決定性（同出力）を検証 |

使い方: 対象ブロックについて (1) `System` / `Transition` を生成モデルまたは仕様の `init`/`step`/`out` から定義し、(2) 1-step の不変条件保存または `Refinement` の `init`/`step`/`out` を別々に証明し、(3) `invariant_induction*` / `Refinement.run*` / `eval_eq` に渡して任意長・有限列の性質を導く。サイズや回数に依存する部分は `Count` の Nat 帰納補題（または同じ形の独自補題）へ分離し、BitVec 幅・`$clog2`・wrap との接続は別義務として扱う。

non-claim: 本テンプレートは証明パターンの整備であり、既存の
`Depth=2 / Width=8` の `PrimFifoSync` / `PrimFifoD2` 証明を自動的に
パラメータ化・再証明するものではない。他パラメータ
（`Pass=1` / `Secure=1` / `NeverClears=1` 等）、symbolic Depth/Width、
`clr_i=1` の一般化、X/Z、timing、SVA trace 帰納は非主張。`issue101_counter`
適用は既存のカーネル等価性結果を帰納テンプレート経由で再導出するだけで、
新規の等価性主張ではない。`Count` 補題は Nat レベルの抽象算術であり、
ハードウェアのビット幅や演算子意味論への接続は未実施。RTL/JSON/emitter/
Yosys/slang/Lean kernel は trusted base のまま。

### 証跡ファイル（`--lean-equiv RESULT_JSON`）

repo 内の JSON ファイルを `signoff --lean-equiv PATH` で添付する（SVA と同様に
 verify が読み直せることが条件）。

```jsonc
{
  "schema_version": 1,
  "kind": "rtllink.lean-equivalence",
  "design": "prim_fifo_sync", "top": "prim_fifo_sync", // cfg と照合
  "theorem": "genA_step_eq_genB_step",                 // Lean 内の theorem/lemma
  "module": "RTLLink.Spec.Gen.LeanEquivFixture",       // lean/<module>.lean
  "lean_sha256": "<Lean ファイル bytes の SHA-256>",
  "images": [                                          // 使用した 2 画像
    {"path": "examples/.../data/....json", "sha256": "<64 hex>"},
    {"path": "examples/.../data/....json", "sha256": "<64 hex>"}
  ],
  "proof_kind": "fixture | independent-image",
  "kernel_checked": true,                              // lake build の attestation
  "non_claims": ["fixture: ..."]
}
```

`images[0].sha256` は `design.toml` の pin と照合する（別設計の証拠は拒否）。
`proof_kind: "independent-image"` のときだけ 2 つの sha256 が異なることを要求し、
fixture では同一 sha を許容する（「別画像」と偽らない）。

### manifest の証跡形式

`body.evidence.lean_equivalence` に次を記録し、`digest = sha256(canonical(body))`
に含める（`coverage.sva.evidence` と同じ自己ハッシュ方式）。

```jsonc
{
  "required": false,                 // gates.lean_equivalence_required の写し
  "status": "KERNEL_TYPECHECKED",    // kernel_checked=false なら UNVERIFIED
  "theorem": "...", "module": "...",
  "path": "lean/RTLLink/Spec/Gen/LeanEquivFixture.lean",
  "lean_sha256": "...",
  "images": [{"path": "...", "sha256": "..."}, {"path": "...", "sha256": "..."}],
  "proof_kind": "fixture",
  "non_claims": [...],
  "tcb_ids": ["TCB-YOSYS-JSON", "TCB-PATCH-SHIM",
              "TCB-EMITTER-P1-P9", "TCB-KERNEL"],
  "bundle": {"path": "<repo 相対>", "sha256": "<結果 JSON の bytes>"},
  "sha256": "sha256(canonical(上記 payload))"
}
```

`body.tcb` には証跡を添付したときだけ `TCB-LEAN-EQUIV` を 1 件追加し、
Yosys 0.71 の JSON 化・patch・shim・emitter P1–P9（既存 TCB の 4 項目を
`registered` に列挙）と Lean kernel を変換器 TCB として明示する。
証跡を付けない manifest の `body.tcb` / `body.evidence` / `gates` / `digest` は
従来どおりで、#47 / #51 / #53 / #57 / #59 の束込み・判定は不変。

### contract 宣言と gate 契約

`contract.signoff` に次のキーを宣言できる（**未宣言なら既定 false / 非 gating**）。
`project_gates()` は宣言されたキーだけを出すので旧 contract の `gates` は不変。

| キー | 意味 |
|---|---|
| `lean_equivalence_required: true` | 証跡を gate 入力に昇格（既定 false） |
| `lean_equivalence_theorem` / `lean_equivalence_module` | 証跡の定理名・モジュール名を束ねる（任意） |
| `lean_equivalence_independent_image_required: true` | `independent-image` のみ受け付け、fixture を拒否（既定 false） |
| `lean_equivalence_first_image: {path, sha256, module}` | `independent-image` の first image を sibling config の pin として明示的に束縛する任意キー（issue #145 の未改変 2 画像用。未宣言時は従来どおり `design.toml` の pin と照合） |

`lean_equivalence_required == true` のとき:

| 状態 | 結果 / exit | reason |
|---|---|---|
| 証明あり（`KERNEL_TYPECHECKED`） | PASS / `0` | fixture なら `lean_equivalence_fixture` を note として常に表示 |
| `kernel_checked: false` | UNRESOLVED / `3` | `lean_equivalence_unverified` |
| 証跡欠落 | FAIL / `1` | `lean_equivalence_missing` |
| fixture なのに `independent_image_required` | FAIL / `1` | `lean_equivalence_independent_image_missing` |
| 自己ハッシュ / tcb / required 不整合 | FAIL / `2` | `config:lean_equivalence_*` |
| Lean ファイル改変・定理不在・画像改変 | FAIL / `2` | `config:lean_equivalence_sha256_mismatch` / `..._theorem_missing` / `..._image_mismatch` |

`required == false` のとき証跡は additive で判定に影響しないが、形式と
自己ハッシュ・由来は常に検証する。fixture は判定を落とさないが note で可視化する。

`verify-signoff` は Lean を再実行しない（signoff-v1 契約）。代わりに sibling
checkout から証跡 JSON の bytes、Lean ファイルの bytes、Lean ソース内の定理
宣言（コメントは除外）、両画像の bytes を読み直し、全フィールドを再射影して
照合する。digest を再計算した偽造も再射影で拒否する。

## 大規模ブロック向け bv_decide 証明戦略（issue #63 / Phase C）

### 戦略と限界（先に読むこと）

`docs/benchmark_scale.md` の N=128 / 1912 cells は参考計測であり、projected
checks `3.9e41` は従来 gate 外だった。本実装はその空間を直接全列挙せず、
次の 3 段で固定幅の証明義務に分割する。

1. **control/data 分離**: `cones.Cone.control_atoms` / `data_atoms`（`emit_lean.split_atoms`
   の分類をそのまま利用）で、制御観測とデータ観測を別の義務にする。
2. **copy 分割**: `cones.bv_decide_plan(cones, copies=N)` が各 cone の atom を
   `copies` 個のグループに分割する。各グループの `atom_width` は元より小さく、
   `2 ** atom_width` の全列挙の代わりに 1 つの `bv_decide` 義務を置く。
3. **cone ごとの bv_decide**: 各 (cone, role, copy) を 1 本の定理にして
   `bv_decide`（SAT + LRAT、kernel-checked）で閉じる。証明は各コーンの
   boundary のみを主張し、Yosys / patch / shim / emitter の正しさは主張しない。

CI が添付する証明は `tests/fixtures/bvdecide/ScaleProofFixture.lean` の
**N=4 / DW=2 の小規模 fixture** だけである。fixture を添付した manifest は必ず
`proof_kind: "fixture"` と assessment の note `bv_decide_fixture` を残し、
large-scale 証明を主張しない。**実 large-scale の opt-in 証跡を作るには下記の
`scripts/bvdecide_large.py` を使う**（`proof_kind: "scale-opt-in"`、
note `bv_decide_scale_opt_in`）。`scripts/bench_scale.py --measure` は引き続き
ゲート外の参考計測で、signoff gate / `check` / `audit` からは呼ばない。

### opt-in の実証跡スクリプト（issue #130 段階 5）

`scripts/bvdecide_large.py` は **fixture ではなく指定した実 netlist / 生成 Lean
モデルに対する証跡** を作る。戦略デモの N=4 fixture とは由来が異なる。指定した
placed netlist（Yosys 風 JSON）または生成 Lean モデルから control/data 分離・copy
分割・cone ごとの `bv_decide` 義務を導き、**主定理名 / 全義務定理名 / Lean bytes
の SHA-256 / `#print axioms` 由来の生成 axiom 名 / 戦略フラグ / セル数 / 実実行時間**
を `rtllink.bv-decide-proof` の JSON に記録する。`verify-signoff` は Lean を
再実行せず、この JSON が指す Lean / attestation / 証跡自身の bytes と定理宣言を
読み直して再射影する（#63 の契約をそのまま利用）。

**既定は dry-run / 小規模**で Lean を起動しない。このとき attestation の axiom 名は
ツールチェーン規約による「期待値」と明示され、`kernel_checked: false` となる
（required gate では UNRESOLVED / exit 3 のまま、PASS を偽らない）。実規模は明示
オプションで手動実行する。CI には載せない（SAT + LRAT 証明書生成は N=128 /
1912 cells で CPU 時間・メモリがホスト依存になり、flaky な TIMEOUT/OOM が gate を
汚すため）。CI は軽量 fixture のみを添付する。

```bash
# 1) dry-run（小規模・既定）: Lean を起動せず証跡スケルトンを確認
python3 scripts/bvdecide_large.py --n 8 --out evidence/bvdecide/scale

# 2) 実 large-scale の opt-in（手動・CI 外）: placed netlist に対して証明を試す
python3 scripts/bvdecide_large.py \
  --placed-netlist path/to/placed.json --n 128 --copies 2 \
  --design <design> --top <top> --execute \
  --out evidence/bvdecide/large
# --execute は lake env lean を 1 回だけ走らせ、#print axioms の実記録を
# axioms.txt に残し、wall_s を計測する。生成 Lean / attestation / 証跡 JSON は
# --out 配下に書かれる（repo 相対・通常ファイルであること。#63 の制約）。
# --profile は Lean の profiler を付け、--timing-control は計測専用の 2 変種で
# elaboration / SAT / LRAT を切り分ける（issue #136、CI 外のみ）。

# 3) 生成した 3 ファイルをコミットしてから gate に載せる
git add evidence/bvdecide/large && git commit -m 'bv_decide large-scale opt-in evidence'
./rtllink signoff <design.toml> --bv-decide-proof \
  evidence/bvdecide/large/bvdecide_large.json --gate
./rtllink verify-signoff <design dir>/signoff.json
```

contract に `signoff.bv_decide_required: true`（＋必要なら `bv_decide_theorem` /
`bv_decide_theorems` / `bv_decide_module` / `bv_decide_axioms`）を宣言すると
gate 入力に昇格する。`--fixture` は CI / テスト用のショートカットで、同梱 fixture
をそのまま束ね `proof_kind: "fixture"` を維持する（実規模の主張ではない）。

**Python サンプリング crosscheck は「advisory / 補助証拠」** である。証跡の
`crosscheck.role` は `"advisory"` 固定で、manifest には note
`bv_decide_crosscheck_advisory`、human 出力には `crosscheck=advisory (補助証拠)`
を表示する。網羅性の根拠は Lean 証明に一本化し、サンプリングの一致は証明に
昇格させない。

### 証跡ファイル（`--bv-decide-proof RESULT_JSON`）

repo 内の JSON を `signoff --bv-decide-proof PATH` で添付する（SVA / #62 と
同様に verify が読み直せることが条件）。生成 axiom 名はツールチェーン依存で、
v4.36.0 では `<theorem>._native.bv_decide.ax_1_6`、古い環境では
`_native.bv_decide.ax_1_5` のような名前になる。`axiom_attestation` は
`#print axioms` の記録を別ファイルで保持し、verify が名前の存在と
`sorryAx` 不在を照合する。

```jsonc
{
  "schema_version": 1,
  "kind": "rtllink.bv-decide-proof",
  "design": "prim_fifo_sync", "top": "prim_fifo_sync",     // cfg と照合
  "theorem": "bvdecide_mask_next_control_copy0",            // 主定理
  "theorems": [                                            // 各 cone/copy の定理
    {"name": "bvdecide_mask_next_control_copy0", "cone": "mask_next",
     "role": "control", "copy": 0, "atom_width": 2}
  ],
  "module": "RTLLink.Spec.Gen.BvDecideScaleFixture",
  "path": "tests/fixtures/bvdecide/ScaleProofFixture.lean", // repo 相対
  "lean_sha256": "<Lean bytes の SHA-256>",
  "axioms": ["bvdecide_mask_next_control_copy0._native.bv_decide.ax_1_6"],
  "axiom_attestation": {"path": "tests/fixtures/bvdecide/axioms.txt",
                        "sha256": "<#print axioms 記録の SHA-256>"},
  "strategy": {"control_data_split": true, "copy_split": true,
               "cone_bv_decide": true, "backend": "bv_decide",
               "certificate": "SAT+LRAT"},
  "scale": {"n": 4, "dw": 2, "cones": 2, "copies": 2},
  "crosscheck": {"kind": "python-sampling", "role": "advisory",
                 "label": "advisory / 補助証拠 (Python sampling; not exhaustiveness)",
                 "vectors": 32},
  "proof_kind": "fixture",                                  // fixture | scale-opt-in
  "kernel_checked": true,                                   // lake build の attestation
  "non_claims": ["fixture: N=4/DW=2 ...", "..."]
}
```

`theorem` と `theorems[].name` はコメント除去後の Lean ソースに実在しなければ
ならず、generated axiom は attestation に記載された
`_native.bv_decide.ax_*` でなければならない。`sorryAx` / 手書き axiom /
`native_decide` は受け付けない。

### manifest の証跡形式

`body.evidence.bv_decide` に上記の束込み結果（+ `required` / `status` /
`tcb_ids` / `bundle` / `sha256`）を書き、`digest = sha256(canonical(body))` に
含める。`body.tcb` には証跡を添付したときだけ `TCB-BV-DECIDE` を 1 件追加し、
SAT + LRAT 証明書を変換器 TCB として明示する。証跡を付けない manifest の
`body.tcb` / `body.evidence` / `gates` / `digest` は従来どおりで、
#47 / #51 / #53 / #57 / #59 / #62 の束込み・判定は不変。

### contract 宣言と gate 契約

`contract.signoff` に宣言できる（**未宣言なら既定 false / 非 gating**）。
#62 と同じく宣言されたキーだけを `gates` に投影する。

| キー | 意味 |
|---|---|
| `bv_decide_required: true` | 証跡を gate 入力に昇格（既定 false） |
| `bv_decide_theorem` / `bv_decide_theorems` | 主定理名 / 全定理名の集合を束ねる（任意） |
| `bv_decide_module` | Lean モジュール名を束ねる（任意） |
| `bv_decide_axioms` | 期待する生成 axiom 名の集合を束ねる（任意） |

`bv_decide_required == true` のとき:

| 状態 | 結果 / exit | reason |
|---|---|---|
| `KERNEL_TYPECHECKED` + 戦略完全 + axiom 形式 OK + contract 束一致 | PASS / `0` | fixture / advisory は note として常に表示 |
| `kernel_checked: false` | UNRESOLVED / `3` | `bv_decide_unverified` |
| 証跡欠落 | FAIL / `1` | `bv_decide_missing` |
| 戦略フラグ不足 / 不正 axiom / TCB 欠落 | FAIL / `1` | `bv_decide_strategy_incomplete` / `bv_decide_axiom_not_allowed` / `bv_decide_tcb_missing` |
| 自己ハッシュ / contract 束 / required 不整合 | FAIL / `2` | `config:bv_decide_*` |
| Lean ファイル改変・定理不在・証跡/attestation 改変 | FAIL / `2` | `config:bv_decide_sha256_mismatch` / `..._theorem_missing` / `..._axiom_attestation_mismatch` |

`required == false` のとき証跡は additive だが、形式・自己ハッシュ・由来は
常に検証し、advisory note も常に表示する。

`verify-signoff` は Lean を再実行しない（signoff-v1 契約）。代わりに sibling
checkout から証跡 JSON / Lean / attestation の bytes と定理宣言を読み直し、
全フィールドを再射影して照合する。**axiom 名の実測は `#print axioms` の
attestation に依存し、verify は再計測しない**（fixture proof の
`kernel_checked` attestation と同じ信頼モデル）。ここで `kernel_checked: true` は
「証跡生成時に `lake build` が成功した」という attestation であり、verify が
各定理を再 typecheck したことを意味しない。また fixture の atom 分割は
`copies=2` のデモであり、実大規模ブロックに最適な分割数や SAT 実行時間を
主張しない（実ベンチは opt-in の参考記録）。この限界は将来の実大規模
証明では独立した証跡生成パイプラインの整備が必要であることを意味する。

## SVA と coverage の扱い（v1 + 外部証拠 #59）

- **SVA は v1 非対象**。`prim_assert.sv` / `.svh` は `source_pin.files` に
  pin されているが、contract は assertion macros を out of scope と明記し、
  arbiter の `-D SYNTHESIS / -D YOSYS / undefined` はバイト同一（assertion は
  改変済み netlist に残らない）。変換器を入れると新 TCB が増えるため行わない。
  証拠も waiver も無い manifest には `coverage.sva.status = OUT_OF_SCOPE` と
  理由を記録する。
- **SVA→Lean の直接変換は別途 #58（Phase C）で実装した**。ただし対象は下記
  の単一クロック / 2 値の**小さな fixture 部分集合**だけであり、実在 RTL の
  assertion を全部 Lean 化したわけではない（直接 lowering は実 RTL の証明ではない）。
  ここ（#59）では外部ツールの判定を **外部証明の hash-bound evidence** として
  束ね、実 RTL assertion を gate 入力にする。#58 の束とは独立に併用できる。

### 外部証拠ファイル（`--sva-evidence RESULT_JSON`）

同じ改変済み RTL と同じ `params` に SBY 等の SVA 対応ツールをかけ、
`evidence/sva/<tool>_<config>/` にログ / coverage DB と次の結果 JSON を置く。
結果 JSON は repo 内のコミット済みファイルでなければならない（exit 2）。

```jsonc
{
  "schema_version": 1,
  "kind": "rtllink.sva-evidence",
  "design": "prim_fifo_sync", "top": "...",     // cfg と照合し別設計は拒否
  "tool": "sby", "version": "...", "command": "...",
  "result": "PASS",                            // PASS|FAIL|UNKNOWN|TIMEOUT|ERROR
  "generated_at": "2026-12-08T00:00:00Z",      // ISO-8601、digest 対象
  "log": "sby.log",                            // 必須。この JSON の dir 相対
  "coverage": "coverage.dat"                   // 任意
}
```

`body.coverage.sva.evidence` に次を記録し、`digest = sha256(canonical(body))`
に含める（既存の `coverage.sva.external_evidence` は contract の verbatim
コピーとして不変）:

```jsonc
{
  "required": true,                       // gates.sva_evidence_required の写し
  "status": "PASS|FAIL|UNKNOWN|OUT_OF_SCOPE|MISSING",
  "result": "PASS|FAIL|UNKNOWN|TIMEOUT|ERROR|null",
  "tool": "sby", "version": "...", "command": "...", "generated_at": "...",
  "design": "...", "top": "...",
  "bundle": {"path": "<repo 相対>", "sha256": "<結果 JSON の bytes>"},
  "files": [{"role": "log|coverage", "path": "<repo 相対>", "sha256": "..."}],
  "waiver": null,
  "sha256": "sha256(canonical(上記 payload))"
}
```

`status` は result から決定的に導出する（`PASS`→`PASS`、`FAIL`→`FAIL`、
`UNKNOWN` / `TIMEOUT` / `ERROR`→`UNKNOWN`、証拠/waiver なし→`MISSING`、
waiver のみ→`OUT_OF_SCOPE`）。証拠があるときの
`coverage.sva.status` は `EXTERNAL_EVIDENCE`（外部証明の hash-bound evidence。
rtllink 自身が直接証明したわけではない）。

### non-goal の機械可読な宣言（`--sva-waiver WAIVER_JSON`）

`OUT_OF_SCOPE` という文字列だけでサイレント PASS にしない。除外する場合は
次をファイルに記録し、gate がフィールド単位で検証する。

```jsonc
{
  "schema_version": 1,
  "kind": "rtllink.sva-waiver",
  "status": "out-of-scope",
  "design": "prim_fifo_sync", "top": "...", "design_sha256": "<pin 済み netlist>",
  "reviewer": "reviewer@example.invalid",
  "reason": "Yosys 0.71 が assertion macro を除去し netlist に SVA が残らない",
  "alternative": {
    "procedure": "same RTL/params で SBY を実行し --sva-evidence を添付する",
    "evidence": "evidence/sva/sby_d2_w8/"
  }
}
```

`status` / `reviewer` / `reason` / `alternative.procedure` /
`alternative.evidence` / `design` / `top` / `design_sha256` は必須。`design_sha256`
は pin 済み netlist と照合し、filesystem 上の waiver bytes も `sha256` で束ねる。
不正・由来不一致・古い netlist 束は config error（exit 2、`config:sva_waiver_*`）。

### gate 契約

| 状態（`contract.signoff.sva_evidence_required == true`） | 結果 / exit | reason |
|---|---|---|
| `result: PASS` | PASS / `0` | — |
| `result: FAIL` | FAIL / `1` | `sva_evidence_result_fail` |
| `UNKNOWN` / `TIMEOUT` / `ERROR` | UNRESOLVED / `3` | `sva_evidence_unresolved` |
| 証拠欠落 | FAIL / `1` | `sva_evidence_missing` |
| waiver のみ（証拠なし） | FAIL / `1` | `sva_evidence_waiver_not_accepted` |
| 不正な waiver / 自己ハッシュ不一致 | FAIL / `2` | `config:sva_waiver_invalid` / `config:sva_evidence_sha256_mismatch` |

`required == false`（既定）のとき証拠と waiver は additive で、従来どおり
判定に影響しない。ただし添付された証拠の形式・束は常に検証する。
`verify-signoff` は sibling `design.toml` / `contract.json` から
`coverage.sva.evidence` を再射影し、記録された repo 相対 path から結果 JSON
とログ / coverage を読み直して SHA-256 と全フィールドを照合する。改変は
`config:sva_evidence_hash_mismatch` / `config:sva_evidence_changed` /
`config:sva_evidence_bundle_missing`（exit 2）で、digest を再計算した偽造も
自己ハッシュと再射影で拒否する。`sva_evidence` を持たない旧 manifest は
判定をスキップし、#47 / #51 / #53 の定義・後方互換は変えない。

### 実 RTL assertion の外部証明経路（issue #130 段階 2）

実 RTL の assertion および複雑な SVA（unbounded sequence、複数クロック/CDC、
4 値、大規模 BMC/PDR）は SVA→Lean 直接変換ではなく、外部証明ツール（SBY 等）の
結果を #59 の形式で添付して gate に載せる（hash-bound external evidence。
rtllink による直接証明ではない）。手順と結果 JSON のスキーマ、直接
`spec --sva` 部分集合とのハイブリッド方針は
[`docs/guides/sva-specifications.md`](guides/sva-specifications.md) の
「Proving real RTL assertions: the external-evidence path (hybrid policy)」を参照。

1. pin 済み RTL / params に対して SBY を実行し、ログと結果 JSON を repo 内にコミット。
2. `contract.json` の `signoff.sva_evidence_required` を `true` にする（未宣言 /
   `false` なら additive）。
3. `signoff --gate --sva-evidence <RESULT_JSON>` で添付（`--json` は 1 オブジェクト、
   exit は 0/1/2/3）。欠落時は `sva_evidence_missing` と `--sva-evidence` の案内を出す。
4. `verify-signoff` が result JSON / ログ / coverage の SHA-256、自己ハッシュ、
   design/top 由来、waiver の netlist 束、gate 判定を再計算する。改ざん・偽造は
   `config:sva_evidence_*`（exit 2）で拒否する。

`tests/fixtures/issue130_sby/` に SBY 設定・SVA・ログ・結果 JSON の小さな
fixture を置き、`tests/test_issue130_sby.py` が「必須下で欠落 → FAIL / 添付 →
PASS / 改ざん → verify FAIL」を固定する（SBY / Sci バイナリ不要、fixture の
ログを読むだけ）。直接 SVA→Lean は #58 の部分集合 fixture のままで、実 RTL の
全 assertion を lower したり証明したりはしない。

- **証明済みプロパティの coverage 出力**は v1 から実装済み:
  `coverage.properties[]` に `contract.formal.theorem` /
  `supporting_theorems` / `transferred` / mutant の `killed_by` / vacuity を
  マッピングし、`uncovered[]` に `formal.not_claimed` を入れる。SVA 未対応でも
  「どのプロパティを証明したか」は満たす。

## SVA 部分集合の直接 Lean 化（issue #58 / Phase C）

### 部分集合と非_target（先に読むこと）

同梱するのは `lean/RTLLink/Spec/SvaLeanFixture.lean` の **fixture 証明だけ**。
`signoff.emit_sva_lean()` が **`emit_lean.PORT_ATOMS`（emitter と同じ RTL port → Lean
atom の信号マップ）** を使って次の部分集合を Lean の命題へ落とす。
（lowering 自体を `emit_lean.py` に置くと pin 済み contract の
`frozen_hashes` が失効するため、`signoff.py` に置いて emitter の表だけを
再利用する。）

- 対象: **単一クロック / 2 値（Bool）**、`req_i → req` / `ready_i → ready` の
  2 ポート（+ 同じ表の `sel_i` / `req_chk_i`）。1 サイクル = 1 フレームで
  clock は暗黙。演算子は `!p`、`p || q`、`p |-> q`、`##1`（固定 1 サイクル）。
  `--sva-lean` / `SvaLeanFixture.lean` は #58 のこの小さい fixture subset の
  ままであり、#100/#156 の expanded `spec --sva` subset とは別である。
- 意味: `p |-> ##1 q` はフレーム列 `tr : Nat → Frame` 上で
  `!p(t) || q(t+1)` 相当の Lean 命題 `sva_not_or (tr t).req (tr (t+1)).ready`
  になる。定理は **antecedent 到達 witness `w` を明示引数**に取り、
  `hant : (tr w).req = true` と `hcons` が揃って初めて property が成り立つ。
- **#156 Task 5（`spec --sva` 拡張）**: `spec --sva` は #100 の `|=>` /
  `$past` / `$rose` / `$fell` / `$stable` に加え、固定遅延 `##N` と有界区間
  `##[m:n]`（`0 <= N,m,n <= 8`、`|=>` は base 1 を加算）を受理する。固定は
  `p(t) = false ∨ q(t+d) = true`、区間は
  `p(t) = false ∨ ∃ k, m ≤ k ∧ k ≤ n ∧ q(t+k) = true`（Lean helper
  `sva_bounded_delay` / `sva_not_or_range`）で、unbounded eventually ではない。
  上限超過・逆転区間・`##[1:$]` / `##[*]` / `##[+]` / 変数遅延・nested `##`・
  複数クロック・4 値・`disable iff` は exit 2 で拒否する。生成物・manifest の
  `subset` には `bounded_delay` / `bounded_delay_max = 8` /
  `bounded_delay_range` を additive に記録する。
  **複雑な SVA・複数クロック・4 値・大規模 BMC/PDR は直接 Lean lowering の
  対象にせず、SBY + `--sva-evidence` の hash-bound 外部証跡経路へ委ねる**
  （外部証跡は rtllink による直接証明ではなく、SBY 等の PASS 結果と
  ログ/coverage の bytes を束ねるだけ）。

**非_target（明示）**: 複数クロック / CDC またぎ、X/Z を含む 4 値、
#58 fixture での `$past` / `$stable` / `$rose` / `$fell` などの過去値・エッジ
演算子、unbounded / 可変遅延（`##[1:$]` 等）や上限 8 を超える遅延、
nested `##`、`disable iff`、gathering/sequence 演算子、実在 RTL の assert
資産（Yosys 0.71 が assertion macro を除去するという #59 の前提は不変）。
fixture は合成フレーム列に対する証明であり、実モデルや実 RTL の
SVA が成り立つという主張ではない。SVA→Lean 変換器と Lean kernel は
`TCB-SVA-LEAN` として登録する。

### 証跡ファイル（`--sva-lean RESULT_JSON`）

repo 内の JSON を `signoff --sva-lean PATH` で添付する（verify が読み直せる
ことが条件）。`properties` は上記部分集合の文字列。下記の `signal_map` /
`subset` / `operators` / `theorems` は **emitter の lowering 結果と完全一致**
しなければならず、別の信号マップは拒否される。

```jsonc
{
  "schema_version": 1,
  "kind": "rtllink.sva-lean-proof",
  "design": "prim_fifo_sync", "top": "prim_fifo_sync",   // cfg と照合
  "theorem": "sva_req_imply_ready_delay1_witness",       // 主定理
  "theorems": ["sva_req_imply_ready_witness", "..."],    // lowering の全定理
  "module": "RTLLink.Spec.SvaLeanFixture",
  "lean_sha256": "<Lean ファイル bytes の SHA-256>",
  "properties": ["req_i |-> ready_i", "req_i |-> ##1 ready_i", "!req_i || ready_i"],
  "signal_map": {"req_i": "req", "ready_i": "ready"},    // == emit_lean.PORT_ATOMS
  "subset": {"single_clock": true, "two_valued": true,
             "disable_iff": false, "past_operator": false,
             "variable_delay": false,
             "operators": ["!", "||", "|->", "##1"]},
  "operators": ["!", "##1", "|->", "||"],
  "witness": {"path": "examples/.../evidence/sva_lean/witness.json",
              "sha256": "<witness bytes の SHA-256>"},   // null / 省略可
  "proof_kind": "fixture",                               // fixture | rtl-subset-opt-in
  "kernel_checked": true,                                // lake build の attestation
  "non_claims": ["fixture: ..."]
}
```

witness JSON は「証明」ではなく**具体的なフレーム対**で、
`{schema_version: 1, kind: "rtllink.sva-lean-witness", property, antecedent,
cycle, reached, frames: [{cycle, signals: {"req_i": true, ...}}, ...]}` の形。
`reached: true` のときは `cycle` で antecedent が、`##1` なら `cycle+1` で
consequent が真でなければならない（そうでなければ config error）。
`reached: false` は受理するが **VACUOUS** として UNRESOLVED にする。

### manifest の証跡形式

`body.evidence.sva_lean` に required / status / 定理名 / Lean path+sha /
`subset` / `signal_map` / `properties` / witness 情報 / `proof_kind` /
`non_claims` / `tcb_ids` / bundle / 自己ハッシュを記録し、
`digest = sha256(canonical(body))` に含める。`body.tcb` には証跡を添付した
ときだけ `TCB-SVA-LEAN`（SVA→Lean 変換器 + Lean kernel）を 1 件追加する。
証跡を付けない manifest の `body.tcb` / `body.evidence` / `gates` / `digest` は
従来どおりで、#47 / #51 / #53 / #57 / #59 / #62 / #63 の束込み・判定は不変。

### contract 宣言と gate 契約

`contract.signoff` に宣言できる（**未宣言なら既定 false / 非 gating**）。
宣言されたキーだけ `gates` に投影する。

| キー | 意味 |
|---|---|
| `sva_lean_required: true` | 証跡を gate 入力に昇格（既定 false） |
| `sva_lean_theorem` / `sva_lean_theorems` | 主定理名 / 全定理名の集合を束ねる（任意） |
| `sva_lean_module` | Lean モジュール名を束ねる（任意） |

`sva_lean_required == true` のとき:

| 状態 | 結果 / exit | reason |
|---|---|---|
| 定理 + `KERNEL_TYPECHECKED` + witness 到達 | PASS / `0` | fixture なら `sva_lean_fixture` を常に note 表示 |
| witness 欠落 | UNRESOLVED / `3` | `sva_lean_witness_missing` |
| `reached: false` | UNRESOLVED / `3` | `sva_lean_vacuous` |
| `kernel_checked: false` | UNRESOLVED / `3` | `sva_lean_unverified` |
| 証跡欠落 | FAIL / `1` | `sva_lean_missing` |
| Lean / witness / 証跡改変、定理不在、信号マップ・subset 不一致、contract 束・自己ハッシュ不整合 | FAIL / `2` | `config:sva_lean_*` |

`required == false` のとき証跡は additive だが、形式・自己ハッシュ・由来は
常に検証し、fixture note も常に表示する。`verify-signoff` は Lean を再実行
しない（signoff-v1 契約）。代わりに証跡 / witness / Lean の bytes、定理宣言、
emitter 由来の信号マップを読み直し、全フィールドを再射影して照合する。
`kernel_checked: true` は「証跡生成時に `lake build` が成功した」という
attestation であり、verify が各定理を再 typecheck したことを意味しない。
#59 の外部証拠 (`sva_evidence_required`) とは別フィールドなので併用・後方互換。

## SVA 起点の生成物と自動ミュータント（issue #72）

`rtllink spec --sva FILE --config design.toml [--json]` は 1 枚の SVA から
`Spec.lean`（`bv_decide` 定理）/ `audit/vacuity.lean` / `audit/mutants/sva_*.lean`
/ `audit/sva.json` を生成する。`cover property (sig)` は到達 witness として
扱い、証明対象やミュータントにはしない。#58 と同じ部分集合・信号マップ
（`emit_lean.PORT_ATOMS`）を再利用し、直接 lowering は実 RTL assertion の証明を
主張しない（実 RTL は #59 の `--sva-evidence` 経路で gate に載せる）。

`rtllink audit --auto-mutants [--json]` はピン留め画像に mux 分岐反転 /
比較演算子変更 / ビットマスク抜け / リセット抜けを注入し、差を生む変異のみを
`audit/mutants/auto_*.lean` と `audit/auto_mutants.json`（machine-readable、
canonical SHA-256 束込み）に記録してから通常の audit を回す。生成ミュータント
は implementer 作成（`auto_` プレフィックス）として `audit.detail.mutants`
に載り、signoff の mutant 要件（evaluated == total、killed == total）に
そのまま参加する。**`indep_` は一切生成しない**ため、
`signoff.required_independent_mutants`（既定 1、#70 の独立作者要件）と
`project_audit()["mutants"]["independent"]` は変わらない。
TIMEOUT / UNKNOWN の UNRESOLVED 扱い、`--json` 単一 JSON、0/1/2/3 契約も不変。

## 既存 CI ダッシュボード接続（issue #74 / advisory JUnit XML + SARIF）

`rtllink report [design.toml] [--from REPORT|-] [--signoff PATH]
[--junit PATH] [--sarif PATH] [--json]` は `report.json` と（存在すれば）
`signoff.json` を既存ダッシュボードが読める 2 形式へ射影する。**完全な
フォーマル結果の代替ではなく「軽量な第 2 の目」**であり、生成物は
advisory / 補助証拠として扱う。`cli/rtllink/ci_formats.py` の
`build_junit()` / `build_sarif()` / `findings()` / `map_domain()` がライブラリ
APIで、CLI はそれを呼ぶだけである。

### ドメイン → `testcase` / `ruleId` / `level`

| ドメイン | ruleId | 由来 | 主な testcase / subject |
| --- | --- | --- | --- |
| 制御 FSM | `RTL0001` / `control-fsm` | `inventory` / `gen`（control cone・control assignment）、`audit`（vacuity / mutant / axiom） | `inventory`, `gen`, `audit/vacuity`, `audit/mutants`, `audit/axioms` |
| ハンドシェイク | `RTL0002` / `handshake` | `crosscheck`（req/ready 等の独立評価）、個々の failure | `crosscheck`, `crosscheck/failure:N` |
| CDC 境界 | `RTL0003` / `cdc-boundary` | step / witness の `cdc` / `gray` / `async` トークン | `xcheck`（CDC witness）, `signoff/triage:<id>` |
| X-optimism | `RTL0004` / `x-optimism` | `xcheck` の Stateful X 全探索と conservative witness | `xcheck`, `xcheck/counterexample:<id>` |
| パイプライン | `RTL0000` / `pipeline` | 上記に属さない step、signoff の digest / assessment | `signoff/digest`, `signoff/assessment` |

SARIF 2.1.0 では `runs[0].tool.driver.rules` に上記 5 rule を事前宣言し、
各 `results[]` に `ruleId` / `level` / `message` / `locations` /
`partialFingerprints` と `properties.advisory = true` を付ける。JUnit では
`<testsuites><testsuite><testcase classname="rtllink.<ruleId>.<domain>">`
として同じ rule id を使う。`level` は PASS/SKIP → `note`、FAIL/ERROR →
`error`、TIMEOUT/UNKNOWN → `warning`。JUnit は FAIL → `<failure>`、ERROR →
`<error>`、未判定 → `<failure type="rtllink.failure.TIMEOUT">`、SKIP →
`<skipped>`（未判定を緑に見せない）。反例は triage が `accepted` /
`out-of-scope` なら note、`real-defect` なら error、未レビューなら warning。
signoff triage が当該 cid を持つときだけ report 側の反例を抑制し、部分的な
triage や再生成で増えた反例は report 側の UNKNOWN / warning（JUnit failure）
として残す。report に反例が無い古い entry も warning で可視化する。

### 契約と非干渉

- 入力は読み取るだけ。`report.json` / `signoff.json` のキー、digest、
  `evaluate_gate()`、`pins.inputs` は一切変えない。`.sarif` と
  `report.junit.xml` は生成物として `signoff._is_generated_rel()` の除外対象
  であり、example dir に書いても #47 の入力ハッシュに混入しない。
- `verify-signoff` は従来どおり report と manifest だけを検証し、
  JUnit / SARIF にゲート権限は与えない。生成物の digest 不一致は SARIF では
  `error` として可視化するが、advisory のままである。
- `--json` は stdout 1 オブジェクト（生成物のパス、件数、入力 exit code、
  `advisory: true`）。exit code は入力 report の 0/1/2/3 をそのまま返し、
  入力 JSON / パスの不正は 2、出力 I/O 失敗は 1。
- 既定の出力先は `<design dir>/report.junit.xml` と
  `<design dir>/report.sarif`。`--junit` / `--sarif` で変更でき、
  片方だけの生成も可能。`--from -` は sibling の `report.json` が無い
  stdin パイプラインでも動く。
- `tests/test_issue74.py` が小さな fixture から JUnit を
  `ElementTree.fromstring`、SARIF を `json.loads` でパースし、4 ドメイン、
  status → level 変換、決定性、XML エスケープ、CLI の 0/1/2/3 と単一 JSON、
  生成物が `pins.inputs` に入らないことを検証する。既存の
  report / signoff 系テストは変更しない。

## ロードマップ（epic #14 S3 時点）

| 項目 | 状態 |
|---|---|
| コーン自動分割 / 制御・データ atom 分類（#2, PR #40/#42） | 完了 |
| crosscheck hybrid ベクタ選択 / bit-slicing / JSON 共有（#2/#3, PR #38/#43） | 完了 |
| 実測スケールベンチ（#2, PR #41/#42） | 完了（ゲート外の参考記録） |
| signoff manifest / 2 段ゲート / stdin verify（#14 PR #35/#36） | 完了 |
| 第 2 画像差分（観測境界、汎用 API + opt-in CLI） | 本次（S3）で完了 |
| Lean の `alpha` **2 層化**（`GStateCtl` で control cone を `bv_decide`、`GState (α)` で payload をシンボリック）と α 全称 payload 補題（#2 残作業） | 未実装。`scan_axioms` の複数 link 対応と frozen 値不変が着工条件 |
| 第 2 画像からの生成モデル 2 つで `GenA.step ~ GenB.step` を Lean 証明 | **issue #101** で未改変 counter の 2 画像（yosys / yosys-slang）を `decide` でカーネル証明、**issue #145** で `prim_fifo_sync` の未改変 2 画像（slang 0.48 53 cells / slang 0.71 47 cells）の 21-bit `init`/`step`/`out` を full 証明、**issue #156 Task 4** で `prim_arbiter_ppc`（Yosys 0.48/0.71 slang + rename 19/19 cells）と `prim_arbiter_wide`（同 23/23 cells, N=4/EnDataPort=1/DW=8）の未改変 2 画像の全 4-bit mask 状態・全入力 `init`/`step`/`out` を full 証明して independent-image required gate PASS（残る 2 example は fixture。いずれも flow-level 独立性で frontend 独立ではない等の non-claim を明記） |
| 独立第 2 frontend 経路（#156 Task 1） | `sv2v v0.0.13` + Yosys 0.71 `read_verilog` で未改変 `prim_fifo_sync` RTL の 49-cell 画像 `prim_fifo_sync_sv2v_unmodified.json` を追加し、`gen --check` / `check --no-write --no-report` / crosscheck（独立 Python + Lean `#eval` probe）PASS（既存 contract/evidence/frozen hashes は不変） |
| sv2v vs slang モデル等価（#156 Task 2） | `PrimFifoSyncFrontendEquiv.lean` で sv2v 画像と slang 2 画像の emitted モデル間の全 21-bit 状態・全入力 `step`/`out` 等価をカーネル証明（A/B 両方、axioms は whitelist 内、新規 axiom/`native_decide`/`sorry` なし）。生 `init` は `$adff ARST_VALUE`/`$aldff` 差で一致せず reset-state 等式+差分証拠のみ。additive `--frontend-equiv` 証跡・verify 改ざん検知・CI gate を追加。TCB は未解消で、JSON↔Lean/emitter 移植は中長期項目のまま |
| `clr_i=1` 別定理（#156 Task 3） | `PrimFifoSyncClr.lean` で未改変 3 モデル（slang 2 + sv2v）の `clr_i=1` 1-step 次状態を全 21-bit 状態・全入力でカーネル証明（pointer 0、storage 非クリア、under_rst/out 非依存）。15 定理の axioms は whitelist 内、新規 axiom/`native_decide`/`sorry` なし。additive `--clr-condition` 証跡・verify 改ざん検知・CI gate を追加。抽象 flush 仕様への接続、Pass/Secure/NeverClears/X-Z/timing は非主張のまま |
| SVA 外部証拠のハッシュ束込みと gate 必須化（#59） | 実装済み（`--sva-evidence` / `--sva-waiver`） |
| SVA 部分集合の Lean 変換（#58） | 実装済み（`--sva-lean`、単一クロック / 2 値 / `|->` / `##1` / `!p || q` の **fixture** のみ）。直接 lowering では実 RTL assertion、複数クロック、X、`$past` は非_target（上記）。#59 の外部証拠は実 RTL の hash-bound 証明結果として別フィールドで gate 入力にできる（直接 lowering は証明に昇格しない） |
| `configurations[]` のパラメータスイープ / scale の manifest 反映 | パラメータ行列は `[matrix]` + `signoff-matrix` / `verify-matrix` で実装済み（#57）。scale の gate 化は bv_decide 証跡として実装済み（#63 / #48 item 3）。**小規模 fixture のみを CI に添付**。実 N=128 / 1912 cells の opt-in 証跡は `scripts/bvdecide_large.py --execute` で手動生成可能で、issue #136 で N=8/16/32/64/128 をローカル実測済み（`docs/benchmark_scale.md` の「実 Lean 計測」を参照）。CI では再生成も gate 入力もしない。 |

sign-off 条件 `exit == 0 && TIMEOUT == 0 && UNKNOWN == 0` と全 SKIP 拒否は
不変。TIMEOUT は UNRESOLVED のままで、PASS に変換しない。
