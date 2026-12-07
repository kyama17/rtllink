# sign-off（`signoff-v1` / epic #14 PR-S1）

`report.json` は毎回書き換わる運用ログ（schema_version 2）で、`exit_code == 0`
だけでは sign-off にならない（全ステップ SKIP でも 0 が返る）。代わりに
**独立した `signoff.json`（schema_version 1）** を成果物とし、コミット済み
入力の決定論的射影とゲート判定を 1 枚でレビューする。`contract.json` /
`design.toml` / 画像 / `report.json` が唯一の真実源で、manifest は新しい
真実源を作らない。

## コマンド

```bash
./rtllink check examples/prim_fifo_sync/design.toml
./rtllink signoff examples/prim_fifo_sync/design.toml --gate
./rtllink verify-signoff examples/prim_fifo_sync/signoff.json

# report.json を書かずに stdin から射影する
./rtllink check examples/prim_fifo_sync/design.toml --json --no-report \
  | ./rtllink signoff examples/prim_fifo_sync/design.toml --from - --gate
```

- `signoff` の既定入力は `<design dir>/report.json`。`--from PATH` / `--from -`
  で差し替えられる。`--gate` を付けない場合、生成自体の成功で exit 0（判定
  FAIL も生成は成功）。`--json` は stdout に manifest 1 オブジェクト。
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
- exit code は既存語彙: `0` PASS / `1` FAIL / `2` config・manifest 不正 /
  `3` UNRESOLVED（`3` は PASS にしない）。

### CI の 2 段ゲート（epic #14 S2）

1 段目（`m0`）は `lake build` の exit code を記録し（失敗時は job を失敗させ
る）、`check --json --no-report | signoff --from - --gate --lake-build-exit …`
で `prim_fifo_sync` の manifest をゲートして artifact 化する。2 段目
（`signoff-verify`）は checkout + setup-python のみ（Lean 不要）で artifact を
同じパスに戻し、`verify-signoff examples/prim_fifo_sync/signoff.json` を
実行する。inline 方式なので stage 2 に `report.json` は不要で、artifact は
`signoff.json` 1 枚だけ。sibling `design.toml` / `contract.json` と pin 済み
入力は両ジョブで同じ commit の checkout から取る。
ゲート対象が `prim_fifo_sync` だけなのは、他例が `contract.signoff` 未宣言
（例: `skid_buffer_x` の `gen` SKIP は v1 で FAIL、`prim_fifo_async` は
`formal.theorem` なし）で signoff-v1 の証拠が揃っていないため。対象を増やす
ときは先に contract で宣言する（manifest スキーマ変更は不要）。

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
    "design": ..., "tools": ..., "pins": ...,
    "proofs": ..., "decisions": ..., "audit": ..., "coverage": ...,
    "tcb": ..., "non_claims": ..., "gates": ..., "scope": ...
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

## gate policy `signoff-v1` チェックリスト

| 項目 | 必要条件 | 判定 |
|---|---|---|
| 必須ステップ | `inventory, gen, crosscheck, audit` が `PASS` かつ `ran == true`。`xcheck.enabled` なら `xcheck` も PASS。SKIP は不可。 | `decisions[*]`。全 SKIP は `required_step_missing:*` で FAIL。`--skip-crosscheck` は `crosscheck_excluded` で FAIL。正当な SKIP は contract の `signoff.required_steps` で宣言（v1 は既定値のみ）。 |
| 未判定 | `report_ref.exit_code == 0`、`summary.TIMEOUT == 0 && UNKNOWN == 0`。 | `3` は UNRESOLVED（exit 3）。FAIL があれば FAIL が優先。 |
| 必要定理 | `contract.formal.theorem`（+ contract 宣言分）が `proofs.proved` に `KERNEL_TYPECHECKED` で存在。 | module SHA が `frozen_hashes` と不一致なら exit 2。未判定は UNRESOLVED。 |
| vacuity | `audit.vacuity.ok == true`、witness SHA 記録済み。 | FAIL は exit 1、TIMEOUT/UNKNOWN は exit 3。 |
| mutant | `unknown == 0`、`evaluated == total`、`killed == total`、独立作者 1 件以上、`capped == false`。 | survived/capped/independent 欠落は FAIL、unknown は UNRESOLVED。分母は `killed + survived`。 |
| 許容 TCB | `tcb[]` 非空、`axioms.custom == []`、`native_decide == false`、whitelist 外 axiom なし。 | 違反は FAIL。`bv_decide` は backend が許可時のみ。 |
| 禁止操作 | 全 SKIP の exit 0、scope 付き SKIP の PASS 化、timeout 引き上げ、手書き axiom。 | `scope` / `timeout_source` / `axioms` を検査。timeout 引き上げは `timeout_source != default` を理由に記録して隠蔽しない。 |
| 非主張 | `contract.non_claims` が verbatim で 1 件以上。 | 空は FAIL。 |
| pin 整合 | 画像 SHA == `design.toml.sha256` == `contract.yosys_pin.json_sha256`、`pin_sha256` 再計算一致、toolchain / mathlib revision 一致。 | 不整合・unpinned・古い report は exit 2。 |
| manifest | `digest` 再計算、`report_ref.sha256` 一致、`assessment` 再計算。 | `verify-signoff` が行う。不一致は exit 2。 |

`lake build` の exit code は `tools.lake_build` に記録する。既定は report の
audit 結果から付与し、未判定なら `null`（UNRESOLVED）。CI で先に
`lake build` を実行している場合は `--lake-build-exit $?` で実績を渡す。
失敗を 0 と偽った manifest は PASS にしない。

## example ごとの必須定理・正当な SKIP・非主張

| example | 必須定理（`contract.formal.theorem`） | 正当な SKIP | 非主張 |
|---|---|---|---|
| prim_fifo_sync | `primFifo_one_step` | `xcheck`（`enabled = false`） | `contract.non_claims` 10 件（改変済み netlist、Pass/Secure、Yosys TCB、emitter P1–P9、X/Z など）を verbatim |
| その他 4 例 | 各 `contract.formal.theorem` | `skid_buffer_x` の `gen`（contract に根拠付き宣言が必要、v1 では FAIL） | 各 contract の `non_claims` を verbatim |

## テストと今後

`PYTHONPATH=cli python3 -m unittest tests.test_signoff -v` が決定性、改ざん、
stale report、gate 真理値表、CLI 契約、stdin manifest の verify（inline の
ハッシュ照合と後方互換）、CI の 2 段ゲート配線を fixture だけで検証する
（Lean 不要）。第 2 画像差分（PR-S2）、SVA provenance（PR-S3）は後続 PR で
`signoff.json` の同じスキーマに載せる。
