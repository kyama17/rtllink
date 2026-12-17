# issue #165 項目 1 — 単一ネットリスト IR からの Model Checker × Lean 分業（opt-in PoC）

Planner 設計コメント（実装前投稿）:
https://github.com/kyama17/rtllink/issues/165#issuecomment-7794125071

対象: `fix/issue165-ir-split`（origin/main = 68a81b3 / v0.5.8）。本ファイルは
**opt-in の workflow/PoC と実測記録**であり、Lean 証明・一般検証機能・卒業済み
主張ではない。既存 core (`cli/rtllink/*`)、デフォルトの `check` / `gen` /
`spec --sva` / `signoff`、version v0.5.8、frozen digest、既存 evidence / 門 /
卒業済み主張は一切変更していない。

## 1. 実装した workflow（additive / standalone）

新規 `scripts/issue165_ir_split.py`（既存 CLI subcommand は追加せず、
`scripts/issue156_json_lean_poc.py` と同じ opt-in standalone 方式）:

- 入力: `--config design.toml`（`emitter = "generic"` の pinned 単一モジュール・
  2 値・1 クロック設計）。任意で `--sva FILE` / `--obligations FILE` /
  `--out DIR` / `--yosys` / `--z3` / `--timeout`。
- 苦心の生成・照合:
  1. **Lean モデル**: 同じ pinned JSON を既存 generic emitter
     (`emit_generic.GenericImage`) に通し、Lean text を in-memory 生成。
     `emitted_sha256` を記録し、存在する `[gen] out` / `[lean] model` の
     SHA-256 と照合（不一致は `status: fail`、exit 1）。
  2. **SMT2**: `--run-smt2` または `RTLLINK_IR_SPLIT_SMT2=1` のときだけ
     Yosys を一時ディレクトリで実行し、`read_json <pinned>; write_smt2 <out>` の
     出力を得る。`yosys-smt2-module` / `-input` / `-output` / `-register` と
     `|<mod>_n <name>|` accessor を parse し、JSON 側の top/module/port の
     名前・方向・幅・accessor 存在と照合する。`--out DIR` 時は
     `smt2/<module>.smt2` を書き出す。
  3. **共通 interface**: top / module / sorted ports
     `{name, direction, width, lean_field}` / state fields `{field, width}` を
     manifest に記録し、Lean モデルの field と SMT2 の signal 名を同じ名前で
     結び付ける。
  4. **assume/assert obligation 対応**: `design.toml` の任意 `[ir_split]`、
     `contract.json` の任意 `ir_split`、`--obligations FILE`、および
     `--sva` / `[ir_split].sva` の assume/assert ラベルを読み、Lean 側
     obligation（SVA theorem 名の存在 / 指定 Lean file 内の `theorem`/`def`
     宣言 / 明示 `none`）と SMT2 側 obligation（構造化式）へ対応付ける。
     名前・方向・幅・Bool/BV 種別・SVA ラベル directive 一致・重複 id を検証し、
     errors を列挙する。
  5. **簡易 solver 検証**: `--run-solver` または
     `RTLLINK_IR_SPLIT_SOLVER=1`（SMT2 を含意）のときだけ z3 を実行。
     Yosys SMT2 の 1-step 遷移 `|<mod>_t| |rtllink_s0| |rtllink_s1|` と宣言済み
     assume を仮定し、各 assert の否定が `unsat` か確認する（`sat` は fail）。
- 既定（フラグ/env なし）は Yosys/z3 を実行せず、manifest に
  `smt2.status = "skipped"` / `solver.status = "skipped"` と opt-in 理由を
  正直に記録する。明示的に opt-in してツールが無い場合は `error: ... not found`
  で exit 2（stdout 空、成功を捏造しない）。
- `--out DIR` を渡さない限りファイルを書かず、`report.json` / `report.md` は
  一切生成・更新しない。stdout は常に単一 JSON manifest。

### manifest schema (`kind: "rtllink.ir-split"`, `schema_version: 1`)

```json
{
  "schema_version": 1,
  "kind": "rtllink.ir-split",
  "status": "pass",
  "design": {"name": "issue101_counter", "top": "counter", "module": "counter", "design_toml": "design.toml"},
  "source": {
    "image": {"path": "data/counter_yosys.json", "sha256": "23c3e5f2...", "pinned_sha256": "23c3e5f2...", "match": true},
    "contract": {"path": "contract.json", "sha256": "..."},
    "obligations_file": null
  },
  "interface": {
    "top": "counter", "module": "counter",
    "ports": [
      {"name": "clk", "direction": "input", "width": 1, "lean_field": "clk"},
      {"name": "en", "direction": "input", "width": 1, "lean_field": "en"},
      {"name": "q", "direction": "output", "width": 4, "lean_field": "q"},
      {"name": "rst_n", "direction": "input", "width": 1, "lean_field": "rst_n"}
    ],
    "state": [{"field": "r_q", "width": 4}]
  },
  "lean": {
    "emitter": "generic", "namespace": "RTLLink.Spec.Gen.Counter",
    "emitted_sha256": "866ec3dd...", "artifact": "lean/CounterYosys.lean",
    "existing": [{"path": "gen/CounterYosys.lean", "sha256": "866ec3dd...", "matches_emitted": true}]
  },
  "smt2": {
    "status": "generated", "tool": "yosys", "version": "Yosys 0.71+164 ...",
    "sha256": "460062d8...", "artifact": "smt2/counter.smt2",
    "agreement": {"ok": true, "module": true, "modules_in_smt2": ["counter"],
                  "ports": {"ok": true, "missing_in_smt2": [], "missing_in_json": [],
                            "mismatches": [], "missing_accessors": []}}
  },
  "sva": {"status": "skipped", "reason": "no --sva and no [ir_split].sva declared"},
  "obligations": [
    {
      "id": "assert_increment_when_enabled", "kind": "assert", "source": "obligations",
      "lean": {"kind": "none", "resolved": null, "reason": "..."},
      "smt2": {"kind": "expression", "resolved": true, "sort": "bool", "signals": ["en", "q"]},
      "signals": ["en", "q"],
      "resolution": {"lean": null, "smt2": true, "errors": []}
    }
  ],
  "checks": {
    "interface": {"ok": true, "ports": 4, "state": 1},
    "lean": {"ok": true, "mismatches": [], "checked_existing": 2},
    "smt2": {"ok": true, "agreement": {}},
    "obligations": {"ok": true, "errors": [], "count": 3},
    "solver": {"status": "pass", "ok": true}
  },
  "solver": {
    "status": "pass", "tool": "z3", "version": "Z3 version 4.15.5 - 64 bit",
    "assumptions": ["assume_reset_released"],
    "results": [
      {"id": "assert_hold_when_disabled", "expected": "unsat", "actual": "unsat", "ok": true},
      {"id": "assert_increment_when_enabled", "expected": "unsat", "actual": "unsat", "ok": true}
    ]
  },
  "non_claims": ["..."],
  "sha256": "<canonical hash excluding sha256>"
}
```

（上記は形を示すための抜粋で、実 manifest は同じ情報を全件含みます。）

### additive 入力 schema（core 未変更）

`design.toml` に任意で `[ir_split]` を置けます（現状の `rtllink check` は
未知 table として warning を出して無視するだけで、デフォルト設計には影響しません）:

```toml
[ir_split]
sva = "spec.sva"                 # optional: SVA assume/assert labels
assumptions = [{ id = "assume_reset_released", smt2 = { kind = "expression", expr = { op = "eq", args = [{ signal = "rst_n", state = "current" }, { const = 1, width = 1 }] } } }]
assertions = [{ id = "contract_req_ready", sva_label = "assert_req_ready", lean = { kind = "sva_theorem" } }]
```

Python 3.9/3.10 では script が core と同じ `rtllink._toml` fallback を使います。
この fallback は `[[ir_split.assumptions]]` 形式の array-of-tables と複数行配列に
非対応のため、`[ir_split]` は上記のような **1 行の inline array** 形式で書いて
ください（Python 3.11+ の stdlib `tomllib` では両形式を受理します）。
長いobligation は `contract.json` の `ir_split` または `--obligations FILE` を
使うと Python バージョンに依存せず読み込めます。

`contract.json` には同じ形の `"ir_split": {"assumptions": [...], "assertions": [...]}`
を任意で置けます。`--obligations FILE` も同じ形（`{"assumptions": ..., "assertions": ...}`
または `{"ir_split": ...}`）を受け付けます。各 obligation record:

- `id` (必須, 一意), `description` (任意)
- `kind` は所属リストから `assume` / `assert`
- `sva_label` (任意): SVA のラベル。directive が一致し theorem が存在すれば
  Lean 側 `sva_theorem` に自動対応。宣言した obligation から参照されない SVA
  assume/assert は自動で obligation 化（cover は対象外、SMT2 は明示 `none`）。
- `lean`: `{"kind": "sva_theorem", "theorem"?: ...}` /
  `{"kind": "lean_theorem", "theorem": "...", "file"?: "..."}` /
  `{"kind": "none", "reason"?: "..."}`
- `smt2`: `{"kind": "expression", "expr": {...}}` / `{"kind": "none", ...}`

SMT2 式の限定 subset: `signal` (`current`/`next`, input の next は拒否)、
`const` (明示 width と範囲検査)、`eq`/`ne`、`and`/`or`/`not`、`implies`、
`add`/`sub`。幅・Bool/BV 種別を生成前に検査し、不正は fail-closed。

照合範囲の明記: `smt2.agreement` は module 名、input/output port の名前・方向・
幅、accessor の存在を照合します。SMT2 の **register** は manifest に
`registers` として parse・記録しますが、JSON/Lean の state field（例: `r_q`）と
SMT2 register 名（例: `q`）の対応・幅一致は **検証しません**（本 PoC の
non-claim。`interface.state` は Lean state field のみを持ちます）。

失敗時の契約: `ConfigError`（unpinned 設計など）・入力 JSON/SVA エラー・
`--run-smt2` / `--run-solver` / env opt-in で要求したツールの不在や非実行ファイル・
実行時 `OSError` は traceback を出さず、stderr 1 行 (`error: ...`) / stdout 空 /
exit 2 で fail-closed します。SVA の明示 `lean: {kind: "sva_theorem", theorem: ...}`
でも obligation の `assume`/`assert` と SVA entry の directive を一致検証します。
`--out` は `report.json` / `report.md` を作らず、既存 report がある場合は
存在・SHA-256 を実行前後で不変に保ちます（無い場合は無いまま）。

## 2. 実測（origin/main 68a81b3 + 実装、一時ディレクトリのみ）

### 2.1 現行ツール・入力の実測

| 対象 | 実測 |
|---|---|
| `examples/issue101_counter/data/counter_yosys.json` | sha256 `23c3e5f2faff7113541dfa8f47277b13b19fa07eed64234ebef0a347d562ca60`、module `counter`、4 ports、4 cells (`$add`1/`$dff`1/`$mux`2) |
| generic emitter 出力 | sha256 `866ec3dddac6c0a71b3c0d3554d7de34e32c5c1b935f4fd14ef7f71d1a21704b`、`examples/issue101_counter/gen/CounterYosys.lean` と `lean/RTLLink/Spec/Gen/CounterYosys.lean` に byte 一致 |
| `spec --sva` (fixture ポート) | `req_i`/`ready_i`/`sel_i` の assume/assert/cover 3 件で成功。`audit/sva.json` は `kind: rtllink.sva-spec`、`properties` に theorem/directive/text/delay を持つ。ラベルは既存 manifest に保存されない |
| `spec --sva` (任意 RTL ポート) | `issue101_counter` の `rst_n`/`en` は `error: SVA port 'rst_n' is outside the two-valued fixture subset` で exit 2。よって本 PoC の SVA 連携は fixture ポート (SVA subset) の範囲に限定 |
| Yosys 0.71+164 | `/tmp/opencode/ocs-second/oss-cad-suite/bin/yosys`。`read_json; write_smt2` 成功、z3 4.15.5 同梱 |
| Yosys 0.48+80 | `/tmp/opencode/oss-cad-suite/oss-cad-suite/bin/yosys`。`read_json; write_smt2` 成功、z3 4.13.4 同梱 |
| PATH | デフォルト環境では `yosys`/`z3` は PATH に無い（opt-in flag/env 必須、テストは skip） |

### 2.2 実走結果

軽量実行（Yosys/z3 なし、`--config examples/issue101_counter/design.toml`）:

- `status: pass`、`interface.ports` 4 / state 1、Lean emitted SHA が既存 2 ファイル
  と一致、`smt2.status: skipped`、`solver.status: skipped`、`obligations: []`。
- `--obligations tests/fixtures/issue165_ir_split/counter_obligations.json` で
  3 obligations（assume 1 + assert 2）を検証。

重い実走（opt-in、`--run-solver` で SMT2 + z3）:

- Yosys 0.71+164 + z3 4.15.5、および Yosys 0.48+80 + z3 4.13.4 の両方で:
  - `smt2.status: generated`、`smt2.agreement.ok: true`（module/signal 名・方向・幅・
    accessor すべて一致）、`smt2.sha256` は 0.71 で
    `460062d87827ae798033352c2490f77354d4a6f1c0441f384e49352f7bf2d7a5`。
  - `assume_reset_released` (`rst_n == 1`) の下で
    `assert_hold_when_disabled` と `assert_increment_when_enabled` がともに
    `expected: unsat / actual: unsat`、`solver.status: pass`。
- 意図的に誤った assert（`en == 0` で `q' == q + 1`）を入れると `actual: sat`、
  `status: fail`、exit 1 を検出（solver が空回りしていないことを確認）。

検証は `tests/test_issue165_ir_split.py`: 軽量 12 tests が CI で常時実行、
opt-in tool 2 tests は Yosys/z3 がある環境のみ実行（無い環境では明示 skip）。
`python3 scripts/check_doc_numbers.py` は PASS。

## 3. 既存挙動への影響

- 既存 core (`cli/rtllink/*`) は無変更。`scripts/issue165_ir_split.py` は
  デフォルトの `check` / `gen` / `spec --sva` / `signoff` から呼ばれない。
- 既存 `examples/issue101_counter` の pinned JSON / Lean / contract は無変更。
- v0.5.8、frozen digest / evidence / 門 / 卒業済み主張は不変。
- `report.json` / `report.md` は `--out` 先にも生成されず、`--no-report` と
  同等以上に非汚染。

## 4. 将来の統合ステップ（future integration、未実装）

1. **core schema 統合**: `design.toml` の `[ir_split]` と `contract.json` の
   `ir_split` を `_KNOWN_KEYS` / `load_config()` / contract validator に additive に
   登録し、現状の unknown table warning を解消する。既存設計ではキー不在時に
   出力・digest を変えない。
2. **manifest の evidence 化**: `rtllink.ir-split` を optional evidence kind として
   `signoff` に SHA-256 bound で添付できるようにし、contract が宣言した場合のみ
   gate 入力にする。solver の `unsat` は trusted base (Yosys/z3/翻訳) 上の
   1-step 実測であり、Lean カーネル証明ではないことを manifest と gate に明記。
3. **SVA 側の正式ラベル保存**: `sva.py` の `audit/sva.json` に label を additive に
   記録し、本 script の standalone ラベル抽出を不要にする（既存 digest の
   backward compatibility に注意）。
4. **Lean ↔ SMT2 接続の強化**: `scripts/issue156_json_lean_poc.py` の
   step/out 整合検査と、本 manifest の interface/obligation 照合を統合し、
   可能なら Lean `bv_decide` で同じ obligation を再検査する。
5. **Model Checker 出力の拡張**: SBY/BTOR2 生成（`write_smt2` 以外のバックエンド）、
   `async2sync`/`dffunmap` 前処理を伴う `$adff` セル、複数モジュール・階層・
   複数クロック・SVA の時相意味論対応、大規模回路のスケール実測は別 issue/将来作業。
6. **obligation 式言語の拡張**: 現行 subset は 1-step の単純式のみ。時相・
   多段遷移・k-induction・liveness は SMT2/SBY 側の専門機能に委ねる。

## 5. non-claim と時間 budget

- **non-claim**: 本作業は「単一の pinned JSON から Lean モデルと SMT2 入力を整合
  生成し、interface と assume/assert を manifest で対応付ける opt-in workflow/PoC」
  である。generic emitter / JSON lowering の正しさ、Lean カーネル証明、
  emitted Lean ↔ SMT2 の一般等価性、SVA/assume/assert の完全な意味論対応、
  BTOR2 出力、SBY 実走、大規模回路・階層・X/Z・複数クロック、signoff gate 接続は
  実装・証明していない。Yosys / JSON / write_smt2 / z3 / emitter は trusted base。
- **時間 budget**: 設計投稿後 45–60 分で実装・軽量テスト・docs を完了し、重い実走は
  issue101_counter の小画像 1 例（Yosys 2 版 × z3 2 版）に限定して早期に打ち切る。
