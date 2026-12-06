# Issue #1: 単一 Lean プロセスによる audit 一括型チェック設計

## 0. 目的とスコープ

現状の `cli/rtllink/audit.py` はステップ 2（vacuity）とステップ 3（各 mutant）で

```
lake env lean <file>    # vacuity 1 回 + mutant N 回、直列
```

を起動している。各起動で Mathlib / RTLLink の `.olean` をロードし直すため、
benchmark あたり `N + 1` 回の Environment ロードが発生する。

本設計は、小さな Lean 4 メタプログラム `rtllink-audit` を **1 回だけ**起動し、
基本 Environment を **1 回だけ**ロードしたうえで、vacuity と全 mutant を
**同一プロセス内で個別に**型チェックする方式に置き換える。

- 対象: 設計のみ。実装は Imprementer が行う。
- 触らないもの（別作業 / untracked）: `cli/rtllink/silica_rr.py`, `trials/`,
  `scripts/build-rr-arbiter.sh`, `examples/skid_buffer/`,
  `lean/RTLLink/Spec/Gen/SilicaRrArbiterN4.lean`,
  `lean/RTLLink/Spec/Gen/SkidDw1.lean`,
  `lean/RTLLink/Spec/SilicaRrArbiterLink.lean`, `tests/test_skid_buffer.py`
  および既に modified な他ファイル（`README.md`, `Makefile`, `docs/DESIGN.md` 等）。
- 本設計書で新規に提案するファイルは
  `lean/RTLLink/Audit/Main.lean`（メタプログラム）と `lakefile.toml` の
  `[[lean_exe]]` エントリ、および `cli/rtllink/audit.py` のバックエンド追加だけ。

## 1. 現状の確認事項

- `gh issue view 1 --repo kyama17/rtllink`: 本命の高速化。ToDo は
  プロトタイプ / `audit.py` バックエンド切替（従来方式と並行比較）/
  全 example で結果一致 / ベンチ結果記録。
- `cli/rtllink/audit.py`:
  - `run_lean(path, repo_root)` が `lake env lean <path>` を `timeout=300` で実行。
  - vacuity は `rc == 0` で OK、mutant は `rc != 0` で killed。
  - mutant レコードは `{file, killed, exit_code, wall_s, snippet, author}`。
  - 契約 lint（1）・axiom scan（4）・crosscheck（5）は Lean 起動と無関係で、
    Python 側に残す。`report.py` は `mutants_killed` / `mutants_total` と
    `vacuity_ok` だけを見るので、そこを維持すれば他ステップは無変更。
- `lakefile.toml`: `[[lean_lib]] name = "RTLLink" srcDir = "lean"`、
  mathlib `v4.36.0`。`[[lean_exe]]` は未定義。
- Lean 4.36 の API を確認した:
  - `Lean.Elab.process :
      String → Environment → Options → Option String → IO (Environment × MessageLog)`
    （`Lean/Elab/Frontend.lean`）。型エラーは例外ではなく `MessageLog` に集まる。
  - `Lean.importModules (imports) (opts) ... :
      IO Environment`。`loadExts := true` / `leakEnv := true` を指定可能。
  - `Lean.Parser.parseHeader : InputContext → IO (header syntax, parserState, MessageLog)`
    と `Lean.Elab.HeaderSyntax.imports` で `import` 行を構造的に取得できる。
  - `Lean.enableInitializersExecution : BaseIO Unit`（`loadExts := true` の前に必要）。
  - Lake の `[[lean_exe]]` は `srcDir` / `root` / `supportInterpreter` を設定可能。
    `lake exe <target>` は target をビルドし、Lake 環境で実行してくれる。
- **重要な実測事実**: `Lean.Elab.process` に `import X` を含む文字列を渡すと
  `error` が出る（`import` はヘッダとして処理されるため、通常コマンドとして
  エラーになる）。したがって各ファイルのヘッダ（import 行）は
  **取り除いてから** `Elab.process` に渡す必要がある。

## 2. 全体フロー

```
audit.py run()
  ├─ 1. contract lint                    (Python, 現状維持)
  ├─ 2+3. ← ここを差し替え →
  │    subprocess 1 回:
  │      lake exe rtllink-audit --manifest -      # stdin: JSON / stdout: JSON
  │        ├─ 全ファイルの header を parse して import 集合を union
  │        ├─ importModules を 1 回だけ呼び base Env を構築
  │        └─ base Env を毎回コピーして vacuity / mutant を個別に Elab.process
  ├─ 4. axiom / decide scan               (Python, 現状維持)
  └─ 5. crosscheck                        (Python, 現状維持)
```

## 3. Lake ターゲットとメタプログラムの CLI

### 3.1 `lakefile.toml`（追加のみ）

```toml
[[lean_exe]]
name = "rtllink-audit"
root = "RTLLink.Audit.Main"
srcDir = "lean"
supportInterpreter = true
```

- `srcDir = "lean"` + `root = "RTLLink.Audit.Main"` により
  `lean/RTLLink/Audit/Main.lean` がルートになる（repo の Lean 来源是 `lean/` 配下）。
- `supportInterpreter = true` は、`importModules (loadExts := true)` や
  tactic 実行がコンパイル済みバイナリ内のシンボルを必要とするときに必須。
  Linux では `-rdynamic` 付きでリンクされる。
- `defaultTargets` は変更しない（`lake exe` は明示ビルドを行うため）。

### 3.2 `Main.lean` の import

`Main.lean` 自体は `import Lean` のみに留める（軽量）。RTLLink / mathlib は
実行時に `importModules` で 1 回ロードする（§4）。
`module` 宣言は不要（実行ファイルのルートは module ではない）。

### 3.3 CLI 形

```
lake exe rtllink-audit --manifest <path | ->
```

- `--manifest -`（既定値も `-`）: manifest JSON を **stdin** から読む。
- レポート JSON を **stdout に 1 オブジェクトのみ**出力する。
  診断メッセージはレポート内の `messages` に入れ、stdout には混ぜない。
  stderr は致命エラー時のみ使用。
- Python はファイルを一切書かない（`audit.py` の
  "writes no files" 契約を維持するため、manifest は stdin 経由）。
- オプション（将来拡張用、最初は必須ではない）:
  `--max-heartbeats <n>`（既定は Lean のデフォルト = `200000`）、
  `--version` / `--help`。

manifest のスキーマ（version 1）:

```json
{
  "version": 1,
  "root": "/home/yamamoto/rtllink",
  "vacuity": "/abs/path/examples/prim_fifo_sync/audit/vacuity.lean",
  "mutants": [
    "/abs/path/examples/prim_fifo_sync/audit/mutants/mutant_full.lean"
  ],
  "options": { "maxHeartbeats": 200000 }
}
```

- パスは絶対パス。Python 側で解決して渡す。
- `author` は `indep_` プレフィクスで判定できるが、manifest 側で
  `{"path": "...", "author": "independent"}` オブジェクト形式にしてもよい。
  初期実装は文字列配列で十分（Python が元のファイル名から推定する）。

## 4. Environment のロード方法（1 回だけ）

1. manifest を読む。
2. 対象ファイル（vacuity + 全 mutant）それぞれについて
   `IO.FS.readFile` → `Parser.mkInputContext text fileName` →
   `Parser.parseHeader` を呼び、ヘッダ構文から `HeaderSyntax.imports` を取得。
   ヘッダ parse にエラーがあれば **tool error（exit 2）** とし、
   「mutant が死んだ」とは数えない。
3. 得られた `Array Import` をモジュール名で dedup + sort し、
   `Init` / `Init.meta` も `HeaderSyntax.imports (includeInit := true)` から
   含まれるようにする（例: `RTLLink.Spec.PrimFifoLink` 1 本）。
4. 実行前に `unsafe enableInitializersExecution` を 1 回呼ぶ。
5. `Lean.importModules imports opts (leakEnv := true) (loadExts := true)`
   を **1 回だけ**呼び `baseEnv` を得る。
   - `leakEnv := true`: プロセス末尾まで生きる Env なので RC 更新を避ける。
   - `loadExts := true`: simp set / 属性などの environment extension を復元。
     これを省くと `simp` や既存定理の参照が壊れる。
   - `opts` は `{}`（ファイル内の `set_option` は各ファイルの elaboration で
     処理されるので、base には渡さない）。
6. import 自体が失敗したら fatal（exit 2）。ここで得た `baseEnv` を以降の
   全ファイルで共有する。

**代替 B（将来）**: `Main.lean` が `import RTLLink`（ルート＝ほぼ全モジュールを
import）し、コンパイル済みバイナリの初期 Environment をそのまま `getEnv` で
取得して `baseEnv` とする方法もある。実行時 import がゼロになる利点があるが、
(a) バイナリが全 RTLLink モジュールに依存する、(b) 監査対象がルート import
以外のモジュールを import した場合に足りなくなる、(c) コンパイル済み Env の
extension が期待どおり使えるかの確認が必要、という理由で初期実装では採用しない。

## 5. 各 `.lean` の型チェック手順

ファイルごとに以下を繰り返す（vacuity → mutant の順、mutant は manifest の順）：

1. **ヘッダ除去**: §4 で parse したヘッダ構文の各 `import` の範囲
   （`Syntax.getPos?` / `getTailPos?`）をスペースに置き換え、`\n` は残す。
   行番号・カラムを変えないことが重要（エラー位置が従来とずれると比較できない）。
   - 文字列リテラルやコメント内の `import` を誤検出しないよう、正規表現ではなく
     Lean のヘッダパーサ結果を使う。
   - `module` / `prelude` 行もあれば同様に除去する（本 repo の監査対象には
     現在存在しない）。
2. **Elaboration**: `Lean.Elab.process body baseEnv opts (some fileName)` を呼ぶ。
   - `opts` は毎回 **新規**の `{}`（または manifest の `options` から生成）。
     前のファイルの `set_option` が漏れないようにする。
   - `Elab.process` は内部で `Command.mkState env {} opts` を作り、
     `IO.processCommands` を走らせる。型エラーは例外ではなく
     `MessageLog` に集まる（実測済み）。
   - 戻り値の Environment は **捨てる**。次ファイルは必ず元の `baseEnv` から
     始める。これが「Environment は永続データ構造なので分岐コストはほぼゼロ」
     の効用を安全に得る形（§7 の「ファイル連結」案と決定的に異なる）。
3. **判定**:
   - vacuity: `!msgs.hasErrors` なら OK。
   - mutant: `msgs.hasErrors` なら killed。
   - `hasErrors` は severity = error のみを見る（warning は killed 扱いしない）。
   - ヘッダ parse エラーは §4 で既に fatal にしているので、ここでのエラーは
     本文の型チェック結果だけ。
4. **詳細の記録**:
   - 最初の error message を 1 行にしたものを `snippet` に格納
     （`Message.data.toString` は CoreM コンテキストで評価する）。
   - `IO.monoNanosNow` で各行の wall time を計測。
   - 全メッセージは `messages`（最大 N 件に truncation 可）に残す。
5. **ハートビート**: 既定は Lean デフォルトの `200000`。必要なら
   `--max-heartbeats` で上書き。従来の `lake env lean file.lean` も同じ
   デフォルトなので、A/B 比較は同一設定で行う。

### なぜファイルを連結しないのか

vacuity と mutant は同じ `namespace OpenTitanFifoAudit` で `mem2` / `sEmpty` /
`iIdle` などの同名定義を持つ（例: `examples/prim_fifo_sync/audit/`）。
1 ファイルに連結すると名前衝突で全 mutant が「死ぬ」ため判定が壊れる。
必ず `baseEnv` から個別に分岐させること。

## 6. exit code と結果 JSON

### 6.1 メタプログラムの exit code

| code | 意味 |
|------|------|
| 0 | vacuity OK かつ全 mutant killed |
| 1 | 型チェック結果として不合格（vacuity 失敗 または mutant 生存） |
| 2 | 使用方法 / manifest 不正 / ファイル読込失敗 / header parse 失敗 / import 失敗 / 出力 JSON 不正 |

Python CLI の契約（0 = PASS/SKIP, 1 = FAIL/ERROR, 2 = config error）と
揃えるため、2 は「監査そのものが実行できなかった」として扱う。

### 6.2 stdout JSON（version 1）

```json
{
  "version": 1,
  "engine": "lean-single-process",
  "pass": true,
  "vacuity": {
    "file": "/abs/.../audit/vacuity.lean",
    "ok": true,
    "error_count": 0,
    "snippet": "",
    "wall_s": 0.41,
    "messages": []
  },
  "mutants": [
    {
      "file": "/abs/.../audit/mutants/mutant_full.lean",
      "killed": true,
      "error_count": 1,
      "snippet": "tactic 'decide' failed for proposition ...",
      "wall_s": 0.12,
      "author": "implementer",
      "messages": [...]
    }
  ],
  "mutants_total": 5,
  "mutants_killed": 5,
  "base_imports": ["Init", "Init.meta", "RTLLink.Spec.PrimFifoLink"],
  "env_load_wall_s": 1.87,
  "total_wall_s": 2.44
}
```

- `pass` は `vacuity.ok && mutants_total > 0 && mutants_killed == mutants_total`。
- `snippet` は既存 `audit.py` の `output.splitlines()[0]` と同じ粒度にする。
- パスは絶対パスのまま返し、Python 側で `name` に変換する（§7）。

## 7. Python 側 `audit.py` との接続

### 7.1 バックエンド切替

- 設定キー `audit.backend`（未設定時は従来 `"process"`）を追加。
  `cli.py` の `audit` / `check` サブコマンドに
  `--audit-backend {process,lean-meta}` を追加して A/B 比較可能にする。
  Issue ToDo の「従来プロセス方式と並行して比較」を満たすため、
  **最初は既定値を `process` のまま**にし、結果一致を確認してから既定を
  `lean-meta` に反転する（反転は別コミット）。
- `audit.py` に `run_lean_batch(cfg, vacuity, mutants, repo_root)` を追加。
  `run_lean()` は削除せず legacy バックエンドから引き続き呼ぶ。

### 7.2 `run_lean_batch()` の振る舞い（疑似コード）

```python
manifest = {
    "version": 1,
    "root": str(repo_root),
    "vacuity": str(vacuity_path),
    "mutants": [str(p) for p in mutant_paths],
}
proc = subprocess.run(
    ["lake", "exe", "rtllink-audit", "--manifest", "-"],
    input=json.dumps(manifest),
    cwd=str(repo_root), env=lean_env(),
    capture_output=True, text=True,
    timeout=BATCH_TIMEOUT,          # 例: max(300, 60 * (N + 1))
)
```

- `lake exe` は target が古ければビルドし、Lake 環境で 1 回だけ実行する
  （`lake env` を別途起動する必要はない。必要なら
  `lake env lake exe ...` としてもよく、いずれにせよ Lean 起動は 1 回）。
- `proc.returncode == 2` または stdout が JSON として読めない /
  `version != 1` の場合: `pass=False` とし、新キー
  `"backend_error": "..."` を付けてreturn（mutant を killed と数えない）。
- タイムアウト時も同様に `backend_error` を付け、**全 mutant を未 kill 扱い**
  にする（楽観判定しない）。個別ファイルのハートビートと併用して
  全体の暴走を防ぐ。

### 7.3 レポート形の正規化（既存 JSON キーを維持）

| 既存キー | 新バックエンドでの値 |
|---|---|
| `vacuity_ok` | `report["vacuity"]["ok"]` |
| `vacuity_wall_s` | `report["vacuity"]["wall_s"]` |
| `mutants[].file` | 絶対パス → `Path(p).name` |
| `mutants[].killed` | `report["mutants"][i]["killed"]` |
| `mutants[].exit_code` | `0` if not killed else `1`（後方互換。実プロセスではない） |
| `mutants[].wall_s` | `report["mutants"][i]["wall_s"]` |
| `mutants[].snippet` | `report["mutants"][i]["snippet"]` |
| `mutants[].author` | ファイル名が `indep_` で始まれば `"independent"`、それ以外は `"implementer"` |
| `mutants_killed` / `mutants_total` | Lean 側の値を再利用（整合性チェックも行う） |

`"backend"` には実際に使用した値（`"process"` または `"lean-meta"`）のみを記録する。
不正な値はレポートに到達せず `ConfigError`（CLI exit 2）になる。
新バックエンド時のみ追加するキー: `"backend_error"`（正常時は省略）、
`"env_load_wall_s"` / `"backend_wall_s"` / `"total_wall_s"`（ベンチ用）。
`pass`, `contract_errors`, `crosscheck`, `axioms`, `timestamp` は変更しない。

### 7.4 テスト方針（Imprementer が追加するもの）

- `tests/test_m0.py` の `AuditTests` に、同じ CFG で `backend="process"` と
  `backend="lean-meta"` を走らせ、`pass` / `vacuity_ok` /
  `mutants_killed` が一致することを検証する A/B テスト（Lean が使える場合のみ）。
- 既存の `test_audit_run`, `test_cli_check_exit_zero` は既定バックエンドで
  そのまま通ること（最初は process）を確認。
- ヘッダ除去の単体テスト: コメント内 `import` と複数 import 行を含む
  文字列で、行番号が保たれ import だけ消えることを確認する（Lean 側の
  `--self-test` または小さなフィクスチャで良い）。
- ベンチ結果（起動回数・wall time・旧/新の差）を issue #1 に記録。

## 8. TCB（信頼境界）への影響

- 型チェックは今までどおり Lean カーネルが行う。メタプログラムは
  `Elab.process` を呼ぶだけであり、`decide` / `simp` / `fin_cases` の
  意味論も変えない。したがって証明の健全性は従来と同一。
- メタプログラム自身は `unsafe` な IO（`importModules`, `Elab.process`,
  ファイル読み取り）を含むが、これは **ツール側**のコードであり
  監査対象の proof term には入らない。TCB に新しい axiom を追加しない。
- 監査対象ファイルが `axiom` / `sorry` / `native_decide` を導入した場合、
  従来どおり型チェック自体は通ってしまう可能性があるため、
  - Python の `scan_axioms()`（生成モデル + link ファイルのテキスト検査）は
    **そのまま残す**。`native_decide` は引き続き拒否、
    `bv_decide` は `backend == "bv_decide"` の場合のみ許可。
  - 必要なら追加ガードとして、elaboration 後の Env の新しい定数名を
    `baseEnv` と比較し、`axiomInfo` を持つ宣言や
    `sorryAx` を含む宣言があればそのファイルを不合格にする。
    初期実装では必須ではないが、TCB を明示的に守るため推奨。
- 各ファイルの Env は捨てるので、メタプログラムが意図せず
  `baseEnv` に定義を足して後続ファイルの判定を汚すことはない。
- `importModules` で読み込むのは既にリポジトリにチェックインされた
  `.olean` のみ。外部のコードを実行して証明を作るわけではない
  （`loadExts := true` は environment extension の復元に必要であり、
  新しい信頼前提ではない）。

## 9. リスクと代替案

| リスク | 影響 | 緩和 / 代替 |
|---|---|---|
| コンパイル済み `lake exe` 内で `Lean.Elab.process`（incremental frontend）が期待どおり動かない | 全体が動かない | まず `Main.lean` のスモークテスト（小さなファイルを 1 回 process して `MessageLog` を出す）で確認。`supportInterpreter = true` + `enableInitializersExecution` を入れる。ダメなら `Lean.Elab.Command.CommandElabM` を自前ループ（`Command.elabCommandTopLevel` + 例外キャッチ）に切り替える。 |
| ヘッダ除去の誤り | エラー位置がずれる / 誤って mutant を kill と判定 | Lean の `parseHeader` 結果で範囲指定（§5）。header parse エラーは fatal にして「kill」に変換しない。 |
| 1 ファイルが暴走（無限ループに近い elaboration） | 全ファイルが止まる | `maxHeartbeats` をファイル単位で設定 + 親プロセス側のグローバル timeout。どうしても切り分けたいファイルは legacy プロセス方式にフォールバックするハイブリッド構成も可。 |
| ファイル間の状態漏れ（`set_option` / `open` / 属性） | 結果が実行順に依存 | 毎回 `baseEnv` + 新規 opts を使い、戻り Env を破棄。2 ファイルを入れ替えても結果が同じことをテスト。 |
| エラー意味が `lake env lean` の exit code と一致しない | A/B 比較が壊れる | `hasErrors`（severity=error）だけを見て `rc != 0` と同一視。全 example（prim_fifo_sync, prim_arbiter_ppc, prim_fifo_async, prim_arbiter_wide, skid_buffer_x）で一致を確認してから既定を切替。 |
| 初回ビルド（mathlib + exe）が遅い | ベンチが冷状態で悪化 | ベンチは cold / warm を分けて記録。`lake exe` のビルドはキャッシュされる。 |
| Env のメモリ usage | 多数ファイルで増加 | `baseEnv` は `leakEnv := true` で共有、per-file Env は破棄。mutant 数は `audit.max_mutants = 64` で抑えられている。 |

### 検討して採用しない代替案

- **`lean --server` 常駐ワーカー**: LSP の初期化 / 状態管理 / IPC が必要で、
  単一 benchmark の監査には過剰。将来エディタ連携と共用するなら再考。
- **全ファイルを 1 つの `.lean` に連結**: §5 の同名定義衝突で判定が壊れる。
- **各ファイルで `import` を残したまま `Elab.process` を呼ぶ**: import が
  コマンドとしてエラーになる（実測）うえ、Env を毎回作り直すので高速化にならない。
- **Python 側で `lake env lean` を並列化する**: 壁時間は縮むが
  Environment ロード回数は減らない。保険として併用は可能だが本 issue の主目的ではない。
- **`lake env lean --run Main.lean`**: プロトタイプには便利だが起動ごとに
  ソースを解釈するため、`lake exe`（コンパイル済み）より遅い。

## 10. 受け入れ条件（Issue ToDo との対応）

- [ ] `lakefile.toml` に `[[lean_exe]] rtllink-audit` を追加し、
      `lake exe rtllink-audit` が manifest を読んで JSON を返す（プロトタイプ）。
- [ ] `audit.py` に `audit.backend` / `--audit-backend` を追加し、
      legacy と lean-meta を並行比較できる（既定は legacy のまま）。
- [ ] 全 example で `pass` / `vacuity_ok` / `mutants_killed` が両バックエンドで一致。
- [ ] Environment ロード回数が benchmark あたり 1 回（Lean 起動も 1 回）であることを
      ログ/ベンチで確認し、結果を issue #1 に記録。
- [ ] 既存の TCB 検査（`scan_axioms`, crosscheck）が無効化されていないこと。

## 11. 実装メモ（Imprementer）

- 実装したファイルは `lean/RTLLink/Audit/Main.lean`（新規）、
  `lakefile.toml` の `[[lean_exe]] rtllink-audit`（追加のみ）、
  `cli/rtllink/audit.py`（`run_lean_batch()` とバックエンド切替）、
  `cli/rtllink/cli.py`（`--audit-backend` フラグ）、
  `tests/test_audit_backend.py`（新規）。既存 example / 他作業の
  untracked ファイルは変更していない。
- バックエンド選択の優先順位: CLI `--audit-backend` → cfg の
  `audit_backend` キー → 環境変数 `RTLLINK_AUDIT_BACKEND` →
  `design.toml` の `[audit] backend`。既定は `"process"`（legacy）で、
  `"lean-meta"` で新バックエンド。
- Review 対応: 不正な backend 値は `ConfigError`（CLI exit 2）とし、
  UNKNOWN / exit 3 に流さない。レポートの `backend` には実際に使った値
  だけを記録する。Lean 側 `isIndependent()` は basename で `indep_` を
  判定し、Python 側と揃えた。
- 設計書 §4 に追加する実測事項: コンパイル済み exe は Lean の olean 検索
  path を自動初期化しないため、importModules の前に
  `initSearchPath (← findSysroot)` を 1 回呼ぶ必要がある（`lake exe` が
  設定した LEAN_PATH と toolchain の `Init.olean` が見えるようになる）。
- `MessageLog.reported` と `unreported` には同じ diagnostic が重複して入る
  ことがあるため、severity/位置/ファイル名で重複除去してから `error_count`
  と `messages` を作る。snippet は manifest の `root` で相対パスに戻し、
  legacy の `output.splitlines()[0]` と同じ形式
  (`path:line:col: error: ...`) にした。
- ベンチ（prim_fifo_sync, warm, 同一マシン）:
  legacy `./rtllink audit examples/prim_fifo_sync/design.toml` は
  22.99 s / 22.36 s、lean-meta は 5.11 s（CLI 全体）。新バックエンドの
  内訳は `env_load_wall_s ≈ 4.94 s`、`total_wall_s ≈ 5.81 s`、
  vacuity 0.49 s + mutant 5 本合計 0.5 s 程度。Lean 起動と Environment
  ロードは 1 回だけ。
- 検証: `lake exe rtllink-audit --manifest -` 直接実行は exit 0 /
  `pass=true` / `vacuity.ok=true` / `mutants_killed=5/5`。両バックエンドの
  `./rtllink audit` も PASS（crosscheck 3884 checks も従来どおり）。
### issue #15 マージ後の再基盤化（2026-12-06）

- `origin/main` (61a1b50) 上に rebase し、`classify_lean()` /
  `DEFAULT_LEAN_TIMEOUT` / tri-state（`status`, `vacuity_ok=None`,
  `killed=None`）/ `mutants_evaluated` 分母ルール / exit code 3 を維持した。
- `run_lean_batch()` のタイムアウトは固定 `LEAN_TIMEOUT=300` をやめ、
  `cfg["lean_timeout_s"]`（未設定時 `DEFAULT_LEAN_TIMEOUT`）から
  `BATCH_TIMEOUT = max(timeout_s, 60 * (N + 1))` を算出する。
- バックエンド自体が解決不能だった場合（timeout / OSError / exit 2 /
  JSON 不正 / レポート不整合 / 設定不正）は、全ファイルを
  `status="unknown"`, `killed=None`, `exit_code=None` として返し、
  #15 の UNKNOWN 経路（`mutants_evaluated` から除外、exit code 3）に流す。
  型チェックが決着したファイルだけ `ok` / `fail` を返す。
- A/B（rebase 後、warm、本 worktree）:
  - `prim_fifo_sync`: legacy 32.05 s / lean-meta 4.59 s（CLI 全体）。
    `pass`, `status=PASS`, `vacuity_ok=true`, `mutants_killed=5/5`,
    `mutants_evaluated=5/5`, `mutants_total=5` が両バックエンドで一致。
    lean-meta 内訳は `backend_wall_s=4.24`, `env_load_wall_s=1.52`,
    `total_wall_s=2.42`。
  - `prim_arbiter_ppc` は他ジョブとの CPU 競合で legacy の mutant が
    300 s 制限に達し、lean-meta 側も `BATCH_TIMEOUT=360 s` で
    `status=UNKNOWN` / `killed=null` / `mutants_evaluated=0` / exit 3 と
    なった（#15 の unresolved 経路が働くことは確認できた）。残り 3 example
    の A/B は本 worktree では未完了。
- `PYTHONPATH=cli python3 -m unittest tests.test_audit_backend tests.test_audit_status`:
  29 tests OK（opt-in 2 skipped）。全 suite も試行したが、同じ CPU 競合で
  `prim_arbiter_ppc` の `check` がタイムアウトしたため中断（未検証）。

