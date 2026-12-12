# issue #102 — 外部 RTL バリエーション拡大とワンコマンド配布（設計/実装記録）

Planner 設計（実装前に issue #102 へ投稿）:
https://github.com/kyama17/rtllink/issues/102#issuecomment-7647506366

## 1. 目的と境界

- SERV ALU/decode に続く継続ドッグフード。rtllink checkout 外の独立プロジェクトを
  3 本作り、`init → synth → spec --sva → audit --auto-mutants → check →
  signoff --gate → verify-signoff` を一気通貫で通す。
- RTL / 契約 / SVA / pinned netlist は `tests/fixtures/dogfood/` に置き、
  `examples/` の bundled 5 example には追加しない。bundle の `gen` 出力、
  `design.toml` pin、digest、gate は不変（`test_issue102.py` が `git diff` と
  5 例の `gen --check` で検証）。
- バージョン文字列（pyproject / lakefile / `__init__.py` / test 定数）と
  `docs/RELEASE_NOTES.md` の履歴は触らない。

## 2. 3 プロジェクト

| ディレクトリ | 題材 | 狙い |
| --- | --- | --- |
| `axi_lite_slave/` | AXI-Lite slave 風の multi-cycle FSM + レジスタマップ | phase decode、register write、ready gating |
| `spi_ctrl/` | SPI コントローラ（shift register + byte-load FSM） | shifter/load mux、状態遷移、比較 |
| `sram_memctrl/` | blackbox SRAM を挟んだ簡易メモリコントローラ | `design.blackbox = ["sram_1rw"]`、抽象出力境界 |

各 fixture の `design.toml` は `init` テンプレート由来で `emitter = "generic"`、
`[crosscheck] target = "generic"`、`vectors = 8`、netlist SHA-256 pin を含む。
`gen/<Module>.lean` は emitter の golden 出力を check-in してあり、
`gen --check` でバイト一致を検証できる。

## 3. パイプラインと検証

`tests/test_issue102.py` は各 fixture を `tempfile.TemporaryDirectory()`（repo 外）へ
コピーし、subprocess で CLI を順に実行する。外側に rtllink の root marker を置かない
ため `config.find_repo_root_or_none()` は standalone を判定し、`inputs_root` は
プロジェクト dir、`tool_root` は CLI の checkout になる（issue #85 の standalone layout）。
したがって signed manifest の tool pins は checkout、RTL 入力 hash は一時プロジェクト、
git dirty 判定は git repo ではない一時 dir（dirty=false）という構成になる。

- `init`: scaffold/dir 生成を実際に実行（RTL/contract は scaffold を保持する挙動も確認）。
- `synth`: Yosys が無い環境向けに `tests/fixtures/dogfood/bin/yosys` を PATH に置き、
  `RTLLINK_DOGFOOD_IMAGE` で指定した fixture JSON を `write_json` 先へ配置する。
  CLI 側の version probe、JSON 検証、SHA-256 計算、atomic patch はそのまま通る。
- `spec --sva`: `Spec.lean` / `audit/vacuity.lean` / `audit/mutants/sva_*.lean` /
  `audit/sva.json` を生成し、`[lean] backend` を `bv_decide` に更新。
- `audit --auto-mutants`: `mux_branch_invert` / `compare_change` / `mask_drop` /
  `reset_drop` の各演算子を netlist に注入し、識別ベクタのある mutant だけ
  `auto_*.lean` として emit。加えて reviewer 著作の `indep_*.lean` を 1 本同梱し、
  `signoff.required_independent_mutants = 1` を満たす。実 Lean で vacuity のみ OK、
  全 mutant が FAIL（killed）であることを確認。
- `check`: inventory / gen / crosscheck / audit が PASS、xcheck は contract に
  宣言した non-target SKIP。generic crosscheck は Python netlist evaluator と
  Lean `#eval` の emitted model を比較する。
- `signoff --gate` / `verify-signoff`: digest 再計算、pins、policy を再評価し
  `result = PASS` / exit 0。

## 4. test double の限界と実ツールでの再 pin

`tests/fixtures/dogfood/*/netlist.json` は Yosys の出力ではなく、Yosys JSON
スキーマに沿った手書き fixture（`gen_netlists.py` が決定的に生成）。したがって
「この RTL を実 Yosys で synthesise すると同じ JSON になる」という主張はしない。
実外部 RTL の主張に昇格させるには:

1. `yosys` / `yosys-slang` を入れ、`frontend = "slang"` または shim 付き
   `read_verilog -sv` フローで `write_json` を実行。
2. 新しい JSON を fixture の代わりに配置し、`rtllink synth` で
   `netlist.sha256` / `yosys` / `pipeline` を再 pin。
3. `rtllink gen --check` の golden を更新し、contract の `source_pin` を
   `hermetic-fixture` から実 commit/tag に変更。
4. CI に実 Yosys ジョブを追加して digest を固定。

test double は fixture ディレクトリにしか置かず、`pyproject.toml` の
package data / data-files、Docker イメージ、workflow の PATH には含めない。

## 5. 配布準備

- `pyproject.toml`: classifiers、authors、keywords、`readme` テーブルによる
  long_description + content-type、`project.urls` を整備。`MANIFEST.in` で
  `LICENSE` / `NOTICE` / `lean/` / `lakefile.toml` / `lean-toolchain` /
  `lake-manifest.json` / `examples/` / `docs/` を sdist に同梱。
  wheel にも Apache §4(d) の帰属（NOTICE）を data-files として含める。
  `python -m build` で sdist + wheel を生成し、`twine check` 相当の検証を
  `tests/test_issue102.py` に追加。
- `.github/workflows/publish-pypi.yml`: `v*` tag + dispatch → `python -m build`
  → `twine check` → `pypa/gh-action-pypi-publish` の OIDC trusted publishing
  (`permissions: id-token: write`, environment `pypi`)。API token fallback は
  コメントで記載。
- `.github/workflows/docker-ghcr.yml`: `v*` tag + dispatch → buildx →
  `ghcr.io/kyama17/rtllink:<tag>` / `:latest` を push（`packages: write`）。
  `.dockerignore` で `.lake/` 等を除外。
- **実際の publish は未実施**: tag も認証情報も無い環境のため、workflow と
  README の手順のみを成果とする。最初の tag push 後に Actions の run を確認する。

## 6. 回帰テスト

`tests/test_issue102.py`（stdlib unittest）:
- 3 プロジェクト × 完全パイプライン（Lean が無い環境では Lean 依存 assertions を skip、
  CLI の exit code / 成果物 / manifest digest は必ず検証）。
- fixture の netlist SHA と `gen_netlists.py --check` のバイト一致。
- `examples/` と `lean/RTLLink/` が `git diff HEAD` で無変更、5 例の `gen --check` が通る。
- `pyproject.toml` のメタデータ（classifiers / urls / long_description / version 不変）。
- `.github/workflows` の 2 ファイルが存在し、OIDC / GHCR push 設定を含む。
