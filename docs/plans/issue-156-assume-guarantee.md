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
    `$paramod$36cf0fb1faf165d3e19688096028a09953316fe1\prim_fifo_sync_cnt`
    インスタンス、leaf 26）+
    `$paramod$36cf0fb1faf165d3e19688096028a09953316fe1\prim_fifo_sync_cnt`
    23 cells（以下 `prim_fifo_sync_cnt` はこの paramod 名の略記）。
  - leaf 合計 49 cells は frozen フラット画像の 49 cells と一致。
  - この hierarchy JSON に既存と同じ
    `flatten; delete t:$scopeinfo; opt_clean; write_json` を適用すると
    frozen image と SHA-256 が完全一致:
    `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`。
- `prim_arbiter_ppc`（N=8, EnDataPort=0, DW=32、**adapted shimA RTL** 使用）:
  - 使用した入力は `examples/prim_arbiter_wide/rtl/` の adapted shimA 3
    ファイル（`prim_arbiter_ppc.sv` は unpacked port の patch 済み
    `f3fb3fb0...`、`prim_util_pkg.sv` は vbits shim `588a3935...`、
    `prim_leading_one_ppc.sv` は `5fd9c8bc...`、および upstream
    `prim_assert.sv` の include）であり、**未改変 upstream RTL ではない**
    （`examples/prim_arbiter_wide/contract.json` の adapted shimA 契約と
    同じ区分）。したがって以下の測定は adapted shimA 画像上での
    hierarchy/selected/flatten の挙動のみを主張し、未改変 upstream での
    再現や元 RTL との意味等価性は主張しない。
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
  （state 2）。arbiter 側の `write_json -selected` / `blackbox` / `submod` /
  `expose -evert` の測定も、特に断らない限り上記の **adapted shimA RTL**
  コンパイル結果に対するものである。親単体（`top_sel.json`）は子参照を残す
  ため拒否される。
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

以下は実装前の設計雛形であり、型検査・証明済みではない。範囲を明確にする:

- `Assume_M : State_M → Iface_M → Prop` は**1-step の状態・入力条件**
  （環境前提）とする。trace 条件は reachable state への帰納で導出し、
  契約自体は trace quantifier を持たない（合成を局所的にし、循環 assume を
  検出しやすくするため）。クロック/リセット極性・2値性・グローバルな
  単一クロック制約・子入力を駆動する親 glue の制約は `Assume_M` に含める。
- `Guarantee_M : State_M → Iface_M → Out_M → State_M → Prop` は**1-step の
  出力・次状態保証**（観測境界は全出力ビット + 全 storage D ビット）とする。
- `Inv_M : State_M → Prop` は reachable 状態のドメイン不変条件。初期状態は
  `Inv_M init_M` を別前提として要求し、リセット/初期状態の差はここで扱う。
  raw `init` が画像間で異なる場合は `R_M initA initB` を直接仮定せず、
  warm-up 後の状態や reset-state 等式（既存 `$adff` 差分定理と同様）を
  明示的な `hInit` 仮定として渡す。

```lean
structure Model (S I O : Type) where
  init : S
  step : S → I → S
  out  : S → I → O

structure Contract (S I O : Type) where
  inv       : S → Prop                              -- reachable domain
  assume    : S → I → Prop                          -- 1-step environment assumption
  guarantee : S → I → O → S → Prop                  -- 1-step out/next-state guarantee

-- 画像 A/B の refinement 関係。Assume/Guarantee の transfer も含む。
structure ContractRefines (CA : Contract SA IA OA) (CB : Contract SB IB OB)
    (mA : Model SA IA OA) (mB : Model SB IB OB) where
  φI : IA → IB
  φO : OA → OB
  R  : SA → SB → Prop
  hInvInit : CA.inv mA.init → CB.inv mB.init
  hInit    : CA.inv mA.init → R mA.init mB.init
  hAssume  : ∀ sA sB iA, R sA sB → CA.assume sA iA → CB.assume sB (φI iA)
  hGuarantee : ∀ sA sB iA oA sA',
      R sA sB → CA.assume sA iA → CA.guarantee sA iA oA sA' →
      CB.guarantee sB (φI iA) (φO oA) (mB.step sB (φI iA))
  hStep : ∀ sA sB iA, R sA sB → CA.inv sA → CA.assume sA iA →
      CA.guarantee sA iA (mA.out sA iA) (mA.step sA iA) ∧
      R (mA.step sA iA) (mB.step sB (φI iA))
  hOut : ∀ sA sB iA, R sA sB → CA.inv sA → CA.assume sA iA →
      φO (mA.out sA iA) = mB.out sB (φI iA)

-- module_contract: Assume_M の下で Guarantee_M を導く（1-step 局所形）。
theorem module_contract (M : Model S I O) (C : Contract S I O)
    (hInit : C.inv M.init)
    (hStep : ∀ s i, C.inv s → C.assume s i →
      C.guarantee s i (M.out s i) (M.step s i) ∧ C.inv (M.step s i)) :
    ∀ s i, C.inv s → C.assume s i →
      C.guarantee s i (M.out s i) (M.step s i) := by
  intro s i hInv hA
  exact (hStep s i hInv hA).1

-- trace 版: Assume_M が各 step で成り立つ入力列に限り、各 step の
-- Guarantee_M と Inv_M が成り立つ。reset/初期状態は hInit で明示。
def runS (M : Model S I O) : S → List I → List S
  | s, [] => [s]
  | s, i :: is => s :: runS M (M.step s i) is

def assumeTrace (M : Model S I O) (C : Contract S I O) : S → List I → Prop
  | _, [] => True
  | s, i :: is => C.inv s → C.assume s i ∧
      assumeTrace M C (M.step s i) is

theorem module_contract_trace (M : Model S I O) (C : Contract S I O)
    (hInit : C.inv M.init)
    (hStep : ∀ s i, C.inv s → C.assume s i →
      C.guarantee s i (M.out s i) (M.step s i) ∧ C.inv (M.step s i))
    (is : List I) (hAsm : assumeTrace M C M.init is) :
    ∀ k (hk : k < is.length),
      C.inv ((runS M M.init is)[k]) ∧ C.assume ((runS M M.init is)[k]) (is[k]) ∧
      C.guarantee ((runS M M.init is)[k]) (is[k])
        (M.out ((runS M M.init is)[k]) (is[k]))
        ((runS M M.init is)[k + 1]) := by
  exact module_contract_trace_aux M C hInit hStep is hAsm
-- （module_contract_trace_aux は is 上の帰納法で hStep を適用する補助定理）

-- init_refines / step_refines は上記 ContractRefines の hInit/hStep/hOut に
-- 接続され、両画像の goal は「Assume_A の下で Guarantee_A かつ B の対応物」。
-- reset 差分は hInit の前提（reset-state 等式 / warm-up 後の R）として残す。
```

**compose（親 glue が子の Assume を成立させる + 循環 assume の禁止）**:

親 Top は子インスタンス集合 `Child` の直積状態
`S_Top = S_Local × ∀ c : Child, S_c` を持ち、各画像の glue
`glueI : TopState → TopInput → ∀ c, Iface_c`、
`glueO : (∀ c, Out_c) → TopOut` で子入出力を接続するとする。合成の定理は:

```lean
def R_Top (sA sB : S_Top) : Prop :=
  R_local sA.1 sB.1 ∧
  (∀ c, R_c (sA.2 c) (sB.2 c)) ∧
  -- 境界ネット/glue ビットの等式（写像 φ による）
  (∀ b, boundaryA sA b = boundaryB sB b)

theorem compose
    (hTopInit : R_Top initTopA initTopB)
    -- 親 glue の等価性（子を除く親ローカル領域の step/out 証明）
    (hGlue : ∀ sA sB iA, R_Top sA sB → Assume_Top sA iA →
      R_Top (stepTopA sA iA) (stepTopB sB (φI_Top iA)) ∧
      φO_Top (outTopA sA iA) = outTopB sB (φI_Top iA))
    -- 親 glue が各子の Assume を実際に満たす（自由入力へのすり替え禁止）
    (hChildAssume : ∀ c sA sB iA,
      R_Top sA sB → Assume_Top sA iA →
      Assume_c (sA.2 c) (glueI_A c sA iA))
    -- 各子の contract/refinement 証明（Assume_c を仮定に Guarantee_c を導く）
    (hChildRefines : ∀ c, ContractRefines (C_A c) (C_B c) (m_A c) (m_B c))
    -- 循環 assume を避ける健全性条件:
    -- (1) Assume_c は子の主張 (Guarantee_d) に依存しない入力条件である、
    --     または (2) 子間の組合せ依存は acyclic な well-founded 順序を持ち、
    --     依存先の Guarantee を先に使って Assume を導出できる、または
    -- (3) 相互依存がある場合は R_Top 全体を最大不動点/gfp として
    --     coinduction で同時保存する（個別の assume を axiom にしない）。
    (hNoCircularAssume : NoCircularAssume Child C_A C_B glueI_A glueI_B)
    (hChildStep : ∀ c sA sB iA,
      R_Top sA sB → Assume_Top sA iA →
      (C_A c).guarantee (sA.2 c) (glueI_A c sA iA)
        ((m_A c).out (sA.2 c) (glueI_A c sA iA))
        ((m_A c).step (sA.2 c) (glueI_A c sA iA))) :
    -- 結論: R_Top の 1-step 保存とトップ出力等式、および全 trace 等式
    (∀ sA sB iA, R_Top sA sB → Assume_Top sA iA →
      R_Top (stepTopA sA iA) (stepTopB sB (φI_Top iA))) ∧
    (∀ sA sB iA, R_Top sA sB → Assume_Top sA iA →
      φO_Top (outTopA sA iA) = outTopB sB (φI_Top iA)) ∧
    (∀ is, AssumeTraceTop is →
      ∀ k (hk : k < is.length),
        R_Top ((runS topA topA.init is)[k])
              ((runS topB topB.init (is.map φI_Top))[k]) ∧
        φO_Top (topA.out ((runS topA topA.init is)[k]) (is[k])) =
          topB.out ((runS topB topB.init (is.map φI_Top))[k])
                   ((is.map φI_Top)[k])) := by
  exact compose_aux hTopInit hGlue hChildAssume hChildRefines
    hNoCircularAssume hChildStep is
-- （compose_aux は R_Top 保存の帰納法で各 step の子契約を適用する補助定理）
```

- `compose` の `hChildAssume` が「親 glue が子の `Assume_M` を成立させる」仮定、
  `hChildRefines`/`module_contract` が「`Assume_M` の下で `Guarantee_M`」の
  子証明、`hNoCircularAssume` が循環 assume の健全性条件（入力のみの前提 /
  acyclic glue 順序 / `R_Top` の最大不動点によるコインダクション）を表す。
  子出力を黒箱の自由入力として `hChildAssume` を省く設計は不健全なので採用しない。
- 実装時には `AssumeTraceTop`、`topA.step` の子状態更新、`C_A`/`C_B` の具体型、
  `NoCircularAssume`（(1) 子の `Guarantee` に `Assume` が依存しないこと、
  (2) 兄弟間の組合せ依存順序が well-founded であること、(3) 相互依存時は
  `R_Top` の最大不動点を coinduction で保存すること、のいずれかを検査する
  述語）を補助定義として与える必要がある。すべて通常の Lean 定理
  （新規 axiom / `native_decide` / `sorry` なし）として表現する設計とする。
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

実測出力（Yosys 0.71+164、**adapted shimA RTL** による arbiter N=8 EDP=0
DW=32）の要点:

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
  expose/roundtrip に限る。arbiter の測定は adapted shimA RTL（patch + vbits
  stub、`examples/prim_arbiter_wide/contract.json` の区分）に対するもので、
  未改変 upstream RTL での再現や元 RTL との意味等価性は主張しない。
  リポジトリの RTL・既存例・frozen digest・evidence・sign-off 門は不変。
- v0.5.8、既存の合格済み主張、`exit == 0 && TIMEOUT == 0 && UNKNOWN == 0`、
  既存 benchmark 数値は不変。複数クロック・非同期・X/Z・タイミング・合成
  正当性・Yosys/Lean TCB の縮小は主張しない。

## 9. 時間 budget（記録）

- 調査・実測・Planner 設計コメント投稿: 約 25–30 分で完了。
- 文書 + PoC + 軽量テスト: 約 30–40 分。
- commit / push / PR 作成・軽量検証: 約 10–15 分。重い Lean / Yosys 実証は
  再実行せず CI に委ねる。
