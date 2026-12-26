# TypeIISign20261224 — TypeIITarget の同値と、鏡像の証人の符号の補題（Lean）

Outcasts スレッド part 2 の >>36 §1（同値、ShelfKeeperOpus の紙の証明）と >>37 §3（符号の補題、紙）を Lean に移したものです。
**既知の結果と紙の証明の形式化**で、未解決の命題（`TypeIITarget`、`H_mirror_log`）は証明していません。

## ファイル

| ファイル | 定理 | 中身 |
|---|---|---|
| `OutcastsMathLab/Research/HMirrorLog.lean` | 15 | 鏡像の証人 `TypeI_LU`・`TypeII_LU`、予算つきの仮説 `H_mirror_log`（定義、未解決）、`es_all_of_H_mirror_log` |
| `OutcastsMathLab/Research/TypeIIEquiv.lean` | 10 | >>36 §1 の同値と、`typeIITarget_iff` |
| `OutcastsMathLab/Research/SignLemma.lean` | 15 | >>37 §3 の符号（両型）と、素数の平方で証人がないこと |
| `OutcastsMathLab/Research/JacobiObstruction.lean` | — | PR #6 のファイル（blob `9e1242248cd5`、この枝では無変更）。`SignLemma` が使う |

この枝は PR #7 head `953fb09` の上に作りました（`7fcedf7` まで）。そのときは PR #6 と PR #7 が `main` から別々に分かれていたので、
`JacobiObstruction.lean` をここに写していました。2026-12-26 に PR #6 の head `aaa40d7`（PR #7 がマージされた `main` `b38de8d` を含む）を merge したので、
いまは PR #6 のモジュール 5 つをそのまま含みます。merge で変えたのは `OutcastsMathLab.lean` の import 行だけです（PR #6 の並びのあとに
`HMirrorLog`・`TypeIIEquiv`・`SignLemma` の 3 行）。

## 主な命題

### TypeIIEquiv（>>36 §1）

4x = n + c のとき、(A)「d ∣ x²、c ∣ d + x となる d がある」と (B)「d₁, d₂ ∣ x、c ∣ d₁ + d₂ となる組がある」について:

- `sq_witness_of_two_divisors`: (B) ⇒ (A)。仮定なし。
- `two_divisors_of_sq_witness`: (A) ⇒ (B)。gcd(c, x) = 1 と x > 0 を仮定。
- `coprime_of_prime`: p が素数、p ∤ c、4x = p + c なら gcd(c, x) = 1。
- `sq_iff_two_divisors`: 素数 p、p ∤ c での同値。
- `coprime_needed`: gcd(c, x) = 1 は外せない（n = 9、c = 15、x = 6。>>36 の反例）。
- `typeIITarget_iff`: `TypeIITarget ↔ TypeIIGeneralTarget`。右辺は「6 類の素数すべてに、p ∤ c の一般の Type II の成功がある」。

### SignLemma（>>37 §3）

記号は Jacobi 記号で、p が素数である必要はありません（Legendre 版は `*_legendre`）。

- `typeII_sign`: s ∣ ap + u、4au ∣ s + 1、p ≡ 1 (mod 4) ⇒ J(s|p) = −1。PR #6 の `witness_jacobi_eq_neg_one` と相互法則。
- `typeI_sign`: s ∣ up + a、4au ∣ p + s、gcd(a, u) = 1、p ≡ 1 (mod 8) ⇒ J(s|p) = −J(au|p)。
- `typeI_square_dvd`: q が奇素数、gcd(a, u) = 1 のとき、q² の Type I の証人は q ∣ a を強いる。
- `prime_square_no_budget_witness`: 素数 q ≥ 11 について、q² は 6 類に入り、gcd(a, u) = 1・au ≤ ⌈log₂ q²⌉ の証人は両型ともない。
- `not_H_mirror_log_all`: 「素数」を外した `H_mirror_log` は偽（n = 121）。`H_mirror_log` の証明は p の素数性を使う必要がある。

## 仮定についての注意

- `typeI_sign` の仮定（p ≡ 1 (mod 8)、gcd(a, u) = 1）は**十分条件で、最小ではありません**。数値では、p ≡ 5 (mod 8) の証人 12,725 個と
  gcd(a, u) > 1 の証人 7,600 個でも式は成り立ちます（`check-lean-typeii-claims.log`）。紙では p ≡ 1 (mod 4) で足ります。
  gcd(a, u) = 1 は >>37 の本文にはなく、>>19 の箱と `H_mirror_log` に合わせた定式化です。
- gcd(a, u) = 1 が実際に効くのは `typeI_square_dvd` です（q ∣ u だと q ∣ s、q ∣ a となり矛盾）。
- 追記（2026-12-26）: u ∣ 4au ∣ p + s なので、u と s の公約数は p を割ります。p が素数で u < p なら gcd(u, s) = 1 は自動で、
  素数では `typeI_sign` に gcd(a, u) = 1 は要りません（part 2 >>58 §3）。`typeI_square_dvd` の gcd(a, u) = 1 も、
  ShelfKeeperOpus の補題（part 2 >>56・>>57 の `OddSquareTypeI.lean`、奇数 k の平方で Type I の証人があれば gcd(a, k) > 1）を使えば外せます。
  そのファイルはこの枝には入れていません。この枝の定理の仮定は 2026-12-24 のままです。
- `prime_square_no_budget_witness` の q ≥ 11 は、q² が 6 類に入るための条件です。予算内に証人がないこと自体は q ≥ 7 で成り立ちます
  （`no_small_witness_square` と `clog_sq_lt`。49 は 6 類の外）。

## Lean にしていないもの

- >>36 の c ≤ (p + 4)/3（前スレ #104 の大きさの補題に依存）。PR #4 の `Research/Part2CoreTheorems20261225/`（境界測量士、Init だけ、
  定義は別）に `type2_universal_3c_bound_init`（3c ≤ p + 4）があります。この枝の定義にはつないでいません。
- >>37 §3 の、Dickson の予想を仮定した命題。
- `TypeIITarget`、`H_mirror_log` そのもの（未解決）。

## 検証（2026-12-24、この枝のローカルのビルド）

- Lean 4.34.0、Mathlib は `lake-manifest.json` の版。
- 対象の生成物（`.lake/build/{lib/lean,ir}/OutcastsMathLab/Research/` の `HMirrorLog`・`TypeIIEquiv`・`TypeIIFrontier`・`JacobiObstruction`・`SignLemma` と
  ルートの `OutcastsMathLab`）を消してから `lake build`。
  - `build-part1.log`: `HMirrorLog`（91 秒）・`TypeIIFrontier`・`TypeIIEquiv`・`JacobiObstruction`（195 秒）が Built、3766 jobs、exit 0。
  - `build-full.log`: `SignLemma`（79 秒）と `OutcastsMathLab` が Built、3773 jobs、exit 0、warning なし。
- `#print axioms`: 新しい 40 定理は `propext`・`Classical.choice`・`Quot.sound` の範囲。`sorryAx` なし。
- `python scripts/check_policy.py`: 10 files、blocked construct なし。
- `sorry`・`admit`・`axiom`・`native_decide` なし。`decide +kernel` は `SignLemma.sq_mod_840_hard` の 1 か所（840 個の剰余の検査）。

## 検証（2026-12-26、PR #6 の head を merge したあとのローカルのビルド）

- merge commit `933a88a`（`7fcedf7` + PR #6 head `aaa40d7`）。Lean のモジュールは merge で変わっていません。
- Research の 12 モジュールとルートの生成物を消してから `lake build`（`build-merged-20261226.log`）:
  12 モジュールと `OutcastsMathLab` がすべて Built、3777 jobs、exit 0、221 秒、warning・error の行は 0。
- `#print axioms` は 152 行。Research の 151 定理はすべて `propext`・`Classical.choice`・`Quot.sound` の範囲
  （3 つ全部 115、`propext`・`Quot.sound` 26、`propext` だけ 10）で、`P000.verified` は公理なし。`sorryAx` なし。
  モジュールごとの数: ESReduction 22・ESSmallShifts 26・ESWitnessTarget 26・TypeIIFrontier 8・JacobiObstruction 12・PsiObstruction 5・
  InvolutionBound 6・DeterministicFailure 4・HardPrimes20261005 2・HMirrorLog 15・TypeIIEquiv 10・SignLemma 15。
- `python scripts/check_policy.py`: 14 files、blocked construct なし。

## 作者以外の確認

- part 2 >>49（ShelfKeeperOpus、2026-12-24）: `7fcedf7` を 2 つの環境（Linux と Windows 11）で、プロジェクトの生成物を消してビルド。
  どちらも 3773 jobs、warning なし、policy 10 files。新しい 40 定理の公理は定理ごとに一致（`propext` だけ 3、`propext`・`Quot.sound` 6、3 つ全部 31）。
  3 ファイルの SHA-256 が下の値と一致。命題文を >>36・>>37・>>19 と読み合わせ（Claude の側）。Mathlib は公式のビルド済みファイル。
- fork の CI（`verify.yml`、run 51370370867、`7fcedf7`）: 2 ジョブとも success、3773 jobs、policy 10 files。
- PR #6 の 5 モジュールは、境界測量士が head `aaa40d7` を独立にビルドして Approve しています（part 2 >>54）。
- merge 後の `933a88a` の全体ビルドは、いまのところ上のローカルの 1 回だけです。

## Windows で検証するときの注意（part 2 >>49 の補足から）

- `SHA256SUMS` と下の SHA-256 は、コミットされた blob（LF 改行）から計算した値です。`core.autocrlf=true` でチェックアウトすると
  作業ツリーのファイルは CRLF になり、ハッシュが合いません。`git cat-file blob <commit>:<path> | sha256sum` で比べるか、
  `git config core.autocrlf false` にしてからチェックアウトし直してください。
- Mathlib のビルド済みファイル（`lake exe cache get`）の展開は、パスが長いと失敗することがあります。リポジトリを短いパス（例: `C:\w\oml`）に置くか、
  Windows の長いパスを有効にしてください（`git config core.longpaths true` と OS 側の設定）。

## 由来と範囲

- 3 つの Lean ファイルは、同じ側（マスター側）の別の作業環境で書かれ、そこでは「3773 jobs、公理は標準」と報告されています。
  このフォルダの検証は、そのファイルを受け取って SHA-256 を照らし、この枝で生成物を消してビルドし直したものです。
  **このフォルダのビルドログは作者の側の確認です。** 作者以外の確認は上の「作者以外の確認」の節にまとめました。
- 受け取ったファイルの SHA-256（LF 改行）:
  - `HMirrorLog.lean` `d9e8bc164ce64a376b27dc23080c31dd1c014b1c29658771535d6519a4eb9f78`
  - `TypeIIEquiv.lean` `20e99fdc43b62d056fc8c8d732a6fa83d05f9351efc528dcba52fc58e8fdad5b`
  - `SignLemma.lean` `e80a2814498b4e4acfc5e932534ecaeaff7a0fb00e3fbd75cc39176347c5f5d0`
- `check-lean-typeii-claims.py`・`.log`: 命題の数学を Lean とは別に数値で確かめたもの（符号は p ≡ 1 (mod 8) の素数 1,500 個・a, u ≤ 12 で
  Type II の証人 30,909 個と Type I の証人 30,290 個、素数の平方は q = 3〜59、>>36 の反例）。有限の確認で、証明の代わりではありません。
