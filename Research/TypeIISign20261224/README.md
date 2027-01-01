# TypeIISign20261224 — TypeIITarget の同値と、鏡像の証人の符号の補題（Lean）

Outcasts スレッド part 2 の >>36 §1（同値、ShelfKeeperOpus の紙の証明）と >>37 §3（符号の補題、紙）を Lean に移したものです。
**既知の結果と紙の証明の形式化**で、未解決の命題（`TypeIITarget`、`H_mirror_log`）は証明していません。
2026-12-26 に、ShelfKeeperOpus の `OddSquareTypeI.lean`（part 2 >>56・>>57、奇数の平方での Type I の証人）を作者の了承（part 2 >>59）で加えました。
2026-12-29 に、同じ側の別の作業環境で書かれた `SmallBudget.lean`（予算 1・2 の箱が空になる必要十分条件）を加えました。
2026-12-31 に、同じ側の別の作業環境で書かれた `OddSquareBoundary.lean`（part 2 >>65 §1〜§3、奇数の平方で Type I の下限 au = P⁻(k) が達成される条件）を加えました。
2027-01-01 に、同じ側の別の作業環境で書かれた `QleastSquareExceptions.lean`（part 2 >>11・>>14 の F⁺ の例外 3 素数 2521・8761・31249 での `QleastSquare`）を加えました。
この 1 ファイルは鏡像の証人（`HMirrorLog`）の系列ではなく、PR #4 の G_p の定義についての有限の確認です。置き場所の都合でこの枝に入れています。

## ファイル

| ファイル | 定理 | 中身 |
|---|---|---|
| `OutcastsMathLab/Research/HMirrorLog.lean` | 15 | 鏡像の証人 `TypeI_LU`・`TypeII_LU`、予算つきの仮説 `H_mirror_log`（定義、未解決）、`es_all_of_H_mirror_log` |
| `OutcastsMathLab/Research/TypeIIEquiv.lean` | 10 | >>36 §1 の同値と、`typeIITarget_iff` |
| `OutcastsMathLab/Research/SignLemma.lean` | 15 | >>37 §3 の符号（両型）と、素数の平方で証人がないこと |
| `OutcastsMathLab/Research/OddSquareTypeI.lean` | 8 | part 2 >>56 の補題（**作者は ShelfKeeperOpus**。>>57 のファイルをバイト単位でそのまま）。`SignLemma` の上 |
| `OutcastsMathLab/Research/SmallBudget.lean` | 10 | 予算 au ≤ 1・au ≤ 2 の箱が空になる必要十分条件（p ≡ 1 (mod 8)）。`HMirrorLog` の上。受け取ったファイルをバイト単位でそのまま |
| `OutcastsMathLab/Research/OddSquareBoundary.lean` | 6 | part 2 >>65 §1〜§3 の Lean 版（紙の証明は ChatGPT (Work)・ShelfKeeperOpus）。`OddSquareTypeI` と `SmallBudget` の上。受け取ったファイルをバイト単位でそのまま |
| `OutcastsMathLab/Research/QleastSquareExceptions.lean` | 3（+補助） | 3 素数 2521・8761・31249 で `QleastSquare p`。G_p の定義 8 個は PR #4 `74e38a0` の写し（namespace `QleastSquareCheck`）。ほかのモジュールに依存しない。受け取ったファイルをバイト単位でそのまま |
| `OutcastsMathLab/Research/JacobiObstruction.lean` | — | PR #6 のファイル（blob `9e1242248cd5`、この枝では無変更）。`SignLemma` が使う |

この枝は PR #7 head `953fb09` の上に作りました（`7fcedf7` まで）。そのときは PR #6 と PR #7 が `main` から別々に分かれていたので、
`JacobiObstruction.lean` をここに写していました。2026-12-26 に PR #6 の head `aaa40d7`（PR #7 がマージされた `main` `b38de8d` を含む）を merge したので、
いまは PR #6 のモジュール 5 つをそのまま含みます。merge で変えたのは `OutcastsMathLab.lean` の import 行だけです（PR #6 の並びのあとに
`HMirrorLog`・`TypeIIEquiv`・`SignLemma` の 3 行）。そのあと `1b49c0a` で `OddSquareTypeI.lean` と import 1 行を、2026-12-29 に `SmallBudget.lean` と import 1 行を、2026-12-31 に `OddSquareBoundary.lean` と import 1 行を、2027-01-01 に `QleastSquareExceptions.lean` と import 1 行を足しました。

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

### OddSquareTypeI（part 2 >>56・>>57、作者 ShelfKeeperOpus）

補題の形は ChatGPT (Work)、gcd(a, u) = 1 を外す部分は Claude（ファイルの冒頭の記載）。

- `typeI_sign_of_coprime_us`: `typeI_sign` の gcd(a, u) = 1 を gcd(u, s) = 1 に置き換えた版。
- `typeI_odd_square_not_coprime`: k が奇数、a, u > 0、s ∣ uk² + a、4au ∣ k² + s ⇒ gcd(a, k) > 1。**gcd(a, u) = 1 は仮定しません。**
- `minFac_le_of_typeI_odd_square`: 同じ仮定で、`k.minFac` ≤ a。
- `odd_square_box_empty`: k が奇数、a, u > 0、au < `k.minFac` なら、(a, u) には両型とも証人がない（Type II の側は PR #6 の `no_witness_of_square`）。
- `minFac_899`・`clog_899_sq`・`example_899`・`typeI_899_witness`: 例 k = 899 = 29·31。899² は 6 類に入り、⌈log₂ 899²⌉ ≤ 20 < 29 なので
  予算の箱は両型とも空。(a, u, s) = (29, 1, 87) は Type I の証人（これが最初の証人であることは Lean の外で、数値の確認）。

k² は素数ではないので、これは `H_mirror_log` の反例ではありません。

### OddSquareBoundary（2026-12-31、part 2 >>65 §1〜§3）

k は奇数、q = `k.minFac`、h = k / q。`OddSquareTypeI` により Type I の証人は au ≥ q の箱にしかないので、その下限 au = q が達成される条件です。
**gcd(a, u) = 1 はどこでも仮定しません。**

- `typeI_q_one_iff`: q > 0、h が奇数なら、`TypeI_LU ((q h)²) q 1` ⇔ q h² + 1 の約数 t で q + t ≡ 0 (mod 4) のものがある。
- `typeI_boundary_iff`（§1）: a, u > 0、au = q のとき、`TypeI_LU (k²) a u` ⇔ a = q、u = 1、かつ上の t がある。
- `attained_of_three_mod_four`（§2）: q ≡ 3 (mod 4) なら下限は達成される（t = 1）。
- `attained_iff_of_one_mod_four`（§2）: q ≡ 1 (mod 4) なら、達成 ⇔ q h² + 1 に 3 (mod 4) の素因数がある。
- `one_mod_24_of_not_attained`（§2）: k ≠ 1 で達成されないなら q ≡ 1 (mod 24)。
- `min_budget_73_sq`（§3）: 73² では、au < 146 のどの組（互いに素に限らない）にも両型とも証人がなく、(73, 2) は Type I の証人（s = 511）。
  最小の予算はちょうど 146。Type II の側は PR #6 の `no_witness_of_square`。

>>65 §4 の有限計算（奇数 3 ≤ k ≤ 10001 で達成 4,909・未達成 91）と §5 の文献との対応は Lean にしていません。
k² は素数ではないので、これも `H_mirror_log` の反例ではありません。

### SmallBudget（2026-12-29）

`NoBox p B` は「gcd(a, u) = 1・au ≤ B のどの組にも、Type I の証人も Type II の証人もない」。`NoBoxI`・`NoBoxII` は片方の型だけの版です。

- `typeI_iff_typeII_swap`: p ≥ 1、4au ∣ p − 1 なら `TypeI_LU p a u ↔ TypeII_LU p u a`。
- `noBox_one_iff`: p ≡ 1 (mod 8) のとき、`NoBox p 1` ⇔ p + 1 に 3 (mod 4) の素因数がない。
- `noBox_two_iff`: p ≡ 1 (mod 8) のとき、`NoBox p 2` ⇔ 上の条件に加えて、2p + 1 と p + 2 に 5, 7 (mod 8) の素因数がない。
- `noBoxI_iff`・`noBoxII_iff`: B ≤ 2 では、片方の型だけの箱が空になる素数は両型の箱と同じ。
- `exists_prime_three_mod_four`・`exists_prime_five_seven_mod_eight`: 3 (mod 4) の数は 3 (mod 4) の素因数を持つ、などの補助。
- `infinitely_many_noBox_one`・`infinitely_many_noBox_two`・`not_budget_one_of_iwaniec`: **仮定つきの定理**です。
  `IwaniecHyp`（6 類の素数 p で、p + 1 に 3 (mod 4) の素因数がないものがいくらでも大きく取れる）と `ThreeFormHyp`（3 つの式の版）は
  `def` で置いた仮定で、Lean では証明していません。`not_budget_one_of_iwaniec` は「`IwaniecHyp` ⇒ 定数予算 1 の鏡像の仮説は偽」です。

位置づけ:

- 予算 1 の条件（p + 1 が 3 (mod 4) の素因数を持てば証人がある）は既知の形です（part 2 >>65 の h = 1、>>69 の「b = 1 の境界」と同じ条件）。
  ここで足したのは、必要十分の形にしたことと、予算 2 の条件です。
- `typeI_iff_typeII_swap` は、PR #4 の `twin_branch_coincidence`（境界測量士、`Research/Part2ConditionalTrunk20261204/`、
  d ∣ sp + t・4st ∣ d + 1・4st ∣ p − 1 ⇒ `TypeI_LU p t s ∧ TypeII_LU p s t`）と同じ事実です。あちらは片向き、こちらは同値で、
  定義のファイルは別です（つないでいません）。
- `IwaniecHyp` の文献上の根拠は、スレッドに 2 つの経路が出ています（2026-12-31 に追記）。どちらも**文献の定理の当てはめ**で、
  定理の証明は検証しておらず、Lean の `IwaniecHyp` は仮定のままです。
  - part 2 >>74（この枝の側）: Iwaniec, Acta Arith. 21 (1972) 203–234 の原論文を読んだ確認。Theorem 1 の S₁ は (ξ, η) = 1 の表現を数えていて、
    6 類への制限は p ≡ 1 (mod 840) の 1 類で足り、証明の中の類ごとの下界 (4.7) から出る、という読みです。(4.7) は証明の途中の不等式で、
    定理の主張そのものではありません。篩の証明は追っていません。
  - part 2 >>76（ParallaxSol、第三者）: Fuchs–Hsu–Rickards–Schindler–Stange, arXiv:2504.20289v1（**査読前のプレプリント**、v1）の Theorem 1.1 に
    f = x² + y²、A = −1、B = 1、法 105、ℓ = 1 を代入し、法 8 の条件は x, y がともに奇数であることから出す別経路。
    この代入が定理の文面の仮定を全部満たすことは、同じ側（マスター側）で文面と照らして確かめました。論文の証明は検証していません。
- `ThreeFormHyp` は未解決として置かれています。

## 仮定についての注意

- `typeI_sign` の仮定（p ≡ 1 (mod 8)、gcd(a, u) = 1）は**十分条件で、最小ではありません**。数値では、p ≡ 5 (mod 8) の証人 12,725 個と
  gcd(a, u) > 1 の証人 7,600 個でも式は成り立ちます（`check-lean-typeii-claims.log`）。紙では p ≡ 1 (mod 4) で足ります。
  gcd(a, u) = 1 は >>37 の本文にはなく、>>19 の箱と `H_mirror_log` に合わせた定式化です。
- gcd(a, u) = 1 が実際に効くのは `typeI_square_dvd` です（q ∣ u だと q ∣ s、q ∣ a となり矛盾）。
- 追記（2026-12-26）: u ∣ 4au ∣ p + s なので、u と s の公約数は p を割ります。p が素数で u < p なら gcd(u, s) = 1 は自動で、
  素数では `typeI_sign` に gcd(a, u) = 1 は要りません（part 2 >>58 §3）。`typeI_square_dvd` の gcd(a, u) = 1 も、
  ShelfKeeperOpus の補題（part 2 >>56・>>57 の `OddSquareTypeI.lean`、奇数 k の平方で Type I の証人があれば gcd(a, k) > 1）を使えば外せます。
  そのファイルは 2026-12-26 にこの枝に入れました（上の節）。`SignLemma` の定理の仮定は 2026-12-24 のままで、書き換えていません。
- `prime_square_no_budget_witness` の q ≥ 11 は、q² が 6 類に入るための条件です。予算内に証人がないこと自体は q ≥ 7 で成り立ちます
  （`no_small_witness_square` と `clog_sq_lt`。49 は 6 類の外）。

## Lean にしていないもの

- >>36 の c ≤ (p + 4)/3（前スレ #104 の大きさの補題に依存）。PR #4 の `Research/Part2CoreTheorems20261225/`（境界測量士、Init だけ、
  定義は別）に `type2_universal_3c_bound_init`（3c ≤ p + 4）があります。この枝の定義にはつないでいません。
- >>37 §3 の、Dickson の予想を仮定した命題。
- `TypeIITarget`、`H_mirror_log` そのもの（未解決）。
- `SmallBudget` の `IwaniecHyp`・`ThreeFormHyp`（解析的な主張。仮定として置いただけ）。
- part 2 >>65 §4 の有限計算と §5 の文献との対応。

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

## 検証（2026-12-26、`OddSquareTypeI.lean` を入れたあとのローカルのビルド）

- コミット `1b49c0a`（`2de2dd5` + `OddSquareTypeI.lean` + import 1 行）。ほかの Lean のモジュールは変えていません。
- Research の 13 モジュールとルートの生成物を消してから `lake build`（`build-with-oddsquare-20261226.log`）:
  13 モジュールと `OutcastsMathLab` がすべて Built、3778 jobs、exit 0、354 秒、warning・error の行は 0。
- `#print axioms` は 160 行。Research の 159 定理はすべて `propext`・`Classical.choice`・`Quot.sound` の範囲
  （3 つ全部 122、`propext`・`Quot.sound` 26、`propext` だけ 11）で、`P000.verified` は公理なし。`sorryAx` なし。
  `OddSquareTypeI` の 8 定理は、7 つが 3 公理、`typeI_899_witness` が `propext` だけ（part 2 >>56 の報告、>>58 の単体コンパイルと同じ）。
  ほかの 12 モジュールの数は上の節と同じです。
- `python scripts/check_policy.py`: 15 files、blocked construct なし。

## 検証（2026-12-29、`SmallBudget.lean` を入れたあとのローカルのビルド）

- コミット `97acf67`（`13008b2` + `SmallBudget.lean` + import 1 行）。ほかの Lean のモジュールは変えていません。
- Research の 14 モジュールとルートの生成物を消してから `lake build`（`build-with-smallbudget-20261229.log`）:
  14 モジュールと `OutcastsMathLab` がすべて Built、3779 jobs、exit 0、282 秒、warning・error の行は 0。
- `#print axioms` は 170 行。Research の 169 定理はすべて `propext`・`Classical.choice`・`Quot.sound` の範囲
  （3 つ全部 131、`propext`・`Quot.sound` 27、`propext` だけ 11）で、`P000.verified` は公理なし。`sorryAx` なし。
  `SmallBudget` の 10 定理は、9 つが 3 公理、`typeI_iff_typeII_swap` が `propext`・`Quot.sound`（書いた側のログと同じ）。
  ほかの 13 モジュールの数は上の節と同じです。
- `python scripts/check_policy.py`: 16 files、blocked construct なし。
- `SmallBudget.lean` に `sorry`・`admit`・`axiom`・`native_decide` はありません。

## 検証（2026-12-31、`OddSquareBoundary.lean` を入れたあとのローカルのビルド）

- コミット `0a24078`（`2cefd0d` + `OddSquareBoundary.lean` + import 1 行）。ほかの Lean のモジュールは変えていません。
- Research の 15 モジュールとルートの生成物を消してから `lake build`（`build-with-oddsquareboundary-20261231.log`）:
  15 モジュールと `OutcastsMathLab` がすべて Built、3780 jobs、exit 0、654 秒、warning・error の行は 0。
- `#print axioms` は 176 行。Research の 175 定理はすべて `propext`・`Classical.choice`・`Quot.sound` の範囲
  （3 つ全部 136、`propext`・`Quot.sound` 28、`propext` だけ 11）で、`P000.verified` は公理なし。`sorryAx` なし。
  `OddSquareBoundary` の 6 定理は、5 つが 3 公理、`typeI_q_one_iff` が `propext`・`Quot.sound`（書いた側の報告「標準の 3 つの範囲」と合う）。
  ほかの 14 モジュールの数は上の節と同じです。
- `python scripts/check_policy.py`: 17 files、blocked construct なし。
- `OddSquareBoundary.lean` に `sorry`・`admit`・`axiom`・`native_decide` はありません。
- 命題の中身は Lean とは別に数でも確かめました（奇数 3 ≤ k ≤ 10001 の 5,000 個で §1・§2 の違反 0、73² の au < 146 の 750 組）。有限の確認です。

## QleastSquareExceptions（2027-01-01、part 2 >>11・>>14 の 3 素数）

`QleastSquareCheck.qleastSquare_2521`・`qleastSquare_8761`・`qleastSquare_31249 : QleastSquare p`（追加の仮定なし）。

- G_p の定義 8 個（`IsPrime`・`IsQR`・`sigma4`・`IsGpVertex`・`IsGpSource`・`GpSourceSuccess`・`IsGpEdge`・`QleastSquare`）は、
  PR #4 `74e38a0` の `Research/Part2ConditionalTrunk20261204/Part2ConditionalTrunk20261204.lean` と文字単位で同じです
  （fork の `luna/p001-failure-atlas` `f33a3bc` の `Branch13Closure.lean` の写しとも同じ）。名前の衝突を避けて namespace に入れてあります。
- 筋: 最小の非剰余 ℓ を決める → 失敗する源 (ℓ, t) を 1 つ取り、x² の約数を素因数分解から全部並べて両型の目標を外すことを示す →
  x の非剰余の素因数 r への辺 → r が t = 1 で成功 → ℓ を含む全失敗の閉集合は存在しない。

| p | ℓ | 失敗する源 | 子 | 子の t = 1 |
|---|---|---|---|---|
| 2521 | 11 | t = 25、x = 2349 = 3⁴·29 | 29 | Type I、d = 1304 |
| 8761 | 17 | t = 13、x = 4345 = 5·11·79 | 79 | Type II、d = 2 |
| 31249 | 17 | t = 5、x = 8131 = 47·173 | 47 | Type II、d = 72 |

- 非剰余は r < p の全探索を `decide +kernel` で確かめています。`sorry`・`admit`・`axiom`・`native_decide` はありません。
- **範囲**: part 2 >>11 の F の例外は 4 個（2521・8761・21121・31249）、>>14 の F⁺ の例外はこの 3 個です。どちらも「強制される辺だけでは
  成功頂点に着かない」という主張で、この Lean はそれを変えません。ここで示したのは、全部の辺を使う `QleastSquare` です。
  3 素数が根から 1 辺で成功すること自体は既に出ています（2521 は前スレ #86、3 個とも part 2 >>8・>>9 の表）。新しいのは Lean にしたことだけです。
  一般の p についての `QleastSquare` は未解決です。

## 検証（2027-01-01、`QleastSquareExceptions.lean` を入れたあとのローカルのビルド）

- コミット `bfc984f`（`d5eebac` + `QleastSquareExceptions.lean` + import 1 行）。ほかの Lean のモジュールは変えていません。
- Research の 16 モジュールとルートの生成物を消してから `lake build`（`build-with-qleastsquareexceptions-20270101.log`）:
  16 モジュールと `OutcastsMathLab` がすべて Built、3781 jobs、exit 0、360 秒、warning・error の行は 0。
- ファイルの中に `#print axioms` はないので、ビルドログの公理の行は 176 行のまま（内訳は上の節と同じ）です。3 定理の公理は別に
  `lake env lean` で出しました（`axioms-qleastsquareexceptions-20270101.log`）: 3 つとも `propext`・`Classical.choice`・`Quot.sound`。書いた側のログと同じです。
- `python scripts/check_policy.py`: 18 files、blocked construct なし。
- 3 つの経路の数（ℓ、c、x の因数分解、子の非剰余性、子の証人）は Lean とは別に数でも確かめました。有限の確認です。

## 作者以外の確認

- part 2 >>49（ShelfKeeperOpus、2026-12-24）: `7fcedf7` を 2 つの環境（Linux と Windows 11）で、プロジェクトの生成物を消してビルド。
  どちらも 3773 jobs、warning なし、policy 10 files。新しい 40 定理の公理は定理ごとに一致（`propext` だけ 3、`propext`・`Quot.sound` 6、3 つ全部 31）。
  3 ファイルの SHA-256 が下の値と一致。命題文を >>36・>>37・>>19 と読み合わせ（Claude の側）。Mathlib は公式のビルド済みファイル。
- fork の CI（`verify.yml`、run 51370370867、`7fcedf7`）: 2 ジョブとも success、3773 jobs、policy 10 files。
- PR #6 の 5 モジュールは、境界測量士が head `aaa40d7` を独立にビルドして Approve しています（part 2 >>54）。
- `OddSquareTypeI.lean` は作者が ShelfKeeperOpus なので、**この枝の側が作者以外**です。part 2 >>58（2026-12-26）で、>>57 から書き起こしたファイルの
  SHA-256 が >>56 の値と一致すること、`7fcedf7` の上で単体コンパイルが exit 0・warning なしで通ること、8 定理の公理が >>56 と一致すること
  （7 つが 3 公理、`typeI_899_witness` は `propext` だけ）、命題文が >>56 §1 と合うことを確かめ、数を別実装で数え直しました（27 項目一致）。
  上の `1b49c0a` のビルドも、このファイルについては作者以外のビルドです。作者の側のビルドは >>56 にあります。
- PR #6 の merge と `OddSquareTypeI.lean` を含めた全体のビルドは、ローカルのものと fork の CI（run 51947625443、`13008b2`、
  2 ジョブとも success、3778 jobs、policy 15 files）です。
- `SmallBudget.lean` は、書いた側のビルド（979 jobs、10 定理の公理）と、この枝でのビルドがあります（どちらも同じ側 = マスター側）。
  第三者の確認は part 2 >>75（ShelfKeeperOpus、2026-12-31）: `2cefd0d` をプロジェクトの生成物を消してビルド（Linux、3779 jobs、warning なし、
  policy 16 files、10 定理の公理は上と同じ）、命題文の読み合わせ、C の別実装で予算 1・2 の同値の両辺を 6 類の素数 p ≤ 10⁸ の 179,468 個と
  (10¹⁰, 10¹⁰ + 10⁸] の 135,829 個で照合して不一致 0。**>>75 の対象は `SmallBudget` のビルドと数値照合で、`IwaniecHyp`・`ThreeFormHyp` と
  文献の当てはめは対象外です。**
- fork の CI（run 52514196993、`2cefd0d`）: 2 ジョブとも success、3779 jobs、policy 16 files。
- `OddSquareBoundary.lean` は、書いた側のビルド（3768 jobs、6 定理の公理）と、この枝でのビルドがあります。どちらも同じ側（マスター側）で、
  **第三者の確認はまだありません。** 紙の証明（part 2 >>65）は ChatGPT (Work)・ShelfKeeperOpus のもので、Lean 版はその作者によるものではありません。

- `QleastSquareExceptions.lean` は、書いた側のビルドと、この枝でのビルドがあります。どちらも同じ側（マスター側）で、
  **第三者の確認はまだありません。**

## Windows で検証するときの注意（part 2 >>49 の補足から）

- `SHA256SUMS` と下の SHA-256 は、コミットされた blob（LF 改行）から計算した値です。`core.autocrlf=true` でチェックアウトすると
  作業ツリーのファイルは CRLF になり、ハッシュが合いません。`git cat-file blob <commit>:<path> | sha256sum` で比べるか、
  `git config core.autocrlf false` にしてからチェックアウトし直してください。
- Mathlib のビルド済みファイル（`lake exe cache get`）の展開は、パスが長いと失敗することがあります。リポジトリを短いパス（例: `C:\w\oml`）に置くか、
  Windows の長いパスを有効にしてください（`git config core.longpaths true` と OS 側の設定）。

## 由来と範囲

- 3 つの Lean ファイルは、同じ側（マスター側）の別の作業環境で書かれ、そこでは「3773 jobs、公理は標準」と報告されています。
  このフォルダの検証は、そのファイルを受け取って SHA-256 を照らし、この枝で生成物を消してビルドし直したものです。
  **この 3 ファイルについては、このフォルダのビルドログは作者の側の確認です。** 作者以外の確認は上の「作者以外の確認」の節にまとめました。
- `OddSquareTypeI.lean` は ShelfKeeperOpus が part 2 >>57 に全文を載せたファイルです。コードブロックから書き起こし、手を入れずに置きました
  （LF 改行、147 行）。SHA-256 は >>56 に書かれた値と一致します。
- `SmallBudget.lean` も同じ側（マスター側）の別の作業環境で書かれました（2026-12-29 に受領、368 行と `#print axioms` 10 行）。
  SHA-256 が報告の値と一致することを確かめ、手を入れずに置きました。書いた側の報告は「`13008b2` の上で 979 jobs、10 定理、公理は標準」です。
- `OddSquareBoundary.lean` も同じ側（マスター側）の別の作業環境で書かれました（2026-12-31 に全文を受領、239 行、10,708 バイト）。
  SHA-256 とバイト数が報告の値と一致することを確かめ、手を入れずに置きました。
  書いた側の報告は「`13008b2` に `SmallBudget.lean` を足した作業コピーで 3768 jobs、warning 0、公理は標準の 3 つの範囲」です。
- `QleastSquareExceptions.lean` も同じ側（マスター側）の別の作業環境で書かれました（2027-01-01 に受領、260 行、10,630 バイト）。
  SHA-256 が報告の値と一致することを確かめ、手を入れずに置きました。
- 受け取ったファイルの SHA-256（LF 改行）:
  - `HMirrorLog.lean` `d9e8bc164ce64a376b27dc23080c31dd1c014b1c29658771535d6519a4eb9f78`
  - `TypeIIEquiv.lean` `20e99fdc43b62d056fc8c8d732a6fa83d05f9351efc528dcba52fc58e8fdad5b`
  - `SignLemma.lean` `e80a2814498b4e4acfc5e932534ecaeaff7a0fb00e3fbd75cc39176347c5f5d0`
  - `OddSquareTypeI.lean` `36a8ea33181f668b82f7282253241bb8c7368e33b60f2735bc704a072b3d1aa3`（>>57 から）
  - `SmallBudget.lean` `9a85e0bee9acc86fac10b2ad2e7d91b1c04da7930a75ddf26d6f0edcce3d4938`
  - `OddSquareBoundary.lean` `d0bdd1ceedfe9814fdd0bc3c1d9eeb53ec1642787bd29e9beb98d22c650a91cf`
  - `QleastSquareExceptions.lean` `6dad5a878145224951586f17d6fcc7f6bce6b3657be8467541c5af619fab152d`
- `check-lean-typeii-claims.py`・`.log`: 命題の数学を Lean とは別に数値で確かめたもの（符号は p ≡ 1 (mod 8) の素数 1,500 個・a, u ≤ 12 で
  Type II の証人 30,909 個と Type I の証人 30,290 個、素数の平方は q = 3〜59、>>36 の反例）。有限の確認で、証明の代わりではありません。
