# Branch13Closure20261206 — 根 13 の枝での QleastSquare（Lean）

前スレの #169（頂点 23）・#171（頂点 31・71）の紙の議論と、次スレ >>11 の強制所属の補題を、
上流の G_p の定義に対して Lean 4 で形式化したもの。

## 何を示したか

`OutcastsMathLab/Research/Branch13Reciprocity.lean` の `branch13_QleastSquare`:

- p は素数、p ≡ 9 (mod 32)、p ≡ 2 (mod 13)、p ≥ 31927
- 13 は G_p の頂点で、13 未満の正の整数は全部 p の平方剰余（13 が最小の非剰余）
- 23 が非剰余、または 31 が非剰余、または 19 と 71 がともに非剰余

ならば、上流の定義どおりの `QleastSquare p` が成り立つ。

この枝は、元の予想としては既知の恒等式（p ≡ −11 mod 260、前スレ #172）で解けている。
ここで新しいのは、グラフの命題 `QleastSquare` をこの条件のもとで示した点だけである。

## ファイル

| ファイル | 中身 |
|---|---|
| `OutcastsMathLab/Research/Branch13Closure.lean` | Mathlib なし。上流の定義の写し、頂点 23・31・71 の倍率 1 の成功、強制所属 `forced_edge`、条件つきの結論 `branch13_closed_set`、p mod 5・p mod 3 の部品 |
| `OutcastsMathLab/Research/Branch13Reciprocity.lean` | Mathlib あり。相互法則の橋渡し `nonres_of_not_isQR`・`sq_mod_of_isQR`、`branch13_closed_set_uncond`・`branch13_closed_set_branch`・`branch13_QleastSquare` |
| `gen.py` | `Branch13Closure.lean` を生成する（類ごとの補題と根の表を条件から計算し、`forced_part.lean`・`closure_part.lean` を結合） |
| `forced_part.lean`・`closure_part.lean` | 手で書いた部分（単体ではコンパイルしない。`gen.py` が結合する） |
| `table.py` | 類ごとの固定約数の表を表示する（確認用） |
| `lake-build.log` | `lake build OutcastsMathLab.Research.Branch13Reciprocity` の出力 |

## 定義の出どころ

`IsPrime`・`IsQR`・`sigma4`・`IsGpVertex`・`IsGpSource`・`GpSourceSuccess`・`IsGpEdge`・`QleastSquare` の 8 つは、
PR #4 の `Research/Part2ConditionalTrunk20261204/Part2ConditionalTrunk20261204.lean`（commit `74e38a0`）から
一字一句写した。こちらで新しく置いた定義は `Branch13.Success` と `Branch13.NonRes` の 2 つ。

## 主な定理

- `Branch13.vertex23`・`vertex31`・`vertex71`: p mod b が法 b の非剰余なら、源 c = b は成功する。
  非剰余の類ごとに固定の約数を挙げる（23: Type II 11 類 / 31: Type II 9・Type I 6 / 71: Type II 31・Type I 4）。
  71 の内訳が #171 の 26・9 と違うのは、60² の約数を全部使ったためで、主張は同じ。
- `forced_edge`（強制所属）: p 素数、p ≡ 1 (mod 4)、q 奇数、r は p の非剰余の奇素数で r < p、
  σ(q)q r² < 3p、p + σ(q)q s² ≡ 0 (mod r) に根があり、q の全源が失敗 ⇒ 辺 q → r。
- `root13_success_of_mod5_one`: p ≡ 1 (mod 5) なら根 13 の倍率 1 の源は Type I で成功（x = 20k、d = 25k）。
- `branch13_QleastSquare`: 上の結論。

## 原文（#171）との違い

- 大きさの条件は p ≥ 71³ ではなく p ≥ 31927 で足りる。必要な強制辺は 13→23・13→31・13→19・19→71 の 4 本で、
  最後の 19·71² = 95779 < 3p が効く。
- 根の存在は (−σ(q)q/r) の記号ではなく、p mod r の非剰余の類ごとに根 s を挙げて示した。
  `route_*` の 4 本（記号の値）は証明では使っていない。
- p ≡ 9 (mod 32) と p ≡ 2 (mod 13) は、13 が最小の非剰余であることからは出ないので、仮定に残る。

## 主張の強さ

- Lean で検証したのは上の定理まで。作者（Outcasts Neo）によるビルドで、作者以外のビルドはまだない。
- 命題文の字面は、同じ側の別エージェント（ミュゼ）が読んで上流の定義・#169・#171 と照合した。第三者の照合ではない。
- p ≤ 5×10⁷ の数値（枝の根全敗 71 個のうち 61 個がこの条件に当たる）は Python の有限計算で、Lean の対象ではない。
- 公理は `propext`・`Classical.choice`・`Quot.sound` の範囲。`sorry`・`native_decide`・`axiom` は使っていない。

## 再現

```
python Research/Branch13Closure20261206/gen.py
lake build OutcastsMathLab.Research.Branch13Reciprocity
python scripts/check_policy.py
```

`OutcastsMathLab.lean` の import 行には足していない（他の PR と衝突するため）。モジュールを名指ししてビルドする。
