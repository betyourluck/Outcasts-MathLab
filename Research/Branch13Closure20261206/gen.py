# 使い方（リポジトリの根から）: python Research/Branch13Closure20261206/gen.py
# 出力: OutcastsMathLab/Research/Branch13Closure.lean
import os
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "..", "OutcastsMathLab", "Research", "Branch13Closure.lean")
# Branch13Closure.lean を作る。表は条件から計算し直す（table.py と同じ規則）。
def divs(n): return [d for d in range(1, n + 1) if n % d == 0]
L = []
A = L.append
A("""/-
根 13 の枝の頂点 23・31・71: 倍率 1 の源 c = b での成功を、p mod b の非剰余の類ごとに固定の約数で示す。
前スレ #169（頂点 23）・#171（頂点 31・71）の紙の議論のうち、この部分だけを形式化する。
Mathlib は使わない。相互法則（b が p の非剰余 ⇔ p が b の非剰余）、グラフ G_p、閉集合は対象の外。
このファイルは Research/Branch13Closure20261206/gen.py が生成した（forced_part.lean・closure_part.lean を結合）。
-/
namespace Branch13

/-- 源 c（x = (p + c) / 4）が成功する: x² の約数 d で、Type II（c ∣ d + x）か Type I（c ∣ d + p x）。 -/
def Success (p c : Nat) : Prop :=
  ∃ d, d ∣ ((p + c) / 4) ^ 2 ∧ (c ∣ d + (p + c) / 4 ∨ c ∣ d + p * ((p + c) / 4))

/-- r は法 b の平方非剰余（0 も剰余の側に数える）。 -/
def NonRes (b r : Nat) : Prop := ¬ ∃ a, a < b ∧ a * a % b = r

theorem sq_eq (g k : Nat) : (g * k) ^ 2 = g * g * k * k := by
  rw [Nat.pow_two, Nat.mul_mul_mul_comm, ← Nat.mul_assoc]

theorem typeII (p g k c d : Nat) (hX : (p + c) / 4 = g * k) (hd : d ∣ g * g)
    (ht : c ∣ d + g * k) : Success p c := by
  refine ⟨d, ?_, Or.inl ?_⟩
  · rw [hX, sq_eq, Nat.mul_assoc]; exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)
  · rw [hX]; exact ht

theorem typeI (p g k c a : Nat) (hX : (p + c) / 4 = g * k) (ha : a ∣ g * g)
    (ht : c ∣ a + p * g) : Success p c := by
  refine ⟨a * k, ?_, Or.inr ?_⟩
  · rw [hX, sq_eq]; exact Nat.mul_dvd_mul (Nat.dvd_trans ha (Nat.dvd_mul_right _ _)) (Nat.dvd_refl k)
  · rw [hX]
    have h : a * k + p * (g * k) = (a + p * g) * k := by rw [Nat.add_mul, Nat.mul_assoc]
    rw [h]; exact Nat.dvd_trans ht (Nat.dvd_mul_right _ _)
""")
SPEC = ((23, 24, 96, "(h32 : p % 32 = 9) (h3 : p % 3 = 1)"),
        (31, 10, 40, "(h32 : p % 32 = 9) (h5 : p % 5 = 4)"),
        (71, 60, 240, "(h32 : p % 32 = 9) (h3 : p % 3 = 1) (h5 : p % 5 = 4)"))
for b, g, M, hyps in SPEC:
    qr = {a * a % b for a in range(b)}
    rows = []
    for r in range(b):
        if r in qr: continue
        X = r * pow(4, -1, b) % b
        t2 = [d for d in divs(g * g) if (d + X) % b == 0]
        t1 = [a for a in divs(g * g) if (a + r * g) % b == 0]
        assert t2 or t1, (b, r)
        rows.append((r, "II", min(t2)) if t2 else (r, "I", min(t1)))
    wit = {r: (t, d) for r, t, d in rows}
    for r, (t, d) in wit.items():
        A(f"theorem v{b}_class{r} (p k : Nat) (hk : p + {b} = {M} * k) (hr : p % {b} = {r}) : Success p {b} :=")
        A(f"  type{t} p {g} k {b} {d} (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))")
    A("")
    A("set_option maxRecDepth 8000 in")
    A("set_option synthInstance.maxSize 100000 in")
    A("set_option synthInstance.maxHeartbeats 2000000 in")
    A(f"theorem lt{b}_cases : ∀ r, r < {b} → " + " ∨ ".join(f"r = {r}" for r in range(b)) + " := by decide")
    A("")
    A(f"/-- 頂点 {b}: {g} ∣ x が合同条件から出て、非剰余の {len(rows)} 類（Type II {sum(t=='II' for _,t,_ in rows)}・Type I {sum(t=='I' for _,t,_ in rows)}）すべてで成功。 -/")
    A(f"theorem vertex{b} (p : Nat) {hyps}")
    A(f"    (hn : NonRes {b} (p % {b})) : Success p {b} := by")
    A(f"  obtain ⟨k, hk⟩ : ∃ k, p + {b} = {M} * k := ⟨(p + {b}) / {M}, by omega⟩")
    A(f"  rcases lt{b}_cases (p % {b}) (Nat.mod_lt _ (by decide)) with " + " | ".join("h" for _ in range(b)))
    for r in range(b):
        if r in wit:
            A(f"  · exact v{b}_class{r} p k hk h")
        else:
            a0 = min(a for a in range(b) if a * a % b == r)
            A(f"  · exact absurd ⟨{a0}, by decide, by rw [h]⟩ hn")
    A("")
A("set_option maxRecDepth 8000 in")
A("theorem lt19_cases : ∀ r, r < 19 → " + " ∨ ".join(f"r = {r}" for r in range(19)) + " := by decide")
A("")
for m, b in ((39, 19), (39, 23), (39, 31), (19, 71)):
    A(f"/-- p mod {b} が非剰余なら、p + {m} s² ≡ 0 (mod {b}) に根がある。 -/")
    A(f"theorem root{m}_{b} (p : Nat) (hn : NonRes {b} (p % {b})) : ∃ s, {b} ∣ p + {m} * s * s := by")
    A(f"  rcases lt{b}_cases (p % {b}) (Nat.mod_lt _ (by decide)) with " + " | ".join("h" for _ in range(b)))
    qr = {a * a % b: a for a in reversed(range(b))}
    for r in range(b):
        if r in qr:
            A(f"  · exact absurd ⟨{qr[r]}, by decide, by rw [h]⟩ hn")
        else:
            s0 = min(x for x in range(1, b) if (r + m * x * x) % b == 0)
            A(f"  · exact ⟨{s0}, Nat.dvd_of_mod_eq_zero (by omega)⟩")
    A("")
A("""/-- 経路の記号: (−39/31) = (−39/19) = (−39/23) = −1、(−19/71) = −1（−39 = −σ(13)·13、−19 = −σ(19)·19 … σ(19) = 1）。 -/
theorem route_13_31 : ¬ ∃ a, a < 31 ∧ (a * a + 39) % 31 = 0 := by decide
theorem route_13_19 : ¬ ∃ a, a < 19 ∧ (a * a + 39) % 19 = 0 := by decide
theorem route_13_23 : ¬ ∃ a, a < 23 ∧ (a * a + 39) % 23 = 0 := by decide
set_option maxRecDepth 8000 in
theorem route_19_71 : ¬ ∃ a, a < 71 ∧ (a * a + 19) % 71 = 0 := by decide

end Branch13

#print axioms Branch13.vertex23
#print axioms Branch13.vertex31
#print axioms Branch13.vertex71
#print axioms Branch13.route_13_31
#print axioms Branch13.route_13_19
#print axioms Branch13.route_13_23
#print axioms Branch13.route_19_71
""")
NL = chr(10)
body = NL.join(L)
head, tail = body.split("end Branch13" + NL)
rd = lambda n: open(os.path.join(HERE, n), encoding="utf-8").read()
forced = rd("forced_part.lean").replace("#print axioms forced_edge" + NL, "")
open(OUT, "w", encoding="utf-8", newline=NL).write(
    head + "end Branch13" + NL + NL + forced + NL + rd("closure_part.lean") + tail)
