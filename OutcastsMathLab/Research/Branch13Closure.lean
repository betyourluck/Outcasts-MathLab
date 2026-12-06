/-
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

theorem v23_class5 (p k : Nat) (hk : p + 23 = 96 * k) (hr : p % 23 = 5) : Success p 23 :=
  typeII p 24 k 23 16 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v23_class7 (p k : Nat) (hk : p + 23 = 96 * k) (hr : p % 23 = 7) : Success p 23 :=
  typeII p 24 k 23 4 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v23_class10 (p k : Nat) (hk : p + 23 = 96 * k) (hr : p % 23 = 10) : Success p 23 :=
  typeII p 24 k 23 9 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v23_class11 (p k : Nat) (hk : p + 23 = 96 * k) (hr : p % 23 = 11) : Success p 23 :=
  typeII p 24 k 23 3 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v23_class14 (p k : Nat) (hk : p + 23 = 96 * k) (hr : p % 23 = 14) : Success p 23 :=
  typeII p 24 k 23 8 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v23_class15 (p k : Nat) (hk : p + 23 = 96 * k) (hr : p % 23 = 15) : Success p 23 :=
  typeII p 24 k 23 2 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v23_class17 (p k : Nat) (hk : p + 23 = 96 * k) (hr : p % 23 = 17) : Success p 23 :=
  typeII p 24 k 23 36 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v23_class19 (p k : Nat) (hk : p + 23 = 96 * k) (hr : p % 23 = 19) : Success p 23 :=
  typeII p 24 k 23 1 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v23_class20 (p k : Nat) (hk : p + 23 = 96 * k) (hr : p % 23 = 20) : Success p 23 :=
  typeII p 24 k 23 18 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v23_class21 (p k : Nat) (hk : p + 23 = 96 * k) (hr : p % 23 = 21) : Success p 23 :=
  typeII p 24 k 23 12 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v23_class22 (p k : Nat) (hk : p + 23 = 96 * k) (hr : p % 23 = 22) : Success p 23 :=
  typeII p 24 k 23 6 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))

set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem lt23_cases : ∀ r, r < 23 → r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 := by decide

/-- 頂点 23: 24 ∣ x が合同条件から出て、非剰余の 11 類（Type II 11・Type I 0）すべてで成功。 -/
theorem vertex23 (p : Nat) (h32 : p % 32 = 9) (h3 : p % 3 = 1)
    (hn : NonRes 23 (p % 23)) : Success p 23 := by
  obtain ⟨k, hk⟩ : ∃ k, p + 23 = 96 * k := ⟨(p + 23) / 96, by omega⟩
  rcases lt23_cases (p % 23) (Nat.mod_lt _ (by decide)) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd ⟨0, by decide, by rw [h]⟩ hn
  · exact absurd ⟨1, by decide, by rw [h]⟩ hn
  · exact absurd ⟨5, by decide, by rw [h]⟩ hn
  · exact absurd ⟨7, by decide, by rw [h]⟩ hn
  · exact absurd ⟨2, by decide, by rw [h]⟩ hn
  · exact v23_class5 p k hk h
  · exact absurd ⟨11, by decide, by rw [h]⟩ hn
  · exact v23_class7 p k hk h
  · exact absurd ⟨10, by decide, by rw [h]⟩ hn
  · exact absurd ⟨3, by decide, by rw [h]⟩ hn
  · exact v23_class10 p k hk h
  · exact v23_class11 p k hk h
  · exact absurd ⟨9, by decide, by rw [h]⟩ hn
  · exact absurd ⟨6, by decide, by rw [h]⟩ hn
  · exact v23_class14 p k hk h
  · exact v23_class15 p k hk h
  · exact absurd ⟨4, by decide, by rw [h]⟩ hn
  · exact v23_class17 p k hk h
  · exact absurd ⟨8, by decide, by rw [h]⟩ hn
  · exact v23_class19 p k hk h
  · exact v23_class20 p k hk h
  · exact v23_class21 p k hk h
  · exact v23_class22 p k hk h

theorem v31_class3 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 3) : Success p 31 :=
  typeII p 10 k 31 100 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class6 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 6) : Success p 31 :=
  typeI p 10 k 31 2 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class11 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 11) : Success p 31 :=
  typeII p 10 k 31 5 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class12 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 12) : Success p 31 :=
  typeI p 10 k 31 4 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class13 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 13) : Success p 31 :=
  typeII p 10 k 31 20 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class15 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 15) : Success p 31 :=
  typeII p 10 k 31 4 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class17 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 17) : Success p 31 :=
  typeII p 10 k 31 50 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class21 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 21) : Success p 31 :=
  typeI p 10 k 31 100 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class22 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 22) : Success p 31 :=
  typeII p 10 k 31 10 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class23 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 23) : Success p 31 :=
  typeII p 10 k 31 2 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class24 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 24) : Success p 31 :=
  typeII p 10 k 31 25 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class26 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 26) : Success p 31 :=
  typeI p 10 k 31 50 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class27 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 27) : Success p 31 :=
  typeII p 10 k 31 1 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class29 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 29) : Success p 31 :=
  typeI p 10 k 31 20 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v31_class30 (p k : Nat) (hk : p + 31 = 40 * k) (hr : p % 31 = 30) : Success p 31 :=
  typeI p 10 k 31 10 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))

set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem lt31_cases : ∀ r, r < 31 → r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 := by decide

/-- 頂点 31: 10 ∣ x が合同条件から出て、非剰余の 15 類（Type II 9・Type I 6）すべてで成功。 -/
theorem vertex31 (p : Nat) (h32 : p % 32 = 9) (h5 : p % 5 = 4)
    (hn : NonRes 31 (p % 31)) : Success p 31 := by
  obtain ⟨k, hk⟩ : ∃ k, p + 31 = 40 * k := ⟨(p + 31) / 40, by omega⟩
  rcases lt31_cases (p % 31) (Nat.mod_lt _ (by decide)) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd ⟨0, by decide, by rw [h]⟩ hn
  · exact absurd ⟨1, by decide, by rw [h]⟩ hn
  · exact absurd ⟨8, by decide, by rw [h]⟩ hn
  · exact v31_class3 p k hk h
  · exact absurd ⟨2, by decide, by rw [h]⟩ hn
  · exact absurd ⟨6, by decide, by rw [h]⟩ hn
  · exact v31_class6 p k hk h
  · exact absurd ⟨10, by decide, by rw [h]⟩ hn
  · exact absurd ⟨15, by decide, by rw [h]⟩ hn
  · exact absurd ⟨3, by decide, by rw [h]⟩ hn
  · exact absurd ⟨14, by decide, by rw [h]⟩ hn
  · exact v31_class11 p k hk h
  · exact v31_class12 p k hk h
  · exact v31_class13 p k hk h
  · exact absurd ⟨13, by decide, by rw [h]⟩ hn
  · exact v31_class15 p k hk h
  · exact absurd ⟨4, by decide, by rw [h]⟩ hn
  · exact v31_class17 p k hk h
  · exact absurd ⟨7, by decide, by rw [h]⟩ hn
  · exact absurd ⟨9, by decide, by rw [h]⟩ hn
  · exact absurd ⟨12, by decide, by rw [h]⟩ hn
  · exact v31_class21 p k hk h
  · exact v31_class22 p k hk h
  · exact v31_class23 p k hk h
  · exact v31_class24 p k hk h
  · exact absurd ⟨5, by decide, by rw [h]⟩ hn
  · exact v31_class26 p k hk h
  · exact v31_class27 p k hk h
  · exact absurd ⟨11, by decide, by rw [h]⟩ hn
  · exact v31_class29 p k hk h
  · exact v31_class30 p k hk h

theorem v71_class7 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 7) : Success p 71 :=
  typeII p 60 k 71 16 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class11 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 11) : Success p 71 :=
  typeII p 60 k 71 15 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class13 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 13) : Success p 71 :=
  typeII p 60 k 71 50 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class14 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 14) : Success p 71 :=
  typeII p 60 k 71 600 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class17 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 17) : Success p 71 :=
  typeII p 60 k 71 120 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class21 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 21) : Success p 71 :=
  typeII p 60 k 71 48 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class22 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 22) : Success p 71 :=
  typeII p 60 k 71 30 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class23 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 23) : Success p 71 :=
  typeII p 60 k 71 12 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class26 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 26) : Success p 71 :=
  typeII p 60 k 71 100 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class28 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 28) : Success p 71 :=
  typeII p 60 k 71 1200 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class31 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 31) : Success p 71 :=
  typeII p 60 k 71 10 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class33 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 33) : Success p 71 :=
  typeII p 60 k 71 45 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class34 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 34) : Success p 71 :=
  typeII p 60 k 71 240 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class35 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 35) : Success p 71 :=
  typeII p 60 k 71 9 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class39 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 39) : Success p 71 :=
  typeII p 60 k 71 8 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class41 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 41) : Success p 71 :=
  typeI p 60 k 71 25 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class42 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 42) : Success p 71 :=
  typeII p 60 k 71 25 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class44 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 44) : Success p 71 :=
  typeII p 60 k 71 60 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class46 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 46) : Success p 71 :=
  typeII p 60 k 71 24 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class47 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 47) : Success p 71 :=
  typeII p 60 k 71 6 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class51 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 51) : Success p 71 :=
  typeII p 60 k 71 5 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class52 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 52) : Success p 71 :=
  typeII p 60 k 71 200 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class53 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 53) : Success p 71 :=
  typeII p 60 k 71 40 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class55 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 55) : Success p 71 :=
  typeII p 60 k 71 4 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class56 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 56) : Success p 71 :=
  typeI p 60 k 71 48 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class59 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 59) : Success p 71 :=
  typeII p 60 k 71 3 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class61 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 61) : Success p 71 :=
  typeII p 60 k 71 180 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class62 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 62) : Success p 71 :=
  typeII p 60 k 71 20 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class63 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 63) : Success p 71 :=
  typeII p 60 k 71 2 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class65 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 65) : Success p 71 :=
  typeI p 60 k 71 5 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class66 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 66) : Success p 71 :=
  typeII p 60 k 71 90 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class67 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 67) : Success p 71 :=
  typeII p 60 k 71 1 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class68 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 68) : Success p 71 :=
  typeI p 60 k 71 180 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class69 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 69) : Success p 71 :=
  typeII p 60 k 71 36 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
theorem v71_class70 (p k : Nat) (hk : p + 71 = 240 * k) (hr : p % 71 = 70) : Success p 71 :=
  typeII p 60 k 71 18 (by omega) (by decide) (Nat.dvd_of_mod_eq_zero (by omega))

set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem lt71_cases : ∀ r, r < 71 → r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 ∨ r = 31 ∨ r = 32 ∨ r = 33 ∨ r = 34 ∨ r = 35 ∨ r = 36 ∨ r = 37 ∨ r = 38 ∨ r = 39 ∨ r = 40 ∨ r = 41 ∨ r = 42 ∨ r = 43 ∨ r = 44 ∨ r = 45 ∨ r = 46 ∨ r = 47 ∨ r = 48 ∨ r = 49 ∨ r = 50 ∨ r = 51 ∨ r = 52 ∨ r = 53 ∨ r = 54 ∨ r = 55 ∨ r = 56 ∨ r = 57 ∨ r = 58 ∨ r = 59 ∨ r = 60 ∨ r = 61 ∨ r = 62 ∨ r = 63 ∨ r = 64 ∨ r = 65 ∨ r = 66 ∨ r = 67 ∨ r = 68 ∨ r = 69 ∨ r = 70 := by decide

/-- 頂点 71: 60 ∣ x が合同条件から出て、非剰余の 35 類（Type II 31・Type I 4）すべてで成功。 -/
theorem vertex71 (p : Nat) (h32 : p % 32 = 9) (h3 : p % 3 = 1) (h5 : p % 5 = 4)
    (hn : NonRes 71 (p % 71)) : Success p 71 := by
  obtain ⟨k, hk⟩ : ∃ k, p + 71 = 240 * k := ⟨(p + 71) / 240, by omega⟩
  rcases lt71_cases (p % 71) (Nat.mod_lt _ (by decide)) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd ⟨0, by decide, by rw [h]⟩ hn
  · exact absurd ⟨1, by decide, by rw [h]⟩ hn
  · exact absurd ⟨12, by decide, by rw [h]⟩ hn
  · exact absurd ⟨28, by decide, by rw [h]⟩ hn
  · exact absurd ⟨2, by decide, by rw [h]⟩ hn
  · exact absurd ⟨17, by decide, by rw [h]⟩ hn
  · exact absurd ⟨19, by decide, by rw [h]⟩ hn
  · exact v71_class7 p k hk h
  · exact absurd ⟨24, by decide, by rw [h]⟩ hn
  · exact absurd ⟨3, by decide, by rw [h]⟩ hn
  · exact absurd ⟨9, by decide, by rw [h]⟩ hn
  · exact v71_class11 p k hk h
  · exact absurd ⟨15, by decide, by rw [h]⟩ hn
  · exact v71_class13 p k hk h
  · exact v71_class14 p k hk h
  · exact absurd ⟨21, by decide, by rw [h]⟩ hn
  · exact absurd ⟨4, by decide, by rw [h]⟩ hn
  · exact v71_class17 p k hk h
  · exact absurd ⟨35, by decide, by rw [h]⟩ hn
  · exact absurd ⟨27, by decide, by rw [h]⟩ hn
  · exact absurd ⟨34, by decide, by rw [h]⟩ hn
  · exact v71_class21 p k hk h
  · exact v71_class22 p k hk h
  · exact v71_class23 p k hk h
  · exact absurd ⟨33, by decide, by rw [h]⟩ hn
  · exact absurd ⟨5, by decide, by rw [h]⟩ hn
  · exact v71_class26 p k hk h
  · exact absurd ⟨13, by decide, by rw [h]⟩ hn
  · exact v71_class28 p k hk h
  · exact absurd ⟨10, by decide, by rw [h]⟩ hn
  · exact absurd ⟨32, by decide, by rw [h]⟩ hn
  · exact v71_class31 p k hk h
  · exact absurd ⟨23, by decide, by rw [h]⟩ hn
  · exact v71_class33 p k hk h
  · exact v71_class34 p k hk h
  · exact v71_class35 p k hk h
  · exact absurd ⟨6, by decide, by rw [h]⟩ hn
  · exact absurd ⟨26, by decide, by rw [h]⟩ hn
  · exact absurd ⟨31, by decide, by rw [h]⟩ hn
  · exact v71_class39 p k hk h
  · exact absurd ⟨18, by decide, by rw [h]⟩ hn
  · exact v71_class41 p k hk h
  · exact v71_class42 p k hk h
  · exact absurd ⟨16, by decide, by rw [h]⟩ hn
  · exact v71_class44 p k hk h
  · exact absurd ⟨20, by decide, by rw [h]⟩ hn
  · exact v71_class46 p k hk h
  · exact v71_class47 p k hk h
  · exact absurd ⟨30, by decide, by rw [h]⟩ hn
  · exact absurd ⟨7, by decide, by rw [h]⟩ hn
  · exact absurd ⟨11, by decide, by rw [h]⟩ hn
  · exact v71_class51 p k hk h
  · exact v71_class52 p k hk h
  · exact v71_class53 p k hk h
  · exact absurd ⟨14, by decide, by rw [h]⟩ hn
  · exact v71_class55 p k hk h
  · exact v71_class56 p k hk h
  · exact absurd ⟨25, by decide, by rw [h]⟩ hn
  · exact absurd ⟨22, by decide, by rw [h]⟩ hn
  · exact v71_class59 p k hk h
  · exact absurd ⟨29, by decide, by rw [h]⟩ hn
  · exact v71_class61 p k hk h
  · exact v71_class62 p k hk h
  · exact v71_class63 p k hk h
  · exact absurd ⟨8, by decide, by rw [h]⟩ hn
  · exact v71_class65 p k hk h
  · exact v71_class66 p k hk h
  · exact v71_class67 p k hk h
  · exact v71_class68 p k hk h
  · exact v71_class69 p k hk h
  · exact v71_class70 p k hk h

set_option maxRecDepth 8000 in
theorem lt19_cases : ∀ r, r < 19 → r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide

/-- p mod 19 が非剰余なら、p + 39 s² ≡ 0 (mod 19) に根がある。 -/
theorem root39_19 (p : Nat) (hn : NonRes 19 (p % 19)) : ∃ s, 19 ∣ p + 39 * s * s := by
  rcases lt19_cases (p % 19) (Nat.mod_lt _ (by decide)) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd ⟨0, by decide, by rw [h]⟩ hn
  · exact absurd ⟨1, by decide, by rw [h]⟩ hn
  · exact ⟨6, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨4, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨2, by decide, by rw [h]⟩ hn
  · exact absurd ⟨9, by decide, by rw [h]⟩ hn
  · exact absurd ⟨5, by decide, by rw [h]⟩ hn
  · exact absurd ⟨8, by decide, by rw [h]⟩ hn
  · exact ⟨7, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨3, by decide, by rw [h]⟩ hn
  · exact ⟨3, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨7, by decide, by rw [h]⟩ hn
  · exact ⟨8, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨5, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨9, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨2, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨4, by decide, by rw [h]⟩ hn
  · exact absurd ⟨6, by decide, by rw [h]⟩ hn
  · exact ⟨1, Nat.dvd_of_mod_eq_zero (by omega)⟩

/-- p mod 23 が非剰余なら、p + 39 s² ≡ 0 (mod 23) に根がある。 -/
theorem root39_23 (p : Nat) (hn : NonRes 23 (p % 23)) : ∃ s, 23 ∣ p + 39 * s * s := by
  rcases lt23_cases (p % 23) (Nat.mod_lt _ (by decide)) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd ⟨0, by decide, by rw [h]⟩ hn
  · exact absurd ⟨1, by decide, by rw [h]⟩ hn
  · exact absurd ⟨5, by decide, by rw [h]⟩ hn
  · exact absurd ⟨7, by decide, by rw [h]⟩ hn
  · exact absurd ⟨2, by decide, by rw [h]⟩ hn
  · exact ⟨2, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨11, by decide, by rw [h]⟩ hn
  · exact ⟨1, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨10, by decide, by rw [h]⟩ hn
  · exact absurd ⟨3, by decide, by rw [h]⟩ hn
  · exact ⟨10, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨8, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨9, by decide, by rw [h]⟩ hn
  · exact absurd ⟨6, by decide, by rw [h]⟩ hn
  · exact ⟨5, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨9, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨4, by decide, by rw [h]⟩ hn
  · exact ⟨3, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨8, by decide, by rw [h]⟩ hn
  · exact ⟨11, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨4, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨7, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨6, Nat.dvd_of_mod_eq_zero (by omega)⟩

/-- p mod 31 が非剰余なら、p + 39 s² ≡ 0 (mod 31) に根がある。 -/
theorem root39_31 (p : Nat) (hn : NonRes 31 (p % 31)) : ∃ s, 31 ∣ p + 39 * s * s := by
  rcases lt31_cases (p % 31) (Nat.mod_lt _ (by decide)) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd ⟨0, by decide, by rw [h]⟩ hn
  · exact absurd ⟨1, by decide, by rw [h]⟩ hn
  · exact absurd ⟨8, by decide, by rw [h]⟩ hn
  · exact ⟨9, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨2, by decide, by rw [h]⟩ hn
  · exact absurd ⟨6, by decide, by rw [h]⟩ hn
  · exact ⟨10, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨10, by decide, by rw [h]⟩ hn
  · exact absurd ⟨15, by decide, by rw [h]⟩ hn
  · exact absurd ⟨3, by decide, by rw [h]⟩ hn
  · exact absurd ⟨14, by decide, by rw [h]⟩ hn
  · exact ⟨7, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨13, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨14, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨13, by decide, by rw [h]⟩ hn
  · exact ⟨8, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨4, by decide, by rw [h]⟩ hn
  · exact ⟨5, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨7, by decide, by rw [h]⟩ hn
  · exact absurd ⟨9, by decide, by rw [h]⟩ hn
  · exact absurd ⟨12, by decide, by rw [h]⟩ hn
  · exact ⟨3, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨6, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨1, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨11, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨5, by decide, by rw [h]⟩ hn
  · exact ⟨12, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨4, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨11, by decide, by rw [h]⟩ hn
  · exact ⟨15, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨2, Nat.dvd_of_mod_eq_zero (by omega)⟩

/-- p mod 71 が非剰余なら、p + 19 s² ≡ 0 (mod 71) に根がある。 -/
theorem root19_71 (p : Nat) (hn : NonRes 71 (p % 71)) : ∃ s, 71 ∣ p + 19 * s * s := by
  rcases lt71_cases (p % 71) (Nat.mod_lt _ (by decide)) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd ⟨0, by decide, by rw [h]⟩ hn
  · exact absurd ⟨1, by decide, by rw [h]⟩ hn
  · exact absurd ⟨12, by decide, by rw [h]⟩ hn
  · exact absurd ⟨28, by decide, by rw [h]⟩ hn
  · exact absurd ⟨2, by decide, by rw [h]⟩ hn
  · exact absurd ⟨17, by decide, by rw [h]⟩ hn
  · exact absurd ⟨19, by decide, by rw [h]⟩ hn
  · exact ⟨26, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨24, by decide, by rw [h]⟩ hn
  · exact absurd ⟨3, by decide, by rw [h]⟩ hn
  · exact absurd ⟨9, by decide, by rw [h]⟩ hn
  · exact ⟨30, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨15, by decide, by rw [h]⟩ hn
  · exact ⟨35, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨28, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨21, by decide, by rw [h]⟩ hn
  · exact absurd ⟨4, by decide, by rw [h]⟩ hn
  · exact ⟨10, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨35, by decide, by rw [h]⟩ hn
  · exact absurd ⟨27, by decide, by rw [h]⟩ hn
  · exact absurd ⟨34, by decide, by rw [h]⟩ hn
  · exact ⟨18, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨5, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨9, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨33, by decide, by rw [h]⟩ hn
  · exact absurd ⟨5, by decide, by rw [h]⟩ hn
  · exact ⟨6, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨13, by decide, by rw [h]⟩ hn
  · exact ⟨19, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨10, by decide, by rw [h]⟩ hn
  · exact absurd ⟨32, by decide, by rw [h]⟩ hn
  · exact ⟨23, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨23, by decide, by rw [h]⟩ hn
  · exact ⟨12, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨22, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨16, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨6, by decide, by rw [h]⟩ hn
  · exact absurd ⟨26, by decide, by rw [h]⟩ hn
  · exact absurd ⟨31, by decide, by rw [h]⟩ hn
  · exact ⟨14, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨18, by decide, by rw [h]⟩ hn
  · exact ⟨33, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨3, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨16, by decide, by rw [h]⟩ hn
  · exact ⟨11, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨20, by decide, by rw [h]⟩ hn
  · exact ⟨34, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨17, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨30, by decide, by rw [h]⟩ hn
  · exact absurd ⟨7, by decide, by rw [h]⟩ hn
  · exact absurd ⟨11, by decide, by rw [h]⟩ hn
  · exact ⟨4, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨1, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨25, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨14, by decide, by rw [h]⟩ hn
  · exact ⟨13, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨15, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨25, by decide, by rw [h]⟩ hn
  · exact absurd ⟨22, by decide, by rw [h]⟩ hn
  · exact ⟨31, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨29, by decide, by rw [h]⟩ hn
  · exact ⟨24, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨8, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨7, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact absurd ⟨8, by decide, by rw [h]⟩ hn
  · exact ⟨27, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨2, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨29, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨20, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨32, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · exact ⟨21, Nat.dvd_of_mod_eq_zero (by omega)⟩

/-- 経路の記号: (−39/31) = (−39/19) = (−39/23) = −1、(−19/71) = −1（−39 = −σ(13)·13、−19 = −σ(19)·19 … σ(19) = 1）。 -/
theorem route_13_31 : ¬ ∃ a, a < 31 ∧ (a * a + 39) % 31 = 0 := by decide
theorem route_13_19 : ¬ ∃ a, a < 19 ∧ (a * a + 39) % 19 = 0 := by decide
theorem route_13_23 : ¬ ∃ a, a < 23 ∧ (a * a + 39) % 23 = 0 := by decide
set_option maxRecDepth 8000 in
theorem route_19_71 : ¬ ∃ a, a < 71 ∧ (a * a + 19) % 71 = 0 := by decide

end Branch13

/-! ## G_p の定義（PR #4 `Part2ConditionalTrunk20261204.lean` @ 74e38a0 から一字一句写したもの） -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsQR (p a : Nat) : Prop :=
  ∃ r : Nat, r < p ∧ (r * r) % p = a % p

def sigma4 (q : Nat) : Nat := if q % 4 = 3 then 1 else 3

def IsGpVertex (p q : Nat) : Prop :=
  IsPrime q ∧ 3 ≤ q ∧ q < p ∧ ¬ IsQR p q

def IsGpSource (p q t : Nat) : Prop :=
  t % 2 = 1 ∧ 0 < t ∧ sigma4 q * q * t * t < 3 * p

def GpSourceSuccess (p q t : Nat) : Prop :=
  let c := sigma4 q * q * t * t
  let x := (p + c) / 4
  ∃ d : Nat, 0 < d ∧ d ∣ x * x ∧ ((d + x) % c = 0 ∨ (d + p * x) % c = 0)

def IsGpEdge (p q r : Nat) : Prop :=
  ∃ t : Nat, IsGpSource p q t ∧ ¬ GpSourceSuccess p q t ∧
    IsPrime r ∧ ¬ IsQR p r ∧ r ∣ ((p + sigma4 q * q * t * t) / 4)

def QleastSquare (p : Nat) : Prop :=
  ∀ ell : Nat, IsGpVertex p ell → (∀ m : Nat, 1 ≤ m → m < ell → IsQR p m) →
    ¬ ∃ C : Nat → Prop,
      (∀ q : Nat, C q → IsGpVertex p q) ∧
      C ell ∧
      (∀ q t : Nat, C q → IsGpSource p q t → ¬ GpSourceSuccess p q t) ∧
      (∀ q r : Nat, C q → IsGpEdge p q r → C r)

/-! ## 強制所属の補題 -/

theorem odd_dvd_of_dvd_four_mul (r m : Nat) (hr : r % 2 = 1) (h : r ∣ 4 * m) : r ∣ m := by
  obtain ⟨j, hj⟩ : ∃ j, r + 1 = 2 * j := ⟨(r + 1) / 2, by omega⟩
  have h1 : r ∣ (4 * m) * (j * j) := Nat.dvd_trans h (Nat.dvd_mul_right _ _)
  have h2 : (4 * m) * (j * j) = r * ((r + 1 + 1) * m) + m := by
    have e : (4 * m) * (j * j) = (2 * j) * (2 * j) * m := by ac_rfl
    rw [e, ← hj]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  rw [h2] at h1
  exact (Nat.dvd_add_right (Nat.dvd_mul_right r _)).mp h1

theorem odd_sq_mod_four (t : Nat) (ht : t % 2 = 1) : t * t % 4 = 1 := by
  rw [Nat.mul_mod]
  have h : t % 4 = 1 ∨ t % 4 = 3 := by omega
  rcases h with h | h <;> rw [h]

theorem sq_shift_mod (p m s r : Nat) : (p + m * (s % r) * (s % r)) % r = (p + m * s * s) % r := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod m, Nat.mod_mod, ← Nat.mul_mod m, ← Nat.mul_mod, ← Nat.add_mod]

/-- 根 s があれば、0 < t < r の奇数の根 t がある（r は奇数、r ∤ p）。 -/
theorem exists_odd_root (p m r s : Nat) (hr2 : r % 2 = 1) (hnd : ¬ r ∣ p)
    (hs : r ∣ p + m * s * s) :
    ∃ t, t % 2 = 1 ∧ 0 < t ∧ t < r ∧ r ∣ p + m * t * t := by
  have hr0 : 0 < r := by omega
  have ha : r ∣ p + m * (s % r) * (s % r) :=
    Nat.dvd_of_mod_eq_zero (by rw [sq_shift_mod]; exact Nat.mod_eq_zero_of_dvd hs)
  have halt : s % r < r := Nat.mod_lt _ hr0
  generalize s % r = a at ha halt
  have ha0 : 0 < a := by
    cases a with
    | zero => rw [Nat.mul_zero, Nat.add_zero] at ha; exact absurd ha hnd
    | succ n => exact Nat.succ_pos n
  by_cases hodd : a % 2 = 1
  · exact ⟨a, hodd, ha0, halt, ha⟩
  · obtain ⟨b, hb⟩ : ∃ b, r = a + b := ⟨r - a, by omega⟩
    refine ⟨b, by omega, by omega, by omega, ?_⟩
    have key : p + m * b * b + r * (m * a) = p + m * a * a + r * (m * b) := by
      rw [hb]; simp only [Nat.add_mul]; ac_rfl
    have h1 : r ∣ p + m * b * b + r * (m * a) := by
      rw [key]; exact Nat.dvd_add ha (Nat.dvd_mul_right _ _)
    exact (Nat.dvd_add_left (Nat.dvd_mul_right r _)).mp h1

/-- 強制所属: q の全源が失敗し、σ(q) q r² < 3p で、p + σ(q) q s² ≡ 0 (mod r) に根があれば、
    非剰余の奇素数 r は q の子（辺 q → r がある）。 -/
theorem forced_edge (p q r : Nat) (hp : IsPrime p) (hp4 : p % 4 = 1) (hq : q % 2 = 1)
    (hr : IsPrime r) (hr2 : r % 2 = 1) (hrp : r < p) (hnr : ¬ IsQR p r)
    (hsize : sigma4 q * q * r * r < 3 * p)
    (hroot : ∃ s, r ∣ p + sigma4 q * q * s * s)
    (hfail : ∀ t, IsGpSource p q t → ¬ GpSourceSuccess p q t) : IsGpEdge p q r := by
  have hm4 : (sigma4 q * q) % 4 = 3 := by
    unfold sigma4; split <;> omega
  have hnd : ¬ r ∣ p := by
    intro h; have := hp.2 r h; have := hr.1; omega
  obtain ⟨s, hs⟩ := hroot
  obtain ⟨t, ht2, ht0, htr, hdvd⟩ := exists_odd_root p (sigma4 q * q) r s hr2 hnd hs
  have hle : sigma4 q * q * t * t ≤ sigma4 q * q * r * r :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_lt htr)) (Nat.le_of_lt htr)
  have hsrc : IsGpSource p q t := ⟨ht2, ht0, Nat.lt_of_le_of_lt hle hsize⟩
  have hc4 : (sigma4 q * q * t * t) % 4 = 3 := by
    rw [Nat.mul_assoc, Nat.mul_mod, hm4, odd_sq_mod_four t ht2]
  have h4 : p + sigma4 q * q * t * t = 4 * ((p + sigma4 q * q * t * t) / 4) := by omega
  rw [h4] at hdvd
  exact ⟨t, hsrc, hfail t hsrc, hr, hnr, odd_dvd_of_dvd_four_mul _ _ hr2 hdvd⟩


/-! ## 橋渡しと、閉集合についての結論 -/

theorem success_bridge (p b : Nat) (hb : sigma4 b = 1) (hx : 0 < (p + b) / 4)
    (h : Branch13.Success p b) : GpSourceSuccess p b 1 := by
  obtain ⟨d, hd, hc⟩ := h
  rw [Nat.pow_two] at hd
  show ∃ d : Nat, 0 < d ∧ d ∣ ((p + sigma4 b * b * 1 * 1) / 4) * ((p + sigma4 b * b * 1 * 1) / 4) ∧
    ((d + (p + sigma4 b * b * 1 * 1) / 4) % (sigma4 b * b * 1 * 1) = 0 ∨
      (d + p * ((p + sigma4 b * b * 1 * 1) / 4)) % (sigma4 b * b * 1 * 1) = 0)
  rw [hb, Nat.one_mul, Nat.mul_one, Nat.mul_one]
  refine ⟨d, Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hx hx), hd, ?_⟩
  rcases hc with hc | hc
  · exact Or.inl (Nat.mod_eq_zero_of_dvd hc)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd hc)

theorem prime19 : IsPrime 19 := ⟨by decide, fun d hd => by
  have := Nat.le_of_dvd (by decide) hd
  have h : ∀ d, d < 20 → d ∣ 19 → d = 1 ∨ d = 19 := by decide
  exact h d (by omega) hd⟩
theorem prime23 : IsPrime 23 := ⟨by decide, fun d hd => by
  have := Nat.le_of_dvd (by decide) hd
  have h : ∀ d, d < 24 → d ∣ 23 → d = 1 ∨ d = 23 := by decide
  exact h d (by omega) hd⟩
theorem prime31 : IsPrime 31 := ⟨by decide, fun d hd => by
  have := Nat.le_of_dvd (by decide) hd
  have h : ∀ d, d < 32 → d ∣ 31 → d = 1 ∨ d = 31 := by decide
  exact h d (by omega) hd⟩
set_option maxRecDepth 8000 in
theorem prime71 : IsPrime 71 := ⟨by decide, fun d hd => by
  have := Nat.le_of_dvd (by decide) hd
  have h : ∀ d, d < 72 → d ∣ 71 → d = 1 ∨ d = 71 := by decide
  exact h d (by omega) hd⟩

theorem s13 : sigma4 13 * 13 = 39 := by decide
theorem s19 : sigma4 19 * 19 = 19 := by decide

/-- 頂点 b（σ(b) = 1）が q の強制される子で、倍率 1 で成功するなら、q を含む全失敗の閉集合はない。 -/
theorem no_closed_through (p q b : Nat) (C : Nat → Prop)
    (hfail : ∀ q t, C q → IsGpSource p q t → ¬ GpSourceSuccess p q t)
    (hclosed : ∀ q r, C q → IsGpEdge p q r → C r)
    (hq : C q) (hedge : (∀ t, IsGpSource p q t → ¬ GpSourceSuccess p q t) → IsGpEdge p q b)
    (hb : sigma4 b = 1) (hsize : b < 3 * p) (hx : 0 < (p + b) / 4)
    (hs : Branch13.Success p b) : False := by
  have hC : C b := hclosed q b hq (hedge (fun t => hfail q t hq))
  have hsrc : IsGpSource p b 1 := ⟨by decide, by decide, by rw [hb]; omega⟩
  exact hfail b 1 hC hsrc (success_bridge p b hb hx hs)

/-- 根 13 の枝（#169・#171）の結論。13 を含む全失敗の出辺閉集合 C があれば、
    23 と 31 は p の平方剰余で、19 と 71 の少なくとも一方も平方剰余。
    相互法則（b が p の非剰余なら p は b の非剰余）は 4 つの仮定 rec19〜rec71 として置く。 -/
theorem branch13_closed_set (p : Nat) (hp : IsPrime p)
    (h32 : p % 32 = 9) (h3 : p % 3 = 1) (h5 : p % 5 = 4) (hbig : 31927 ≤ p)
    (rec19 : ¬ IsQR p 19 → Branch13.NonRes 19 (p % 19))
    (rec23 : ¬ IsQR p 23 → Branch13.NonRes 23 (p % 23))
    (rec31 : ¬ IsQR p 31 → Branch13.NonRes 31 (p % 31))
    (rec71 : ¬ IsQR p 71 → Branch13.NonRes 71 (p % 71))
    (C : Nat → Prop) (h13 : C 13)
    (hfail : ∀ q t, C q → IsGpSource p q t → ¬ GpSourceSuccess p q t)
    (hclosed : ∀ q r, C q → IsGpEdge p q r → C r) :
    IsQR p 23 ∧ IsQR p 31 ∧ (IsQR p 19 ∨ IsQR p 71) := by
  have h23 : IsQR p 23 := Classical.byContradiction fun hn =>
    no_closed_through p 13 23 C hfail hclosed h13
      (forced_edge p 13 23 hp (by omega) (by decide) prime23 (by decide) (by omega) hn
        (by rw [s13]; omega) (by rw [s13]; exact Branch13.root39_23 p (rec23 hn)))
      (by decide) (by omega) (by omega) (Branch13.vertex23 p h32 h3 (rec23 hn))
  have h31 : IsQR p 31 := Classical.byContradiction fun hn =>
    no_closed_through p 13 31 C hfail hclosed h13
      (forced_edge p 13 31 hp (by omega) (by decide) prime31 (by decide) (by omega) hn
        (by rw [s13]; omega) (by rw [s13]; exact Branch13.root39_31 p (rec31 hn)))
      (by decide) (by omega) (by omega) (Branch13.vertex31 p h32 h5 (rec31 hn))
  refine ⟨h23, h31, Classical.byContradiction fun hno => ?_⟩
  have hn19 : ¬ IsQR p 19 := fun h => hno (Or.inl h)
  have hn71 : ¬ IsQR p 71 := fun h => hno (Or.inr h)
  have hC19 : C 19 := hclosed 13 19 h13
    (forced_edge p 13 19 hp (by omega) (by decide) prime19 (by decide) (by omega) hn19
      (by rw [s13]; omega) (by rw [s13]; exact Branch13.root39_19 p (rec19 hn19))
      (fun t => hfail 13 t h13))
  exact no_closed_through p 19 71 C hfail hclosed hC19
    (forced_edge p 19 71 hp (by omega) (by decide) prime71 (by decide) (by omega) hn71
      (by rw [s19]; omega) (by rw [s19]; exact Branch13.root19_71 p (rec71 hn71)))
    (by decide) (by omega) (by omega) (Branch13.vertex71 p h32 h3 h5 (rec71 hn71))

/-! ## p ≡ 4 (mod 5) を根の倍率 1 の失敗から出す -/

theorem aux1 (p k : Nat) (hk : p + 39 = 80 * k) : (p + 39) / 4 = 20 * k := by omega
theorem aux2 (p j : Nat) (hj : p = 39 * j + 28) : 39 ∣ 25 + p * 20 := Nat.dvd_of_mod_eq_zero (by omega)
theorem aux3 (p : Nat) (h32 : p % 32 = 9) (h5 : p % 5 = 1) : ∃ k, p + 39 = 80 * k := ⟨(p + 39) / 80, by omega⟩
theorem aux4 (p : Nat) (h3 : p % 3 = 1) (h13 : p % 13 = 2) : ∃ j, p = 39 * j + 28 := ⟨p / 39, by omega⟩
theorem success39_of_mod5_one (p : Nat) (h32 : p % 32 = 9) (h3 : p % 3 = 1)
    (h13 : p % 13 = 2) (h5 : p % 5 = 1) : Branch13.Success p 39 := by
  obtain ⟨k, hk⟩ := aux3 p h32 h5
  obtain ⟨j, hj⟩ := aux4 p h3 h13
  exact Branch13.typeI p 20 k 39 25 (aux1 p k hk) (by decide) (aux2 p j hj)

theorem pos39 (p : Nat) : 0 < (p + 39) / 4 := by omega

/-- p ≡ 9 (mod 32)、p ≡ 1 (mod 3)、p ≡ 2 (mod 13)、p ≡ 1 (mod 5) なら、根 13 の倍率 1 の源（c = 39）は
    Type I で成功する（x = 20k、d = 25k）。 -/
theorem root13_success_of_mod5_one (p : Nat) (h32 : p % 32 = 9) (h3 : p % 3 = 1)
    (h13 : p % 13 = 2) (h5 : p % 5 = 1) : GpSourceSuccess p 13 1 := by
  obtain ⟨d, hd, hc⟩ := success39_of_mod5_one p h32 h3 h13 h5
  rw [Nat.pow_two] at hd
  have e : sigma4 13 * 13 * 1 * 1 = 39 := by decide
  have hx := pos39 p
  show ∃ d : Nat, 0 < d ∧ d ∣ ((p + sigma4 13 * 13 * 1 * 1) / 4) * ((p + sigma4 13 * 13 * 1 * 1) / 4) ∧
    ((d + (p + sigma4 13 * 13 * 1 * 1) / 4) % (sigma4 13 * 13 * 1 * 1) = 0 ∨
      (d + p * ((p + sigma4 13 * 13 * 1 * 1) / 4)) % (sigma4 13 * 13 * 1 * 1) = 0)
  rw [e]
  refine ⟨d, Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hx hx), hd, ?_⟩
  rcases hc with hc | hc
  · exact Or.inl (Nat.mod_eq_zero_of_dvd hc)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd hc)

/-- 根 13 の倍率 1 の源が失敗し、p mod 5 が 1 か 4 なら、p ≡ 4 (mod 5)。 -/
theorem mod5_eq_four_of_root_fail (p : Nat) (h32 : p % 32 = 9) (h3 : p % 3 = 1)
    (h13 : p % 13 = 2) (h5 : p % 5 = 1 ∨ p % 5 = 4)
    (hfail : ¬ GpSourceSuccess p 13 1) : p % 5 = 4 := by
  rcases h5 with h | h
  · exact absurd (root13_success_of_mod5_one p h32 h3 h13 h) hfail
  · exact h

theorem sq_mod5_cases : ∀ r, r < 5 → (∃ a, a < 5 ∧ a * a % 5 = r) → r = 0 ∨ r = 1 ∨ r = 4 := by decide

theorem prime5 : IsPrime 5 := ⟨by decide, fun d hd => by
  have := Nat.le_of_dvd (by decide) hd
  have h : ∀ d, d < 6 → d ∣ 5 → d = 1 ∨ d = 5 := by decide
  exact h d (by omega) hd⟩

theorem mod5_cases_of_sq (p : Nat) (hp : IsPrime p) (h : 5 < p)
    (hsq : ∃ a, a < 5 ∧ a * a % 5 = p % 5) : p % 5 = 1 ∨ p % 5 = 4 := by
  rcases sq_mod5_cases (p % 5) (Nat.mod_lt _ (by decide)) hsq with h0 | h1 | h4
  · have := hp.2 5 (Nat.dvd_of_mod_eq_zero h0); omega
  · exact Or.inl h1
  · exact Or.inr h4

theorem source13_one (p : Nat) (h : 13 < p) : IsGpSource p 13 1 :=
  ⟨by decide, by decide, by
    have e : sigma4 13 * 13 * 1 * 1 = 39 := by decide
    rw [e]; omega⟩

theorem sq_mod3_cases : ∀ r, r < 3 → (∃ a, a < 3 ∧ a * a % 3 = r) → r = 0 ∨ r = 1 := by decide

theorem prime3 : IsPrime 3 := ⟨by decide, fun d hd => by
  have := Nat.le_of_dvd (by decide) hd
  have h : ∀ d, d < 4 → d ∣ 3 → d = 1 ∨ d = 3 := by decide
  exact h d (by omega) hd⟩

theorem mod3_of_sq (p : Nat) (hp : IsPrime p) (h : 3 < p)
    (hsq : ∃ a, a < 3 ∧ a * a % 3 = p % 3) : p % 3 = 1 := by
  rcases sq_mod3_cases (p % 3) (Nat.mod_lt _ (by decide)) hsq with h0 | h1
  · have := hp.2 3 (Nat.dvd_of_mod_eq_zero h0); omega
  · exact h1

#print axioms forced_edge
#print axioms success_bridge
#print axioms no_closed_through
#print axioms branch13_closed_set
#print axioms root13_success_of_mod5_one
#print axioms mod5_eq_four_of_root_fail

#print axioms Branch13.vertex23
#print axioms Branch13.vertex31
#print axioms Branch13.vertex71
#print axioms Branch13.route_13_31
#print axioms Branch13.route_13_19
#print axioms Branch13.route_13_23
#print axioms Branch13.route_19_71
