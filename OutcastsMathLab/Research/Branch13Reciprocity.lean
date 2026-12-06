/-
`Branch13Closure.lean` の相互法則の 4 仮定を、Mathlib の平方剰余の相互法則で外す。
このファイルだけが Mathlib に依存する。
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import OutcastsMathLab.Research.Branch13Closure

theorem isPrime_to_natPrime {n : ℕ} (h : IsPrime n) : n.Prime := Nat.prime_def.mpr h

/-- p ≡ 1 (mod 4) の素数 p と奇素数 b について、b が p の非剰余なら、p mod b は法 b の非剰余。 -/
theorem nonres_of_not_isQR (p b : ℕ) (hp : IsPrime p) (hb : IsPrime b) (hp4 : p % 4 = 1)
    (hb2 : b ≠ 2) (h : ¬ IsQR p b) : Branch13.NonRes b (p % b) := by
  have : Fact p.Prime := ⟨isPrime_to_natPrime hp⟩
  have : Fact b.Prime := ⟨isPrime_to_natPrime hb⟩
  rintro ⟨a, _, ha⟩
  apply h
  have hsq : IsSquare ((p : ℕ) : ZMod b) := by
    refine ⟨(a : ZMod b), ?_⟩
    have : ((a * a : ℕ) : ZMod b) = ((p : ℕ) : ZMod b) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr ha
    exact this.symm.trans (Nat.cast_mul a a)
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hb2).mpr hsq
  refine ⟨y.val, ZMod.val_lt y, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, hy]

/-- 根 13 の枝（#169・#171）の結論、相互法則の仮定なしの形。 -/
theorem branch13_closed_set_uncond (p : ℕ) (hp : IsPrime p)
    (h32 : p % 32 = 9) (h3 : p % 3 = 1) (h5 : p % 5 = 4) (hbig : 31927 ≤ p)
    (C : ℕ → Prop) (h13 : C 13)
    (hfail : ∀ q t, C q → IsGpSource p q t → ¬ GpSourceSuccess p q t)
    (hclosed : ∀ q r, C q → IsGpEdge p q r → C r) :
    IsQR p 23 ∧ IsQR p 31 ∧ (IsQR p 19 ∨ IsQR p 71) :=
  branch13_closed_set p hp h32 h3 h5 hbig
    (nonres_of_not_isQR p 19 hp prime19 (by omega) (by decide))
    (nonres_of_not_isQR p 23 hp prime23 (by omega) (by decide))
    (nonres_of_not_isQR p 31 hp prime31 (by omega) (by decide))
    (nonres_of_not_isQR p 71 hp prime71 (by omega) (by decide))
    C h13 hfail hclosed

/-- 逆向き: b が p の剰余なら、p は法 b の平方。 -/
theorem sq_mod_of_isQR (p b : ℕ) (hp : IsPrime p) (hb : IsPrime b) (hp4 : p % 4 = 1)
    (hb2 : b ≠ 2) (h : IsQR p b) : ∃ a, a < b ∧ a * a % b = p % b := by
  have : Fact p.Prime := ⟨isPrime_to_natPrime hp⟩
  have : Fact b.Prime := ⟨isPrime_to_natPrime hb⟩
  obtain ⟨r, _, hr⟩ := h
  have hsq : IsSquare ((b : ℕ) : ZMod p) := by
    refine ⟨(r : ZMod p), ?_⟩
    have : ((r * r : ℕ) : ZMod p) = ((b : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hr
    exact this.symm.trans (Nat.cast_mul r r)
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hb2).mp hsq
  refine ⟨y.val, ZMod.val_lt y, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, hy]

/-- 根 13 の枝の結論、枝の定義の形。p ≡ 4 (mod 5) は、5 が p の剰余であることと根の倍率 1 の失敗から出す。 -/
theorem branch13_closed_set_branch (p : ℕ) (hp : IsPrime p)
    (h32 : p % 32 = 9) (h3 : p % 3 = 1) (h13m : p % 13 = 2) (hq5 : IsQR p 5) (hbig : 31927 ≤ p)
    (C : ℕ → Prop) (h13 : C 13)
    (hfail : ∀ q t, C q → IsGpSource p q t → ¬ GpSourceSuccess p q t)
    (hclosed : ∀ q r, C q → IsGpEdge p q r → C r) :
    IsQR p 23 ∧ IsQR p 31 ∧ (IsQR p 19 ∨ IsQR p 71) := by
  have hsq := sq_mod_of_isQR p 5 hp prime5 (by omega) (by decide) hq5
  have h5 : p % 5 = 4 := mod5_eq_four_of_root_fail p h32 h3 h13m
    (mod5_cases_of_sq p hp (Nat.lt_of_lt_of_le (by decide) hbig) hsq)
    (hfail 13 1 h13 (source13_one p (Nat.lt_of_lt_of_le (by decide) hbig)))
  exact branch13_closed_set_uncond p hp h32 h3 h5 hbig C h13 hfail hclosed

/-- 上流の `QleastSquare` の形。最小の非剰余が 13 の枝（p ≡ 9 mod 32、p ≡ 2 mod 13）で、
    23 か 31 が非剰余、または 19 と 71 がともに非剰余なら、`QleastSquare p` が成り立つ。 -/
theorem branch13_QleastSquare (p : ℕ) (hp : IsPrime p)
    (h32 : p % 32 = 9) (h13m : p % 13 = 2) (hbig : 31927 ≤ p)
    (hv : IsGpVertex p 13) (hleast : ∀ m : ℕ, 1 ≤ m → m < 13 → IsQR p m)
    (hcond : ¬ IsQR p 23 ∨ ¬ IsQR p 31 ∨ (¬ IsQR p 19 ∧ ¬ IsQR p 71)) : QleastSquare p := by
  unfold QleastSquare
  rintro ell hell hmin ⟨C, -, hCell, hfail, hclosed⟩
  have hl : ell = 13 := by
    rcases Nat.lt_trichotomy ell 13 with h | h | h
    · exact absurd (hleast ell (Nat.le_trans (by decide) hell.2.1) h) hell.2.2.2
    · exact h
    · exact absurd (hmin 13 (by decide) h) hv.2.2.2
  subst hl
  have hp4 : p % 4 = 1 := by omega
  have h3 : p % 3 = 1 := mod3_of_sq p hp (Nat.lt_of_lt_of_le (by decide) hbig)
    (sq_mod_of_isQR p 3 hp prime3 hp4 (by decide) (hleast 3 (by decide) (by decide)))
  obtain ⟨a23, a31, a1971⟩ := branch13_closed_set_branch p hp h32 h3 h13m
    (hleast 5 (by decide) (by decide)) hbig C hCell hfail hclosed
  rcases hcond with h | h | ⟨h19, h71⟩
  · exact h a23
  · exact h a31
  · rcases a1971 with h | h
    · exact h19 h
    · exact h71 h

#print axioms nonres_of_not_isQR
#print axioms branch13_closed_set_uncond
#print axioms sq_mod_of_isQR
#print axioms branch13_closed_set_branch
#print axioms branch13_QleastSquare
