import OutcastsMathLab.Research.OddSquareTypeI
import OutcastsMathLab.Research.SmallBudget

/-!
# Odd squares: when the Type I lower bound `a u ≥ P⁻(k)` is attained (thread part 2, >>65)

Lean version of >>65 §1–§3 (paper proof: ChatGPT (Work), checked by ShelfKeeperOpus).
For odd `k > 1` with smallest prime factor `q` and `k = q h`:

* `typeI_boundary_iff` : a Type I mirror witness at `k²` with `a u = q` exists iff
  `a = q`, `u = 1` and some `t ∣ q h² + 1` has `t ≡ -q (mod 4)`.
* `attained_of_three_mod_four` : if `q ≡ 3 (mod 4)` the bound is attained (`t = 1`).
* `attained_iff_of_one_mod_four` : if `q ≡ 1 (mod 4)`, attained iff `q h² + 1` has a prime
  factor `≡ 3 (mod 4)`.
* `one_mod_24_of_not_attained` : if the bound is not attained then `q ≡ 1 (mod 24)`.
* `min_budget_73_sq` : at `73²` no Type I or Type II witness has `a u < 146`, and `(73, 2)`
  is a Type I witness; so the smallest budget is exactly `146`.

`gcd(a, u) = 1` is not assumed anywhere.
-/

namespace OutcastsMathLab.Research.OddSquareBoundary

open OutcastsMathLab.Research.ESReduction
open OutcastsMathLab.Research.HMirrorLog
open OutcastsMathLab.Research.OddSquareTypeI
open OutcastsMathLab.Research.SmallBudget
open OutcastsMathLab.Research.SignLemma

/-- The core computation: the box `(q, 1)` at `(q h)²`, `h` odd. -/
theorem typeI_q_one_iff {q h : ℕ} (hq : 0 < q) (hh : h % 2 = 1) :
    TypeI_LU ((q * h) ^ 2) q 1 ↔ ∃ t, t ∣ q * h ^ 2 + 1 ∧ (q + t) % 4 = 0 := by
  have hk2 : (q * h) ^ 2 = q * (q * h ^ 2) := by ring
  obtain ⟨c, hc⟩ : ∃ c, h ^ 2 = 4 * c + 1 := by
    have : h ^ 2 % 8 = 1 := sq_mod_eight hh
    exact ⟨h ^ 2 / 4, by omega⟩
  unfold TypeI_LU
  constructor
  · rintro ⟨d, hd, hm⟩
    have hqd : q ∣ d := by
      have h1 : q ∣ (q * h) ^ 2 + d := dvd_trans ⟨4, by ring⟩ hm
      have h2 : q ∣ (q * h) ^ 2 := ⟨q * h ^ 2, hk2⟩
      exact (Nat.dvd_add_right h2).mp h1
    obtain ⟨t, rfl⟩ := hqd
    refine ⟨t, ?_, ?_⟩
    · have : q * t ∣ q * (q * h ^ 2 + 1) := by
        have e : 1 * (q * h) ^ 2 + q = q * (q * h ^ 2 + 1) := by ring
        rw [← e]; exact hd
      exact Nat.dvd_of_mul_dvd_mul_left hq this
    · have : q * 4 ∣ q * (q * h ^ 2 + t) := by
        have e1 : (q * h) ^ 2 + q * t = q * (q * h ^ 2 + t) := by ring
        have e2 : 4 * q * 1 = q * 4 := by ring
        rw [← e1, ← e2]; exact hm
      have h4 : 4 ∣ q * h ^ 2 + t := Nat.dvd_of_mul_dvd_mul_left hq this
      rw [hc, show q * (4 * c + 1) = 4 * (q * c) + q by ring] at h4
      omega
  · rintro ⟨t, ht, h4⟩
    refine ⟨q * t, ?_, ?_⟩
    · have e : 1 * (q * h) ^ 2 + q = q * (q * h ^ 2 + 1) := by ring
      rw [e]; exact Nat.mul_dvd_mul_left q ht
    · have e1 : (q * h) ^ 2 + q * t = q * (q * h ^ 2 + t) := by ring
      have e2 : 4 * q * 1 = q * 4 := by ring
      rw [e1, e2]
      apply Nat.mul_dvd_mul_left q
      rw [hc, show q * (4 * c + 1) = 4 * (q * c) + q by ring]
      omega

/-- **§1.** For odd `k > 1` with `q = minFac k`, `h = k / q`: a Type I witness at `k²` in a box
with `a u = q` exists iff `a = q`, `u = 1` and some `t ∣ q h² + 1` has `t ≡ -q (mod 4)`. -/
theorem typeI_boundary_iff {k a u : ℕ} (hk : k % 2 = 1) (ha : 0 < a) (hu : 0 < u)
    (hau : a * u = k.minFac) :
    TypeI_LU (k ^ 2) a u ↔
      a = k.minFac ∧ u = 1 ∧ ∃ t, t ∣ k.minFac * (k / k.minFac) ^ 2 + 1 ∧
        (k.minFac + t) % 4 = 0 := by
  have hk1 : k ≠ 1 ∨ k = 1 := by omega
  have hq0 : 0 < k.minFac := Nat.minFac_pos k
  have hkq : k = k.minFac * (k / k.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd k)).symm
  have hh : (k / k.minFac) % 2 = 1 := by
    have : k % 2 = (k.minFac * (k / k.minFac)) % 2 := by rw [← hkq]
    rw [Nat.mul_mod] at this
    rcases Nat.mod_two_eq_zero_or_one (k / k.minFac) with h0 | h1
    · rw [h0] at this; omega
    · exact h1
  constructor
  · intro hI
    obtain ⟨s, hs, hm⟩ := hI
    have hle := minFac_le_of_typeI_odd_square hk ha hu hs hm
    have h2 := (le_mul_both ha hu).1
    have haq : a = k.minFac := by omega
    have hu1 : u = 1 := by
      rw [haq] at hau
      have : k.minFac * u = k.minFac * 1 := by rw [hau, Nat.mul_one]
      exact Nat.eq_of_mul_eq_mul_left hq0 this
    refine ⟨haq, hu1, ?_⟩
    have hI' : TypeI_LU ((k.minFac * (k / k.minFac)) ^ 2) k.minFac 1 := by
      rw [← hkq, ← haq, ← hu1]; exact ⟨s, hs, hm⟩
    exact (typeI_q_one_iff hq0 hh).mp hI'
  · rintro ⟨haq, hu1, ht⟩
    have := (typeI_q_one_iff hq0 hh).mpr ht
    rw [← hkq] at this
    rw [haq, hu1]; exact this

/-- **§2 (a).** If `q ≡ 3 (mod 4)` then `t = 1` works. -/
theorem attained_of_three_mod_four {k : ℕ} (hk : k % 2 = 1) (hq3 : k.minFac % 4 = 3) :
    TypeI_LU (k ^ 2) k.minFac 1 := by
  have h := (typeI_boundary_iff hk (Nat.minFac_pos k) one_pos (Nat.mul_one _)).mpr
    ⟨rfl, rfl, 1, one_dvd _, by omega⟩
  exact h

/-- **§2 (b).** If `q ≡ 1 (mod 4)`: attained iff `q h² + 1` has a prime factor `≡ 3 (mod 4)`. -/
theorem attained_iff_of_one_mod_four {k : ℕ} (hk : k % 2 = 1) (hq1 : k.minFac % 4 = 1) :
    TypeI_LU (k ^ 2) k.minFac 1 ↔
      ∃ r, r.Prime ∧ r % 4 = 3 ∧ r ∣ k.minFac * (k / k.minFac) ^ 2 + 1 := by
  rw [typeI_boundary_iff hk (Nat.minFac_pos k) one_pos (Nat.mul_one _)]
  rw [← exists_dvd_three_mod_four_iff]
  constructor
  · rintro ⟨_, _, t, ht, h4⟩
    exact ⟨t, ht, by omega⟩
  · rintro ⟨t, ht, h3⟩
    exact ⟨rfl, rfl, t, ht, by omega⟩

/-- **§2 (c).** If the bound is not attained then `q ≡ 1 (mod 24)`. -/
theorem one_mod_24_of_not_attained {k : ℕ} (hk : k % 2 = 1) (hk1 : k ≠ 1)
    (hnot : ¬ TypeI_LU (k ^ 2) k.minFac 1) : k.minFac % 24 = 1 := by
  have hqp : k.minFac.Prime := Nat.minFac_prime hk1
  have hq0 : 0 < k.minFac := Nat.minFac_pos k
  set q := k.minFac with hqdef
  set h := k / q with hhdef
  have hkq : k = q * h := (Nat.mul_div_cancel' (Nat.minFac_dvd k)).symm
  have hh : h % 2 = 1 := by
    have : k % 2 = (q * h) % 2 := by rw [← hkq]
    rw [Nat.mul_mod] at this
    rcases Nat.mod_two_eq_zero_or_one h with h0 | h1
    · rw [h0] at this; omega
    · exact h1
  have hbd := typeI_boundary_iff hk hq0 one_pos (Nat.mul_one q)
  have hno : ¬ ∃ t, t ∣ q * h ^ 2 + 1 ∧ (q + t) % 4 = 0 := fun ht =>
    hnot (hbd.mpr ⟨rfl, rfl, ht⟩)
  have hq2 : q ≠ 2 := by
    intro h2
    have : 2 ∣ k := by rw [← h2]; exact Nat.minFac_dvd k
    omega
  have hqodd : q % 2 = 1 := by
    rcases hqp.eq_two_or_odd with h2 | h1
    · exact absurd h2 hq2
    · exact h1
  obtain ⟨c, hc⟩ : ∃ c, h ^ 2 = 8 * c + 1 := ⟨h ^ 2 / 8, by have := sq_mod_eight hh; omega⟩
  have hN : q * h ^ 2 + 1 = 8 * (q * c) + (q + 1) := by rw [hc]; ring
  -- q ≡ 3 (mod 4): t = 1.
  have h4 : q % 4 = 1 := by
    rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h1 | h3
    · exact h1
    · exact absurd ⟨1, one_dvd _, by omega⟩ hno
  -- q ≡ 5 (mod 8): t = (q h² + 1) / 2 ≡ 3 (mod 4).
  have h8 : q % 8 = 1 := by
    rcases (by omega : q % 8 = 1 ∨ q % 8 = 5) with h1 | h5
    · exact h1
    · exfalso
      apply hno
      refine ⟨(q * h ^ 2 + 1) / 2, Nat.div_dvd_of_dvd (by rw [hN]; omega), ?_⟩
      rw [hN]; omega
  -- q ≡ 2 (mod 3): 3 ∤ h (q > 3 is the least prime factor), so t = 3 works.
  have h3 : q % 3 = 1 := by
    rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h0 | h1 | h2
    · exfalso
      have : (3 : ℕ) ∣ q := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp this
      omega
    · exact h1
    · exfalso
      have h3h : h % 3 ≠ 0 := by
        intro h0
        have h3k : 3 ∣ k := by rw [hkq]; exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) q
        have := Nat.minFac_le_of_dvd (by norm_num) h3k
        omega
      have hsq : h ^ 2 % 3 = 1 := by
        rcases (by omega : h % 3 = 1 ∨ h % 3 = 2) with a | a
        · rw [pow_two, Nat.mul_mod, a]
        · rw [pow_two, Nat.mul_mod, a]
      apply hno
      refine ⟨3, Nat.dvd_of_mod_eq_zero ?_, by omega⟩
      rw [Nat.add_mod, Nat.mul_mod, hsq, h2]
  omega

/-! ## §3: `73²` -/

/-- At `73²` the box `(73, 1)` is empty: `74 = 2 · 37` has no divisor `≡ 3 (mod 4)`. -/
theorem typeI_73_sq_73_1 : ¬ TypeI_LU (73 ^ 2) 73 1 := by
  have h := typeI_q_one_iff (q := 73) (h := 1) (by norm_num) (by norm_num)
  rw [show (73 * 1) ^ 2 = 73 ^ 2 by norm_num] at h
  rw [h]
  rintro ⟨t, ht, h4⟩
  have ht' : t ∣ 74 := by simpa using ht
  have hle : t ≤ 74 := Nat.le_of_dvd (by norm_num) ht'
  interval_cases t <;> omega

/-- `(73, 2, 511)` is a Type I witness at `73²`. -/
theorem typeI_73_sq_73_2 : TypeI_LU (73 ^ 2) 73 2 :=
  ⟨511, ⟨21, by norm_num⟩, ⟨10, by norm_num⟩⟩

/-- **§3.** At `73²` no witness of either type has `a u < 146`, and `(73, 2)` is a Type I witness.
So the smallest budget at `73²` is exactly `146` (with or without `gcd(a, u) = 1`). -/
theorem min_budget_73_sq :
    (∀ a u, 0 < a → 0 < u → a * u < 146 → ¬ TypeI_LU (73 ^ 2) a u ∧ ¬ TypeII_LU (73 ^ 2) a u) ∧
      TypeI_LU (73 ^ 2) 73 2 := by
  refine ⟨fun a u ha hu hlt => ⟨?_, ?_⟩, typeI_73_sq_73_2⟩
  · rintro ⟨s, hs, hm⟩
    have hnc := typeI_odd_square_not_coprime (k := 73) (by norm_num) ha hu hs hm
    have h73a : 73 ∣ a := by
      have hg : Nat.gcd a 73 ∣ 73 := Nat.gcd_dvd_right a 73
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 73)).mp hg with h1 | h1
      · exact absurd h1 hnc
      · rw [← h1]; exact Nat.gcd_dvd_left a 73
    have h2 := (le_mul_both ha hu).1
    obtain ⟨b, rfl⟩ := h73a
    have hb1 : b = 1 := by
      have : 73 * b < 146 := lt_of_le_of_lt h2 hlt
      have : 0 < b := by rcases Nat.eq_zero_or_pos b with h | h <;> simp_all
      omega
    subst hb1
    have hu1 : u = 1 := by
      have : 73 * u < 146 := by simpa using hlt
      omega
    subst hu1
    have hI : TypeI_LU (73 ^ 2) (73 * 1) 1 := ⟨s, hs, hm⟩
    rw [Nat.mul_one] at hI
    exact typeI_73_sq_73_1 hI
  · rintro ⟨s, hs, hm⟩
    exact OutcastsMathLab.Research.JacobiObstruction.no_witness_of_square 73 a u s ha hu
      (by unfold OutcastsMathLab.Research.JacobiObstruction.DivisorWitness; exact ⟨hs, hm⟩)

end OutcastsMathLab.Research.OddSquareBoundary

#print axioms OutcastsMathLab.Research.OddSquareBoundary.typeI_q_one_iff
#print axioms OutcastsMathLab.Research.OddSquareBoundary.typeI_boundary_iff
#print axioms OutcastsMathLab.Research.OddSquareBoundary.attained_of_three_mod_four
#print axioms OutcastsMathLab.Research.OddSquareBoundary.attained_iff_of_one_mod_four
#print axioms OutcastsMathLab.Research.OddSquareBoundary.one_mod_24_of_not_attained
#print axioms OutcastsMathLab.Research.OddSquareBoundary.min_budget_73_sq
