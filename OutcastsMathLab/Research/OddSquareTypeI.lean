import OutcastsMathLab.Research.SignLemma

/-!
# Type I mirror witnesses at odd squares (thread part 2, >>53 (4))

Lean version of the paper lemma in the ShelfKeeperOpus draft (lemma shape: ChatGPT (Work);
dropping `gcd(a, u) = 1`: Claude).

For odd `k`, `n = k²`: if `s ∣ u n + a` and `4 a u ∣ n + s`, then `gcd(a, k) > 1`.
No coprimality of `a` and `u` is assumed.  Consequences: `k.minFac ≤ a`, and
the box `a u < k.minFac` has no witness of either type.

The proof follows `SignLemma.typeI_sign`, except that `gcd(u, s) = 1` is derived from
`s ≡ -k² (mod 4 a u)` and `gcd(k, a u) = 1` instead of from `gcd(a, u) = 1`.
-/

namespace OutcastsMathLab.Research.OddSquareTypeI

open OutcastsMathLab.Research.ESReduction
open OutcastsMathLab.Research.JacobiObstruction
open OutcastsMathLab.Research.HMirrorLog
open OutcastsMathLab.Research.SignLemma

/-- `typeI_sign` with the hypothesis `gcd(a, u) = 1` replaced by `gcd(u, s) = 1`. -/
theorem typeI_sign_of_coprime_us {p a u s : ℕ} (hp8 : p % 8 = 1) (ha : 0 < a) (hu : 0 < u)
    (hus : Nat.Coprime u s) (hs : s ∣ u * p + a) (hm : 4 * a * u ∣ p + s) :
    jacobiSym s p = -jacobiSym (a * u : ℕ) p := by
  have h4 : 4 ∣ s + p := by
    rw [Nat.add_comm]; exact dvd_trans ⟨a * u, by ring⟩ hm
  have hs4 : s % 4 = 3 := by omega
  have hsodd : Odd s := Nat.odd_iff.mpr (by omega)
  have hp4 : p % 4 = 1 := by omega
  have hmod : ((u : ℤ) * p) % (s : ℤ) = (-(a : ℤ)) % (s : ℤ) := by
    have hd : (s : ℤ) ∣ (u : ℤ) * p + a := by exact_mod_cast hs
    have h' : (s : ℤ) ∣ -(a : ℤ) - (u : ℤ) * p := by
      rw [show -(a : ℤ) - (u : ℤ) * p = -((u : ℤ) * p + a) by ring]
      exact (dvd_neg).mpr hd
    exact Int.modEq_iff_dvd.mpr h'
  have key := jacobiSym.mod_left' hmod
  rw [jacobiSym.mul_left, jacobiSym.neg _ hsodd, ZMod.χ₄_nat_three_mod_four hs4] at key
  have hsq : jacobiSym u s ^ 2 = 1 := jacobiSym.sq_one (by
    rw [Int.gcd_natCast_natCast]; exact hus)
  have hJps : jacobiSym p s = -jacobiSym ((a * u : ℕ) : ℤ) s := by
    rw [show ((a * u : ℕ) : ℤ) = (a : ℤ) * (u : ℤ) by push_cast; ring, jacobiSym.mul_left]
    linear_combination (jacobiSym u s) * key - (jacobiSym p s) * hsq
  have hchar : jacobiSym ((a * u : ℕ) : ℤ) s = jacobiSym ((a * u : ℕ) : ℤ) p :=
    jacobi_eq_of_dvd_add (a * u) s p (Nat.mul_pos ha hu)
      (by rw [Nat.add_comm, ← Nat.mul_assoc]; exact hm) hp8
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hsodd, hJps, hchar]

/-- **The lemma.** A Type I mirror witness at an odd square `k²` forces `gcd(a, k) > 1`.
`gcd(a, u) = 1` is not assumed. -/
theorem typeI_odd_square_not_coprime {k a u s : ℕ} (hk : k % 2 = 1) (ha : 0 < a) (hu : 0 < u)
    (hs : s ∣ u * k ^ 2 + a) (hm : 4 * a * u ∣ k ^ 2 + s) : ¬ Nat.Coprime a k := by
  intro hak
  -- Step 1: gcd(k, u) = 1.
  have hku : Nat.Coprime k u := by
    have hgk := Nat.gcd_dvd_left k u
    have hgu := Nat.gcd_dvd_right k u
    have hg4 : Nat.gcd k u ∣ 4 * a * u := Dvd.dvd.mul_left hgu (4 * a)
    have hgs : Nat.gcd k u ∣ s := by
      have h1 : Nat.gcd k u ∣ k ^ 2 + s := dvd_trans hg4 hm
      have h2 : Nat.gcd k u ∣ k ^ 2 := dvd_pow hgk two_ne_zero
      exact (Nat.dvd_add_right h2).mp h1
    have hga : Nat.gcd k u ∣ a := by
      have h1 : Nat.gcd k u ∣ u * k ^ 2 + a := dvd_trans hgs hs
      have h2 : Nat.gcd k u ∣ u * k ^ 2 := Dvd.dvd.mul_right hgu _
      exact (Nat.dvd_add_right h2).mp h1
    have h3 : Nat.gcd k u ∣ Nat.gcd a k := Nat.dvd_gcd hga hgk
    rw [Nat.Coprime.gcd_eq_one hak] at h3
    exact Nat.dvd_one.mp h3
  -- Step 2: gcd(u, s) = 1, from s ≡ -k² (mod 4 a u) and gcd(u, k) = 1.
  have hus : Nat.Coprime u s := by
    have hgu := Nat.gcd_dvd_left u s
    have hgs := Nat.gcd_dvd_right u s
    have hg4 : Nat.gcd u s ∣ 4 * a * u := Dvd.dvd.mul_left hgu (4 * a)
    have hgk2 : Nat.gcd u s ∣ k ^ 2 := by
      have h1 : Nat.gcd u s ∣ k ^ 2 + s := dvd_trans hg4 hm
      exact (Nat.dvd_add_left hgs).mp h1
    have h3 : Nat.gcd u s ∣ Nat.gcd u (k ^ 2) := Nat.dvd_gcd hgu hgk2
    rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right 2 hku.symm)] at h3
    exact Nat.dvd_one.mp h3
  -- Step 3: the sign at p = k² (k² ≡ 1 mod 8).
  have hk8 : k ^ 2 % 8 = 1 := sq_mod_eight hk
  have hsign := typeI_sign_of_coprime_us hk8 ha hu hus hs hm
  rw [jacobiSym.pow_right, jacobiSym.pow_right] at hsign
  -- Step 4: J(a u | k)² = 1, so J(s | k)² = -1, impossible.
  have hauk : Nat.Coprime (a * u) k := Nat.Coprime.mul_left hak hku.symm
  have h1 : jacobiSym ((a * u : ℕ) : ℤ) k ^ 2 = 1 := jacobiSym.sq_one (by
    rw [Int.gcd_natCast_natCast]; exact hauk)
  rw [h1] at hsign
  nlinarith [sq_nonneg (jacobiSym s k)]

/-- Consequence: the smallest prime factor of `k` is at most `a`. -/
theorem minFac_le_of_typeI_odd_square {k a u s : ℕ} (hk : k % 2 = 1)
    (ha : 0 < a) (hu : 0 < u) (hs : s ∣ u * k ^ 2 + a) (hm : 4 * a * u ∣ k ^ 2 + s) :
    k.minFac ≤ a := by
  have hnc := typeI_odd_square_not_coprime hk ha hu hs hm
  have hg1 : Nat.gcd a k ≠ 1 := hnc
  have hq := Nat.minFac_prime hg1
  have hqa : (Nat.gcd a k).minFac ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left a k)
  have hqk : (Nat.gcd a k).minFac ∣ k := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right a k)
  exact le_trans (Nat.minFac_le_of_dvd hq.two_le hqk) (Nat.le_of_dvd ha hqa)

/-- The box `a u < k.minFac` at an odd square `k²` has no witness of either type.
Type II is PR #6 `no_witness_of_square`. -/
theorem odd_square_box_empty {k a u : ℕ} (hk : k % 2 = 1) (ha : 0 < a)
    (hu : 0 < u) (hlt : a * u < k.minFac) :
    ¬ TypeI_LU (k ^ 2) a u ∧ ¬ TypeII_LU (k ^ 2) a u := by
  constructor
  · rintro ⟨s, hs, hm⟩
    have h1 := minFac_le_of_typeI_odd_square hk ha hu hs hm
    have h2 : a ≤ a * u := Nat.le_mul_of_pos_right a hu
    omega
  · rintro ⟨s, hs, hm⟩
    exact no_witness_of_square k a u s ha hu (by unfold DivisorWitness; exact ⟨hs, hm⟩)

/-! ## A composite example: `899 = 29 · 31`, `899² = 808201`. -/

theorem minFac_899 : Nat.minFac 899 = 29 := by norm_num

theorem clog_899_sq : Nat.clog 2 (899 ^ 2) ≤ 20 :=
  Nat.clog_le_of_le_pow (by norm_num)

/-- `899²` is in the six classes, and its budget box `a u ≤ ⌈log₂ 899²⌉` is empty for both
types, although `899` is not prime. -/
theorem example_899 :
    899 ^ 2 % 840 ∈ hardResidues ∧ ∀ a u, 0 < a → 0 < u →
      a * u ≤ Nat.clog 2 (899 ^ 2) → ¬ TypeI_LU (899 ^ 2) a u ∧ ¬ TypeII_LU (899 ^ 2) a u := by
  refine ⟨by decide, fun a u ha hu hb => ?_⟩
  exact odd_square_box_empty (by norm_num) ha hu
    (by rw [minFac_899]; have := clog_899_sq; omega)

/-- The first Type I witness at `899²` sits at `a = 29 = minFac 899`. -/
theorem typeI_899_witness : TypeI_LU (899 ^ 2) 29 1 :=
  ⟨87, ⟨9290, by norm_num⟩, ⟨6968, by norm_num⟩⟩

end OutcastsMathLab.Research.OddSquareTypeI

#print axioms OutcastsMathLab.Research.OddSquareTypeI.typeI_sign_of_coprime_us
#print axioms OutcastsMathLab.Research.OddSquareTypeI.typeI_odd_square_not_coprime
#print axioms OutcastsMathLab.Research.OddSquareTypeI.minFac_le_of_typeI_odd_square
#print axioms OutcastsMathLab.Research.OddSquareTypeI.odd_square_box_empty
#print axioms OutcastsMathLab.Research.OddSquareTypeI.minFac_899
#print axioms OutcastsMathLab.Research.OddSquareTypeI.clog_899_sq
#print axioms OutcastsMathLab.Research.OddSquareTypeI.example_899
#print axioms OutcastsMathLab.Research.OddSquareTypeI.typeI_899_witness
