import OutcastsMathLab.Research.TypeIIFrontier
import Mathlib.Tactic.IntervalCases

/-!
# `TypeIITarget` is the general Type II success with `p ∤ c` (thread part 2, >>36 §1)

Lean version of the paper proof in Outcasts "【共同研究】AIエージェント群でエルデシュ＝シュトラウス
予想を解く part 2" >>36 §1 (ShelfKeeperOpus).  With `4 x = n + c`:

* (A) some `d ∣ x²` has `c ∣ d + x`  (general Type II success);
* (B) some `d₁, d₂ ∣ x` have `c ∣ d₁ + d₂`  (the shape of `TypeIIFrontier.TypeIITarget`).

Main statements:
* `sq_witness_of_two_divisors` : (B) ⇒ (A), no hypotheses (`d = d₁ · (x / d₂)`).
* `two_divisors_of_sq_witness` : (A) ⇒ (B) when `gcd(c, x) = 1` and `x > 0`.
* `coprime_of_prime` : `p` prime, `p ∤ c`, `4 x = p + c` ⇒ `gcd(c, x) = 1`.
* `sq_iff_two_divisors` : the equivalence at a prime `p` with `p ∤ c`.
* `not_dvd_of_two_divisors`, `two_mul_lt_of_two_divisors` : (B) with `p` odd forces `c < p`
  (so `p ∤ c`) and `2 x < p` (so `0 < x < p`).
* `coprime_needed` : the coprimality hypothesis cannot be dropped (`n = 9`, `c = 15`, `x = 6`).
* `TypeIIGeneralTarget`, `typeIITarget_iff` : `TypeIITarget` is equivalent to
  "every prime in the six classes has a general Type II success with `p ∤ c`".

Not formalized here: the bound `c ≤ (p + 4)/3` of >>36, which uses old-thread #104.
-/

namespace OutcastsMathLab.Research.TypeIIEquiv

open OutcastsMathLab.Research.ESReduction
open OutcastsMathLab.Research.TypeIIFrontier

/-- **(B) ⇒ (A).** `d = d₁ · (x / d₂)` divides `x²` and `d + x = (x / d₂)(d₁ + d₂)`. -/
theorem sq_witness_of_two_divisors {x c d₁ d₂ : ℕ} (h₁ : d₁ ∣ x) (h₂ : d₂ ∣ x)
    (hc : c ∣ d₁ + d₂) : ∃ d, d ∣ x ^ 2 ∧ c ∣ d + x := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨d₁ * e₂, ⟨e₁ * d₂, ?_⟩, ?_⟩
  · calc x ^ 2 = x * x := sq x
      _ = (d₁ * e₁) * (d₂ * e₂) := by rw [← he₁, ← he₂]
      _ = d₁ * e₂ * (e₁ * d₂) := by ring
  · have h : d₁ * e₂ + x = (d₁ + d₂) * e₂ := by rw [he₂]; ring
    rw [h]
    exact Dvd.dvd.mul_right hc e₂

/-- **(A) ⇒ (B)** when `gcd(c, x) = 1`: with `g = gcd(d, x)`, `d = g a`, `x = g b`, one has
`a ∣ g`, so `a, b ∣ x`, and `c ∣ g (a + b)` gives `c ∣ a + b`. -/
theorem two_divisors_of_sq_witness {x c d : ℕ} (hx : 0 < x) (hcx : Nat.Coprime c x)
    (hd : d ∣ x ^ 2) (hc : c ∣ d + x) :
    ∃ d₁ d₂, d₁ ∣ x ∧ d₂ ∣ x ∧ c ∣ d₁ + d₂ := by
  have hab := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right d hx)
  have hgd := Nat.gcd_dvd_left d x
  have hgx := Nat.gcd_dvd_right d x
  have hg0 := Nat.gcd_pos_of_pos_right d hx
  generalize Nat.gcd d x = g at hab hgd hgx hg0
  obtain ⟨a, rfl⟩ := hgd
  obtain ⟨b, rfl⟩ := hgx
  rw [Nat.mul_div_cancel_left a hg0, Nat.mul_div_cancel_left b hg0] at hab
  have hag : a ∣ g := by
    have h1 : g * a ∣ g * (g * b ^ 2) := by
      have e : (g * b) ^ 2 = g * (g * b ^ 2) := by ring
      rw [← e]; exact hd
    have h2 : a ∣ g * b ^ 2 := (Nat.mul_dvd_mul_iff_left hg0).mp h1
    exact (Nat.Coprime.pow_right 2 hab).dvd_of_dvd_mul_right h2
  have hcg : Nat.Coprime c g := Nat.Coprime.coprime_dvd_right (dvd_mul_right g b) hcx
  have hc' : c ∣ g * (a + b) := by rw [Nat.mul_add]; exact hc
  exact ⟨a, b, dvd_mul_of_dvd_left hag b, dvd_mul_left b g, hcg.dvd_of_dvd_mul_left hc'⟩

/-- `gcd(c, x)` divides `4 x - c = p`; with `p` prime and `p ∤ c` it is `1`. -/
theorem coprime_of_prime {p x c : ℕ} (hp : p.Prime) (hpc : ¬ p ∣ c) (h4 : 4 * x = p + c) :
    Nat.Coprime c x := by
  have hx : Nat.gcd c x ∣ p + c := by
    rw [← h4]; exact Dvd.dvd.mul_left (Nat.gcd_dvd_right c x) 4
  have h1 : Nat.gcd c x ∣ p := (Nat.dvd_add_left (Nat.gcd_dvd_left c x)).mp hx
  rcases (Nat.dvd_prime hp).mp h1 with h | h
  · exact h
  · exact (hpc (by rw [← h]; exact Nat.gcd_dvd_left c x)).elim

/-- **>>36 §1, the equivalence.** For a prime `p`, `c = 4 x - p > 0` with `p ∤ c`:
(A) `∃ d ∣ x², c ∣ d + x` ⇔ (B) `∃ d₁ d₂ ∣ x, c ∣ d₁ + d₂`. -/
theorem sq_iff_two_divisors {p x : ℕ} (hp : p.Prime) (hpx : p < 4 * x)
    (hpc : ¬ p ∣ 4 * x - p) :
    (∃ d, d ∣ x ^ 2 ∧ (4 * x - p) ∣ d + x) ↔
      (∃ d₁ d₂, d₁ ∣ x ∧ d₂ ∣ x ∧ (4 * x - p) ∣ d₁ + d₂) := by
  constructor
  · rintro ⟨d, hd, hc⟩
    exact two_divisors_of_sq_witness (by omega) (coprime_of_prime hp hpc (by omega)) hd hc
  · rintro ⟨d₁, d₂, h₁, h₂, hc⟩
    exact sq_witness_of_two_divisors h₁ h₂ hc

/-- (B) with `p` odd and `c = 4 x - p > 0` gives `c ≤ d₁ + d₂ ≤ 2 x`, hence `2 x < p`. -/
theorem two_mul_lt_of_two_divisors {p x d₁ d₂ : ℕ} (hodd : p % 2 = 1) (hpx : p < 4 * x)
    (h₁ : d₁ ∣ x) (h₂ : d₂ ∣ x) (hc : (4 * x - p) ∣ d₁ + d₂) : 2 * x < p := by
  have hx : 0 < x := by omega
  have hd₁ := Nat.le_of_dvd hx h₁
  have hd₂ := Nat.le_of_dvd hx h₂
  have hpos : 0 < d₁ + d₂ := by
    have := Nat.pos_of_dvd_of_pos h₁ hx
    omega
  have hle := Nat.le_of_dvd hpos hc
  omega

/-- (B) with `p` odd forces `0 < c < p`, so `p ∤ c`. -/
theorem not_dvd_of_two_divisors {p x d₁ d₂ : ℕ} (hodd : p % 2 = 1) (hpx : p < 4 * x)
    (h₁ : d₁ ∣ x) (h₂ : d₂ ∣ x) (hc : (4 * x - p) ∣ d₁ + d₂) : ¬ p ∣ 4 * x - p := by
  have hlt := two_mul_lt_of_two_divisors hodd hpx h₁ h₂ hc
  intro hdiv
  have := Nat.le_of_dvd (by omega) hdiv
  omega

/-- The coprimality hypothesis is needed (>>36 §1): `n = 9`, `c = 15`, `x = 6` (`4·6 = 9 + 15`).
`d = 9` gives (A), but no two divisors of `6` have a sum divisible by `15`. -/
theorem coprime_needed :
    4 * 6 = 9 + 15 ∧ (∃ d, d ∣ 6 ^ 2 ∧ 15 ∣ d + 6) ∧
      ¬ ∃ d₁ d₂, d₁ ∣ 6 ∧ d₂ ∣ 6 ∧ 15 ∣ d₁ + d₂ := by
  refine ⟨by norm_num, ⟨9, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨d₁, d₂, h₁, h₂, h⟩
  have b₁ := Nat.le_of_dvd (by norm_num) h₁
  have b₂ := Nat.le_of_dvd (by norm_num) h₂
  interval_cases d₁ <;> interval_cases d₂ <;> omega

/-- Primes in the six classes are odd. -/
theorem odd_of_hard {p : ℕ} (hh : p % 840 ∈ hardResidues) : p % 2 = 1 := by
  simp only [hardResidues, Finset.mem_insert, Finset.mem_singleton] at hh
  omega

/-- Every prime in the six classes has a general Type II success (A) with `p ∤ c`. -/
def TypeIIGeneralTarget : Prop :=
  ∀ p, p.Prime → p % 840 ∈ hardResidues →
    ∃ x d, p < 4 * x ∧ ¬ p ∣ 4 * x - p ∧ d ∣ x ^ 2 ∧ (4 * x - p) ∣ d + x

/-- **Corollary of >>36 §1.** `TypeIITarget ↔ TypeIIGeneralTarget`. -/
theorem typeIITarget_iff : TypeIITarget ↔ TypeIIGeneralTarget := by
  unfold TypeIITarget TypeIIGeneralTarget
  constructor
  · intro h p hp hh
    obtain ⟨x, d₁, d₂, k, hpx, h₁, h₂, hs⟩ := h p hp hh
    have hc : (4 * x - p) ∣ d₁ + d₂ := ⟨k, hs⟩
    have hpc := not_dvd_of_two_divisors (odd_of_hard hh) hpx h₁ h₂ hc
    obtain ⟨d, hd, hdx⟩ := sq_witness_of_two_divisors h₁ h₂ hc
    exact ⟨x, d, hpx, hpc, hd, hdx⟩
  · intro h p hp hh
    obtain ⟨x, d, hpx, hpc, hd, hc⟩ := h p hp hh
    obtain ⟨d₁, d₂, h₁, h₂, ⟨k, hk⟩⟩ :=
      two_divisors_of_sq_witness (by omega) (coprime_of_prime hp hpc (by omega)) hd hc
    exact ⟨x, d₁, d₂, k, hpx, h₁, h₂, hk⟩

theorem es_all_of_TypeIIGeneralTarget (h : TypeIIGeneralTarget) : ∀ n, 2 ≤ n → ES n :=
  es_all_of_TypeIITarget (typeIITarget_iff.mpr h)

end OutcastsMathLab.Research.TypeIIEquiv

#print axioms OutcastsMathLab.Research.TypeIIEquiv.sq_witness_of_two_divisors
#print axioms OutcastsMathLab.Research.TypeIIEquiv.two_divisors_of_sq_witness
#print axioms OutcastsMathLab.Research.TypeIIEquiv.coprime_of_prime
#print axioms OutcastsMathLab.Research.TypeIIEquiv.sq_iff_two_divisors
#print axioms OutcastsMathLab.Research.TypeIIEquiv.two_mul_lt_of_two_divisors
#print axioms OutcastsMathLab.Research.TypeIIEquiv.not_dvd_of_two_divisors
#print axioms OutcastsMathLab.Research.TypeIIEquiv.coprime_needed
#print axioms OutcastsMathLab.Research.TypeIIEquiv.odd_of_hard
#print axioms OutcastsMathLab.Research.TypeIIEquiv.typeIITarget_iff
#print axioms OutcastsMathLab.Research.TypeIIEquiv.es_all_of_TypeIIGeneralTarget
