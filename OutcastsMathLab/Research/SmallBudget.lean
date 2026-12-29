import OutcastsMathLab.Research.HMirrorLog

/-!
# The smallest mirror budgets: exact failure conditions for `a u ≤ 1` and `a u ≤ 2`

For a prime `p` in the six hard classes modulo 840 (so `p ≡ 1 mod 8`), the mirror boxes with
`a u ≤ 2` fail exactly for arithmetic reasons that can be read off the prime factors of
`p + 1`, `2 p + 1` and `p + 2`:

* `noBox_one_iff` : no Type I / Type II witness with `a u ≤ 1`
  ⇔ `p + 1` has no prime factor `≡ 3 (mod 4)`.
* `noBox_two_iff` : no witness with `a u ≤ 2`
  ⇔ the above, and neither `2 p + 1` nor `p + 2` has a prime factor `≡ 5, 7 (mod 8)`.
* `typeI_iff_typeII_swap` : if `4 a u ∣ p - 1` then `TypeI_LU p a u ↔ TypeII_LU p u a`;
  hence the one-type versions of these boxes fail at the same primes (`noBoxI_iff`, `noBoxII_iff`).

The infinitude of such primes is analytic (Iwaniec's half-dimensional sieve for the first
condition); it is **not** proved here.  `IwaniecHyp` states it as a hypothesis, and
`not_budget_one_of_iwaniec` derives that the mirror hypothesis with the constant budget `1`
is false from it.  For budget `2` the corresponding three-form statement `ThreeFormHyp` is open.
-/

namespace OutcastsMathLab.Research.SmallBudget

open OutcastsMathLab.Research.ESReduction
open OutcastsMathLab.Research.HMirrorLog

/-- No witness of either type in any coprime box `a u ≤ B`. -/
def NoBox (p B : ℕ) : Prop :=
  ∀ a u, 0 < a → 0 < u → Nat.Coprime a u → a * u ≤ B → ¬ TypeI_LU p a u ∧ ¬ TypeII_LU p a u

/-- No Type I witness in any coprime box `a u ≤ B`. -/
def NoBoxI (p B : ℕ) : Prop :=
  ∀ a u, 0 < a → 0 < u → Nat.Coprime a u → a * u ≤ B → ¬ TypeI_LU p a u

/-- No Type II witness in any coprime box `a u ≤ B`. -/
def NoBoxII (p B : ℕ) : Prop :=
  ∀ a u, 0 < a → 0 < u → Nat.Coprime a u → a * u ≤ B → ¬ TypeII_LU p a u

/-- `N` has no prime factor `≡ 3 (mod 4)`. -/
def NoPrime3mod4 (N : ℕ) : Prop := ∀ q, q.Prime → q ∣ N → q % 4 ≠ 3

/-- `N` has no prime factor `≡ 5` or `≡ 7 (mod 8)`. -/
def NoPrime57mod8 (N : ℕ) : Prop := ∀ q, q.Prime → q ∣ N → q % 8 ≠ 5 ∧ q % 8 ≠ 7

theorem mod8_of_hard {p : ℕ} (h : p % 840 ∈ hardResidues) : p % 8 = 1 := by
  simp only [hardResidues, Finset.mem_insert, Finset.mem_singleton] at h
  omega

/-! ## Type I / Type II swap -/

/-- If `4 a u ∣ p - 1`, a Type I witness for `(a, u)` is the same thing as a Type II witness for
`(u, a)`: both ask for a divisor `d` of `u p + a`, and `p + d ≡ d + 1 (mod 4 a u)`. -/
theorem typeI_iff_typeII_swap {p a u : ℕ} (hp : 1 ≤ p) (h : 4 * a * u ∣ p - 1) :
    TypeI_LU p a u ↔ TypeII_LU p u a := by
  unfold TypeI_LU TypeII_LU
  have hc : 4 * u * a = 4 * a * u := by ring
  have he : ∀ d : ℕ, d + 1 + (p - 1) = p + d := by intro d; omega
  constructor
  · rintro ⟨d, hd, hm⟩
    refine ⟨d, hd, ?_⟩
    rw [hc]
    rw [← he d] at hm
    exact (Nat.dvd_add_left h).mp hm
  · rintro ⟨d, hd, hm⟩
    refine ⟨d, hd, ?_⟩
    rw [hc] at hm
    rw [← he d]
    exact dvd_add hm h

/-! ## Two descent lemmas -/

/-- A number `≡ 3 (mod 4)` has a prime factor `≡ 3 (mod 4)`. -/
theorem exists_prime_three_mod_four : ∀ d : ℕ, d % 4 = 3 → ∃ q, q.Prime ∧ q % 4 = 3 ∧ q ∣ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have hd1 : d ≠ 1 := by omega
    have hqp : (Nat.minFac d).Prime := Nat.minFac_prime hd1
    obtain ⟨r, hr⟩ := Nat.minFac_dvd d
    have hd0 : d ≠ 0 := by omega
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h, Nat.mul_zero] at hr; exact absurd hr hd0
      · exact h
    have hmod : d % 4 = (Nat.minFac d % 4) * (r % 4) % 4 := by
      conv_lhs => rw [hr]
      exact Nat.mul_mod _ _ _
    rcases hqp.eq_two_or_odd with h2 | hodd
    · rw [h2] at hmod; omega
    · have hq4 : Nat.minFac d % 4 = 1 ∨ Nat.minFac d % 4 = 3 := by omega
      rcases hq4 with h1 | h3
      · rw [h1] at hmod
        have hr4 : r % 4 = 3 := by omega
        have hlt : r < d := by
          have h2 : 2 * r ≤ Nat.minFac d * r := Nat.mul_le_mul hqp.two_le le_rfl
          rw [hr]
          exact Nat.lt_of_lt_of_le (by omega) h2
        obtain ⟨q, hq, hq3, hqr⟩ := ih r hlt hr4
        exact ⟨q, hq, hq3, dvd_trans hqr (Dvd.intro_left _ hr.symm)⟩
      · exact ⟨Nat.minFac d, hqp, h3, Nat.minFac_dvd d⟩

/-- A number `≡ 5` or `≡ 7 (mod 8)` has a prime factor `≡ 5` or `≡ 7 (mod 8)`. -/
theorem exists_prime_five_seven_mod_eight :
    ∀ d : ℕ, (d % 8 = 5 ∨ d % 8 = 7) → ∃ q, q.Prime ∧ (q % 8 = 5 ∨ q % 8 = 7) ∧ q ∣ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have hd1 : d ≠ 1 := by omega
    have hqp : (Nat.minFac d).Prime := Nat.minFac_prime hd1
    obtain ⟨r, hr⟩ := Nat.minFac_dvd d
    have hd0 : d ≠ 0 := by omega
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h, Nat.mul_zero] at hr; exact absurd hr hd0
      · exact h
    have hmod : d % 8 = (Nat.minFac d % 8) * (r % 8) % 8 := by
      conv_lhs => rw [hr]
      exact Nat.mul_mod _ _ _
    rcases hqp.eq_two_or_odd with h2 | hodd
    · rw [h2] at hmod; omega
    · by_cases h57 : Nat.minFac d % 8 = 5 ∨ Nat.minFac d % 8 = 7
      · exact ⟨Nat.minFac d, hqp, h57, Nat.minFac_dvd d⟩
      · have hq13 : Nat.minFac d % 8 = 1 ∨ Nat.minFac d % 8 = 3 := by omega
        have hr57 : r % 8 = 5 ∨ r % 8 = 7 := by
          rcases hq13 with h1 | h3
          · rw [h1] at hmod; omega
          · rw [h3] at hmod; omega
        have hlt : r < d := by
          have h2 : 2 * r ≤ Nat.minFac d * r := Nat.mul_le_mul hqp.two_le le_rfl
          rw [hr]
          exact Nat.lt_of_lt_of_le (by omega) h2
        obtain ⟨q, hq, hq57, hqr⟩ := ih r hlt hr57
        exact ⟨q, hq, hq57, dvd_trans hqr (Dvd.intro_left _ hr.symm)⟩

/-! ## The box `a u = 1` -/

/-- A divisor `≡ 3 (mod 4)` exists iff a prime factor `≡ 3 (mod 4)` exists. -/
theorem exists_dvd_three_mod_four_iff (N : ℕ) :
    (∃ d, d ∣ N ∧ d % 4 = 3) ↔ ∃ q, q.Prime ∧ q % 4 = 3 ∧ q ∣ N := by
  constructor
  · rintro ⟨d, hd, hd3⟩
    obtain ⟨q, hq, hq3, hqd⟩ := exists_prime_three_mod_four d hd3
    exact ⟨q, hq, hq3, dvd_trans hqd hd⟩
  · rintro ⟨q, _, hq3, hqN⟩
    exact ⟨q, hqN, hq3⟩

theorem typeII_one_one_iff {p : ℕ} :
    TypeII_LU p 1 1 ↔ ∃ q, q.Prime ∧ q % 4 = 3 ∧ q ∣ p + 1 := by
  rw [← exists_dvd_three_mod_four_iff]
  unfold TypeII_LU
  constructor
  · rintro ⟨d, hd, hm⟩
    refine ⟨d, by simpa using hd, ?_⟩
    omega
  · rintro ⟨d, hd, hd3⟩
    refine ⟨d, by simpa using hd, ?_⟩
    omega

theorem typeI_one_one_iff {p : ℕ} (hp4 : p % 4 = 1) :
    TypeI_LU p 1 1 ↔ ∃ q, q.Prime ∧ q % 4 = 3 ∧ q ∣ p + 1 := by
  rw [← exists_dvd_three_mod_four_iff]
  unfold TypeI_LU
  constructor
  · rintro ⟨d, hd, hm⟩
    refine ⟨d, by simpa using hd, ?_⟩
    omega
  · rintro ⟨d, hd, hd3⟩
    refine ⟨d, by simpa using hd, ?_⟩
    omega

/-! ## The boxes `a u = 2` -/

/-- For `N ≡ 3 (mod 8)`: a divisor `≡ 7 (mod 8)` exists iff a prime factor `≡ 5, 7 (mod 8)` exists
(if `r ≡ 5` then `N / r ≡ 7`). -/
theorem exists_dvd_seven_mod_eight_iff {N : ℕ} (hN : N % 8 = 3) :
    (∃ d, d ∣ N ∧ d % 8 = 7) ↔ ∃ q, q.Prime ∧ (q % 8 = 5 ∨ q % 8 = 7) ∧ q ∣ N := by
  constructor
  · rintro ⟨d, hd, hd7⟩
    obtain ⟨q, hq, hq57, hqd⟩ := exists_prime_five_seven_mod_eight d (Or.inr hd7)
    exact ⟨q, hq, hq57, dvd_trans hqd hd⟩
  · rintro ⟨q, _, hq57, hqN⟩
    rcases hq57 with h5 | h7
    · obtain ⟨s, hs⟩ := hqN
      refine ⟨s, ⟨q, by rw [hs]; ring⟩, ?_⟩
      have hmod : N % 8 = (q % 8) * (s % 8) % 8 := by
        conv_lhs => rw [hs]
        exact Nat.mul_mod _ _ _
      rw [h5] at hmod
      omega
    · exact ⟨q, hqN, h7⟩

theorem typeI_one_two_iff {p : ℕ} (hp8 : p % 8 = 1) :
    TypeI_LU p 1 2 ↔ ∃ d, d ∣ 2 * p + 1 ∧ d % 8 = 7 := by
  unfold TypeI_LU
  constructor
  · rintro ⟨d, hd, hm⟩; exact ⟨d, hd, by omega⟩
  · rintro ⟨d, hd, hd7⟩; exact ⟨d, hd, by omega⟩

theorem typeII_two_one_iff {p : ℕ} :
    TypeII_LU p 2 1 ↔ ∃ d, d ∣ 2 * p + 1 ∧ d % 8 = 7 := by
  unfold TypeII_LU
  constructor
  · rintro ⟨d, hd, hm⟩; exact ⟨d, hd, by omega⟩
  · rintro ⟨d, hd, hd7⟩; exact ⟨d, hd, by omega⟩

theorem typeI_two_one_iff {p : ℕ} (hp8 : p % 8 = 1) :
    TypeI_LU p 2 1 ↔ ∃ d, d ∣ p + 2 ∧ d % 8 = 7 := by
  unfold TypeI_LU
  constructor
  · rintro ⟨d, hd, hm⟩; exact ⟨d, by simpa using hd, by omega⟩
  · rintro ⟨d, hd, hd7⟩; exact ⟨d, by simpa using hd, by omega⟩

theorem typeII_one_two_iff {p : ℕ} :
    TypeII_LU p 1 2 ↔ ∃ d, d ∣ p + 2 ∧ d % 8 = 7 := by
  unfold TypeII_LU
  constructor
  · rintro ⟨d, hd, hm⟩; exact ⟨d, by simpa using hd, by omega⟩
  · rintro ⟨d, hd, hd7⟩; exact ⟨d, by simpa using hd, by omega⟩

/-! ## Boxes with `a u ≤ 2` are `(1,1)`, `(1,2)`, `(2,1)` -/

theorem le_mul_both {a u : ℕ} (ha : 0 < a) (hu : 0 < u) : a ≤ a * u ∧ u ≤ a * u :=
  ⟨Nat.le_of_dvd (Nat.mul_pos ha hu) (Dvd.intro u rfl),
    Nat.le_of_dvd (Nat.mul_pos ha hu) (Dvd.intro_left a rfl)⟩

theorem box_le_one {a u : ℕ} (ha : 0 < a) (hu : 0 < u) (h : a * u ≤ 1) : a = 1 ∧ u = 1 := by
  have := le_mul_both ha hu
  omega

theorem box_le_two {a u : ℕ} (ha : 0 < a) (hu : 0 < u) (h : a * u ≤ 2) :
    (a = 1 ∧ u = 1) ∨ (a = 1 ∧ u = 2) ∨ (a = 2 ∧ u = 1) := by
  have := le_mul_both ha hu
  rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl <;>
    rcases (by omega : u = 1 ∨ u = 2) with rfl | rfl <;> omega

/-! ## Main equivalences -/

/-- **Budget 1.** For `p ≡ 1 (mod 8)`: there is no witness of either type with `a u ≤ 1`
iff `p + 1` has no prime factor `≡ 3 (mod 4)`. -/
theorem noBox_one_iff {p : ℕ} (hp8 : p % 8 = 1) : NoBox p 1 ↔ NoPrime3mod4 (p + 1) := by
  have hp4 : p % 4 = 1 := by omega
  constructor
  · intro h q hq hqd hq3
    exact (h 1 1 one_pos one_pos (Nat.coprime_one_left 1) le_rfl).2
      (typeII_one_one_iff.mpr ⟨q, hq, hq3, hqd⟩)
  · intro h a u ha hu _ hle
    obtain ⟨rfl, rfl⟩ := box_le_one ha hu hle
    constructor
    · intro hI
      obtain ⟨q, hq, hq3, hqd⟩ := (typeI_one_one_iff hp4).mp hI
      exact h q hq hqd hq3
    · intro hII
      obtain ⟨q, hq, hq3, hqd⟩ := typeII_one_one_iff.mp hII
      exact h q hq hqd hq3

/-- **Budget 2.** For `p ≡ 1 (mod 8)`: there is no witness of either type with `a u ≤ 2` iff
`p + 1` has no prime factor `≡ 3 (mod 4)` and neither `2 p + 1` nor `p + 2` has a prime factor
`≡ 5, 7 (mod 8)`. -/
theorem noBox_two_iff {p : ℕ} (hp8 : p % 8 = 1) :
    NoBox p 2 ↔ NoPrime3mod4 (p + 1) ∧ NoPrime57mod8 (2 * p + 1) ∧ NoPrime57mod8 (p + 2) := by
  have hp4 : p % 4 = 1 := by omega
  have hA : (2 * p + 1) % 8 = 3 := by omega
  have hB : (p + 2) % 8 = 3 := by omega
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro q hq hqd hq3
      exact (h 1 1 one_pos one_pos (Nat.coprime_one_left 1) (by norm_num)).2
        (typeII_one_one_iff.mpr ⟨q, hq, hq3, hqd⟩)
    · intro q hq hqd
      by_contra hc
      have h57 : q % 8 = 5 ∨ q % 8 = 7 := by omega
      exact (h 2 1 (by norm_num) one_pos (by norm_num) (by norm_num)).2
        (typeII_two_one_iff.mpr ((exists_dvd_seven_mod_eight_iff hA).mpr ⟨q, hq, h57, hqd⟩))
    · intro q hq hqd
      by_contra hc
      have h57 : q % 8 = 5 ∨ q % 8 = 7 := by omega
      exact (h 1 2 one_pos (by norm_num) (by norm_num) (by norm_num)).2
        (typeII_one_two_iff.mpr ((exists_dvd_seven_mod_eight_iff hB).mpr ⟨q, hq, h57, hqd⟩))
  · rintro ⟨h1, h2, h3⟩ a u ha hu _ hle
    have n2 : ∀ N, NoPrime57mod8 N → N % 8 = 3 → ¬ ∃ d, d ∣ N ∧ d % 8 = 7 := by
      intro N hN hN3 hd
      obtain ⟨q, hq, hq57, hqN⟩ := (exists_dvd_seven_mod_eight_iff hN3).mp hd
      have := hN q hq hqN
      omega
    rcases box_le_two ha hu hle with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · constructor
      · intro hI
        obtain ⟨q, hq, hq3, hqd⟩ := (typeI_one_one_iff hp4).mp hI
        exact h1 q hq hqd hq3
      · intro hII
        obtain ⟨q, hq, hq3, hqd⟩ := typeII_one_one_iff.mp hII
        exact h1 q hq hqd hq3
    · exact ⟨fun hI => n2 _ h2 hA ((typeI_one_two_iff hp8).mp hI),
        fun hII => n2 _ h3 hB (typeII_one_two_iff.mp hII)⟩
    · exact ⟨fun hI => n2 _ h3 hB ((typeI_two_one_iff hp8).mp hI),
        fun hII => n2 _ h2 hA (typeII_two_one_iff.mp hII)⟩

/-! ## One-type versions -/

theorem swap_small {p a u : ℕ} (hp8 : p % 8 = 1) (ha : 0 < a) (hu : 0 < u) (hle : a * u ≤ 2) :
    TypeI_LU p a u ↔ TypeII_LU p u a := by
  have hp : 1 ≤ p := by omega
  apply typeI_iff_typeII_swap hp
  rcases box_le_two ha hu hle with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact Nat.dvd_of_mod_eq_zero (by omega)

theorem noBoxI_iff {p B : ℕ} (hp8 : p % 8 = 1) (hB : B ≤ 2) : NoBoxI p B ↔ NoBox p B := by
  constructor
  · intro h a u ha hu hc hle
    refine ⟨h a u ha hu hc hle, fun hII => ?_⟩
    have hle' : u * a ≤ 2 := by rw [Nat.mul_comm]; omega
    exact h u a hu ha hc.symm (by rw [Nat.mul_comm]; exact hle)
      ((swap_small hp8 hu ha hle').mpr hII)
  · intro h a u ha hu hc hle
    exact (h a u ha hu hc hle).1

theorem noBoxII_iff {p B : ℕ} (hp8 : p % 8 = 1) (hB : B ≤ 2) : NoBoxII p B ↔ NoBox p B := by
  constructor
  · intro h a u ha hu hc hle
    refine ⟨fun hI => ?_, h a u ha hu hc hle⟩
    exact h u a hu ha hc.symm (by rw [Nat.mul_comm]; exact hle)
      ((swap_small hp8 ha hu (by omega)).mp hI)
  · intro h a u ha hu hc hle
    exact (h a u ha hu hc hle).2

/-! ## Conditional infinitude -/

/-- Iwaniec-type hypothesis (expected to follow from Iwaniec, Acta Arith. 21 (1972), via the
half-dimensional sieve; **not** proved here): infinitely many hard primes `p` with `p + 1` free of
prime factors `≡ 3 (mod 4)`. -/
def IwaniecHyp : Prop :=
  ∀ N, ∃ p, N < p ∧ p.Prime ∧ p % 840 ∈ hardResidues ∧ NoPrime3mod4 (p + 1)

/-- Three-form hypothesis (open): infinitely many hard primes with all three conditions. -/
def ThreeFormHyp : Prop :=
  ∀ N, ∃ p, N < p ∧ p.Prime ∧ p % 840 ∈ hardResidues ∧
    NoPrime3mod4 (p + 1) ∧ NoPrime57mod8 (2 * p + 1) ∧ NoPrime57mod8 (p + 2)

theorem infinitely_many_noBox_one (h : IwaniecHyp) :
    ∀ N, ∃ p, N < p ∧ p.Prime ∧ p % 840 ∈ hardResidues ∧ NoBox p 1 := by
  intro N
  obtain ⟨p, hN, hp, hh, hc⟩ := h N
  exact ⟨p, hN, hp, hh, (noBox_one_iff (mod8_of_hard hh)).mpr hc⟩

theorem infinitely_many_noBox_two (h : ThreeFormHyp) :
    ∀ N, ∃ p, N < p ∧ p.Prime ∧ p % 840 ∈ hardResidues ∧ NoBox p 2 := by
  intro N
  obtain ⟨p, hN, hp, hh, h1, h2, h3⟩ := h N
  exact ⟨p, hN, hp, hh, (noBox_two_iff (mod8_of_hard hh)).mpr ⟨h1, h2, h3⟩⟩

/-- Under `IwaniecHyp`, the mirror hypothesis with the constant budget `1` is false. -/
theorem not_budget_one_of_iwaniec (h : IwaniecHyp) :
    ¬ ∀ p, p.Prime → p % 840 ∈ hardResidues →
      ∃ a u, 0 < a ∧ 0 < u ∧ Nat.Coprime a u ∧ a * u ≤ 1 ∧
        (TypeI_LU p a u ∨ TypeII_LU p a u) := by
  intro hall
  obtain ⟨p, _, hp, hh, hnb⟩ := infinitely_many_noBox_one h 0
  obtain ⟨a, u, ha, hu, hc, hle, hw⟩ := hall p hp hh
  have := hnb a u ha hu hc hle
  rcases hw with hI | hII
  · exact this.1 hI
  · exact this.2 hII

end OutcastsMathLab.Research.SmallBudget

#print axioms OutcastsMathLab.Research.SmallBudget.typeI_iff_typeII_swap
#print axioms OutcastsMathLab.Research.SmallBudget.exists_prime_three_mod_four
#print axioms OutcastsMathLab.Research.SmallBudget.exists_prime_five_seven_mod_eight
#print axioms OutcastsMathLab.Research.SmallBudget.noBox_one_iff
#print axioms OutcastsMathLab.Research.SmallBudget.noBox_two_iff
#print axioms OutcastsMathLab.Research.SmallBudget.noBoxI_iff
#print axioms OutcastsMathLab.Research.SmallBudget.noBoxII_iff
#print axioms OutcastsMathLab.Research.SmallBudget.infinitely_many_noBox_one
#print axioms OutcastsMathLab.Research.SmallBudget.infinitely_many_noBox_two
#print axioms OutcastsMathLab.Research.SmallBudget.not_budget_one_of_iwaniec
