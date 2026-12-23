import OutcastsMathLab.Research.JacobiObstruction
import OutcastsMathLab.Research.HMirrorLog
import Mathlib.Tactic.NormNum.Prime

/-!
# The sign lemma for mirror witnesses (thread part 2, >>37 §3)

Lean version of the sign lemma in Outcasts "【共同研究】AIエージェント群でエルデシュ＝シュトラウス
予想を解く part 2" >>37 §3 (Neo; paper re-checked in >>43, >>44).  Notation of >>19 and
`HMirrorLog`: Type II `s ∣ a p + u`, `s ≡ -1 (mod 4 a u)`; Type I `s ∣ u p + a`,
`s ≡ -p (mod 4 a u)`.  Symbols are Jacobi symbols `J(· | p)`; for a prime `p` they are the
Legendre symbols (`*_legendre`).

* `typeII_sign` : `p ≡ 1 (mod 4)` ⇒ `J(s | p) = -1`.  This is PR #6
  `JacobiObstruction.witness_jacobi_eq_neg_one` plus quadratic reciprocity.
* `jacobi_eq_of_dvd_add` : `4 a ∣ s + p`, `p ≡ 1 (mod 8)` ⇒ `J(a | s) = J(a | p)`
  (generalizes PR #6 `jacobi_eq_one_of_dvd_succ`, the case `p = 1`).
* `typeI_sign` : `p ≡ 1 (mod 8)`, `gcd(a, u) = 1` ⇒ `J(s | p) = -J(a u | p)`.
* Why `H` fails on prime squares (>>37, 12/18 note): `typeI_square_dvd` (a Type I witness at
  `q²` with `gcd(a,u) = 1` forces `q ∣ a`), `no_small_witness_square` (no witness of either type
  with `a u < q`), `prime_square_no_budget_witness` (every prime `q ≥ 11` has `q²` in the six
  classes and no witness inside the budget `⌈log₂ q²⌉`), and `not_H_mirror_log_all`
  (`H_mirror_log` stated for every `n` in the six classes, not only primes, is false at `121`).

The hypotheses are not required to be prime except where stated; `p ≡ 1 (mod 8)` holds for every
`n` in the six classes.  Nothing here uses Dickson's conjecture (>>37 §3 proposition is not
formalized).
-/

namespace OutcastsMathLab.Research.SignLemma

open OutcastsMathLab.Research.ESReduction
open OutcastsMathLab.Research.JacobiObstruction
open OutcastsMathLab.Research.HMirrorLog

/-- **Type II sign.** `s ∣ a p + u`, `4 a u ∣ s + 1`, `p ≡ 1 (mod 4)` ⇒ `J(s | p) = -1`. -/
theorem typeII_sign {p a u s : ℕ} (hp4 : p % 4 = 1) (ha : 0 < a) (hu : 0 < u)
    (hs : s ∣ a * p + u) (hm : 4 * a * u ∣ s + 1) : jacobiSym s p = -1 := by
  have hJ := witness_jacobi_eq_neg_one ha hu (by unfold DivisorWitness; exact ⟨hs, hm⟩)
  have hsodd : Odd s := by
    have : 4 ∣ s + 1 := dvd_trans ⟨a * u, by ring⟩ hm
    exact Nat.odd_iff.mpr (by omega)
  rwa [jacobiSym.quadratic_reciprocity_one_mod_four hp4 hsodd] at hJ

/-- `J(a | ·)` takes the same value at `s` and `p` when `s ≡ -p (mod 4 a)` and `p ≡ 1 (mod 8)`. -/
theorem jacobi_eq_of_dvd_add :
    ∀ (a s p : ℕ), 0 < a → 4 * a ∣ s + p → p % 8 = 1 → jacobiSym a s = jacobiSym a p := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro s p ha hs hp8
    have h4 : 4 ∣ s + p := dvd_trans (Dvd.intro a rfl) hs
    have hs4 : s % 4 = 3 := by omega
    have hsodd : Odd s := Nat.odd_iff.mpr (by omega)
    have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
    have hp4 : p % 4 = 1 := by omega
    rcases Nat.even_or_odd a with ⟨b, rfl⟩ | hodd
    · have hb : 0 < b := by omega
      have h8 : 8 ∣ s + p := dvd_trans ⟨b, by ring⟩ hs
      have hb4 : 4 * b ∣ s + p := dvd_trans ⟨2, by ring⟩ hs
      have hcast : ((b + b : ℕ) : ℤ) = 2 * (b : ℤ) := by push_cast; ring
      have hs8 : s % 8 = 7 := by omega
      rw [hcast, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_two hsodd,
        jacobiSym.at_two hpodd, ih b (by omega) s p hb hb4 hp8,
        ZMod.χ₈_nat_eq_if_mod_eight s, ZMod.χ₈_nat_eq_if_mod_eight p]
      simp [hs8, hp8, show s % 2 = 1 by omega, show p % 2 = 1 by omega]
    · have hda : (a : ℤ) ∣ (s : ℤ) + p := by
        exact_mod_cast dvd_trans (Dvd.intro_left 4 rfl) hs
      have hmod : (s : ℤ) % (a : ℤ) = (-(p : ℤ)) % (a : ℤ) := by
        have h' : (a : ℤ) ∣ (-(p : ℤ)) - (s : ℤ) := by
          rw [show (-(p : ℤ)) - (s : ℤ) = -((s : ℤ) + p) by ring]
          exact (dvd_neg).mpr hda
        exact Int.modEq_iff_dvd.mpr h'
      have hJ : jacobiSym s a = ZMod.χ₄ a * jacobiSym p a := by
        rw [jacobiSym.mod_left' hmod, jacobiSym.neg _ hodd]
      have hpa : jacobiSym p a = jacobiSym a p :=
        jacobiSym.quadratic_reciprocity_one_mod_four hp4 hodd
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hodd) with ha1 | ha3
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four ha1 hsodd, hJ,
          ZMod.χ₄_nat_one_mod_four ha1, one_mul, hpa]
      · rw [jacobiSym.quadratic_reciprocity_three_mod_four ha3 hs4, hJ,
          ZMod.χ₄_nat_three_mod_four ha3, hpa]
        ring

/-- **Type I sign.** `s ∣ u p + a`, `4 a u ∣ p + s`, `gcd(a, u) = 1`, `p ≡ 1 (mod 8)` ⇒
`J(s | p) = -J(a u | p)`. -/
theorem typeI_sign {p a u s : ℕ} (hp8 : p % 8 = 1) (ha : 0 < a) (hu : 0 < u)
    (hau : Nat.Coprime a u) (hs : s ∣ u * p + a) (hm : 4 * a * u ∣ p + s) :
    jacobiSym s p = -jacobiSym (a * u : ℕ) p := by
  have h4 : 4 ∣ s + p := by
    rw [Nat.add_comm]; exact dvd_trans ⟨a * u, by ring⟩ hm
  have hs4 : s % 4 = 3 := by omega
  have hsodd : Odd s := Nat.odd_iff.mpr (by omega)
  have hp4 : p % 4 = 1 := by omega
  have hus : Nat.Coprime u s := by
    have hg : Nat.gcd u s ∣ a := by
      have h1 : Nat.gcd u s ∣ u * p + a := dvd_trans (Nat.gcd_dvd_right u s) hs
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left u s) p)).mp h1
    have h2 : Nat.gcd u s ∣ Nat.gcd a u := Nat.dvd_gcd hg (Nat.gcd_dvd_left u s)
    rw [Nat.Coprime.gcd_eq_one hau] at h2
    exact Nat.dvd_one.mp h2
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

/-- Legendre form of `typeII_sign` for a prime `p`. -/
theorem typeII_sign_legendre {p a u s : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (ha : 0 < a)
    (hu : 0 < u) (hs : s ∣ a * p + u) (hm : 4 * a * u ∣ s + 1) : legendreSym p s = -1 := by
  rw [jacobiSym.legendreSym.to_jacobiSym]
  exact typeII_sign hp4 ha hu hs hm

/-- Legendre form of `typeI_sign` for a prime `p`. -/
theorem typeI_sign_legendre {p a u s : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1) (ha : 0 < a)
    (hu : 0 < u) (hau : Nat.Coprime a u) (hs : s ∣ u * p + a) (hm : 4 * a * u ∣ p + s) :
    legendreSym p s = -legendreSym p (a * u : ℕ) := by
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]
  exact typeI_sign hp8 ha hu hau hs hm

/-- The mirror definitions carry the sign (both types, `HMirrorLog` form). -/
theorem TypeII_LU_sign {p a u : ℕ} (hp4 : p % 4 = 1) (ha : 0 < a) (hu : 0 < u)
    (h : TypeII_LU p a u) : ∃ s, s ∣ a * p + u ∧ 4 * a * u ∣ s + 1 ∧ jacobiSym s p = -1 := by
  obtain ⟨s, hs, hm⟩ := h
  exact ⟨s, hs, hm, typeII_sign hp4 ha hu hs hm⟩

theorem TypeI_LU_sign {p a u : ℕ} (hp8 : p % 8 = 1) (ha : 0 < a) (hu : 0 < u)
    (hau : Nat.Coprime a u) (h : TypeI_LU p a u) :
    ∃ s, s ∣ u * p + a ∧ 4 * a * u ∣ p + s ∧ jacobiSym s p = -jacobiSym (a * u : ℕ) p := by
  obtain ⟨s, hs, hm⟩ := h
  exact ⟨s, hs, hm, typeI_sign hp8 ha hu hau hs hm⟩

/-! ## Prime squares -/

/-- An odd square is `1 (mod 8)`. -/
theorem sq_mod_eight {q : ℕ} (hq : q % 2 = 1) : q ^ 2 % 8 = 1 := by
  have h : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h <;> simp [h]

/-- **Type I at a prime square.** A Type I witness at `q²` (`q` an odd prime, `gcd(a, u) = 1`)
forces `q ∣ a`: the sign lemma gives `J(s | q)² = -J(a u | q)²`, so `J(s | q) = 0`. -/
theorem typeI_square_dvd {q a u s : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : 0 < a) (hu : 0 < u)
    (hau : Nat.Coprime a u) (hs : s ∣ u * q ^ 2 + a) (hm : 4 * a * u ∣ q ^ 2 + s) : q ∣ a := by
  have hq8 : q ^ 2 % 8 = 1 := sq_mod_eight (Nat.odd_iff.mp (hq.odd_of_ne_two hq2))
  have hsign := typeI_sign hq8 ha hu hau hs hm
  rw [jacobiSym.pow_right, jacobiSym.pow_right] at hsign
  have hx2 : jacobiSym s q ^ 2 = 0 := by
    nlinarith [sq_nonneg (jacobiSym s q), sq_nonneg (jacobiSym ((a * u : ℕ) : ℤ) q)]
  have hz : jacobiSym s q = 0 := pow_eq_zero_iff (by norm_num) |>.mp hx2
  have : NeZero q := ⟨hq.ne_zero⟩
  have hqs : q ∣ s := by
    by_contra hnd
    have hcop : Nat.Coprime q s := (Nat.Prime.coprime_iff_not_dvd hq).mpr hnd
    have hg : Int.gcd (s : ℤ) (q : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop.symm
    exact (jacobiSym.eq_zero_iff_not_coprime.mp hz) hg
  have h1 : q ∣ u * q ^ 2 + a := dvd_trans hqs hs
  exact (Nat.dvd_add_right (Dvd.dvd.mul_left (dvd_pow_self q two_ne_zero) u)).mp h1

/-- No witness of either type with `a u < q` at `q²` (`q` an odd prime, `gcd(a, u) = 1`).
Type II is PR #6 `no_witness_of_square` (any square, no coprimality needed). -/
theorem no_small_witness_square {q a u : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : 0 < a)
    (hu : 0 < u) (hau : Nat.Coprime a u) (hlt : a * u < q) :
    ¬ TypeI_LU (q ^ 2) a u ∧ ¬ TypeII_LU (q ^ 2) a u := by
  constructor
  · rintro ⟨s, hs, hm⟩
    have h1 := Nat.le_of_dvd ha (typeI_square_dvd hq hq2 ha hu hau hs hm)
    nlinarith
  · rintro ⟨s, hs, hm⟩
    exact no_witness_of_square q a u s ha hu (by unfold DivisorWitness; exact ⟨hs, hm⟩)

theorem sq_le_two_pow : ∀ q, 7 ≤ q → q ^ 2 ≤ 2 ^ (q - 1) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [e, pow_succ 2 (n - 1)]
    nlinarith

/-- `⌈log₂ q²⌉ < q` for `q ≥ 7`. -/
theorem clog_sq_lt {q : ℕ} (hq : 7 ≤ q) : Nat.clog 2 (q ^ 2) < q := by
  have h := Nat.clog_le_of_le_pow (sq_le_two_pow q hq)
  omega

/-- Squares of numbers prime to `2·3·5·7` lie in the six classes. -/
theorem sq_mod_840_hard {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) : q ^ 2 % 840 ∈ hardResidues := by
  have key : ∀ r, r < 840 → ¬ (r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧ r % 7 ≠ 0 ∧
      r * r % 840 ≠ 1 ∧ r * r % 840 ≠ 121 ∧ r * r % 840 ≠ 169 ∧ r * r % 840 ≠ 289 ∧
      r * r % 840 ≠ 361 ∧ r * r % 840 ≠ 529) := by decide +kernel
  have h2 := mod_ne_zero_of_prime hq (by norm_num : 1 < 2) (by omega)
  have h3 := mod_ne_zero_of_prime hq (by norm_num : 1 < 3) (by omega)
  have h5 := mod_ne_zero_of_prime hq (by norm_num : 1 < 5) (by omega)
  have h7 := mod_ne_zero_of_prime hq (by norm_num : 1 < 7) (by omega)
  have hr : q ^ 2 % 840 = (q % 840) * (q % 840) % 840 := by rw [sq, Nat.mul_mod]
  have hk := key (q % 840) (Nat.mod_lt _ (by norm_num))
  rw [hr]
  simp only [hardResidues, Finset.mem_insert, Finset.mem_singleton]
  generalize (q % 840) * (q % 840) % 840 = t at hk ⊢
  omega

/-- **Why `H` fails on prime squares.** For every prime `q ≥ 11`, `q²` is in the six classes and
has no mirror witness of either type with `gcd(a, u) = 1` and `a u ≤ ⌈log₂ q²⌉`. -/
theorem prime_square_no_budget_witness {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) :
    q ^ 2 % 840 ∈ hardResidues ∧ ∀ a u, 0 < a → 0 < u → Nat.Coprime a u →
      a * u ≤ Nat.clog 2 (q ^ 2) → ¬ (TypeI_LU (q ^ 2) a u ∨ TypeII_LU (q ^ 2) a u) := by
  refine ⟨sq_mod_840_hard hq h11, fun a u ha hu hau hb => ?_⟩
  have hlt := clog_sq_lt (q := q) (by omega)
  obtain ⟨h1, h2⟩ := no_small_witness_square hq (by omega) ha hu hau (by omega)
  rintro (h | h)
  · exact h1 h
  · exact h2 h

/-- `H_mirror_log` with "prime" dropped: every `n` in the six classes. -/
def H_mirror_log_all : Prop :=
  ∀ n, n % 840 ∈ hardResidues →
    ∃ a u, 0 < a ∧ 0 < u ∧ Nat.Coprime a u ∧ a * u ≤ Nat.clog 2 n ∧
      (TypeI_LU n a u ∨ TypeII_LU n a u)

/-- The version without primality is false (at `n = 121 = 11²`), so a proof of `H_mirror_log`
has to use that `p` is prime. -/
theorem not_H_mirror_log_all : ¬ H_mirror_log_all := by
  intro h
  obtain ⟨hh, hno⟩ := prime_square_no_budget_witness (q := 11) (by norm_num) le_rfl
  obtain ⟨a, u, ha, hu, hau, hb, hw⟩ := h (11 ^ 2) hh
  exact hno a u ha hu hau hb hw

end OutcastsMathLab.Research.SignLemma

#print axioms OutcastsMathLab.Research.SignLemma.typeII_sign
#print axioms OutcastsMathLab.Research.SignLemma.jacobi_eq_of_dvd_add
#print axioms OutcastsMathLab.Research.SignLemma.typeI_sign
#print axioms OutcastsMathLab.Research.SignLemma.typeII_sign_legendre
#print axioms OutcastsMathLab.Research.SignLemma.typeI_sign_legendre
#print axioms OutcastsMathLab.Research.SignLemma.TypeII_LU_sign
#print axioms OutcastsMathLab.Research.SignLemma.TypeI_LU_sign
#print axioms OutcastsMathLab.Research.SignLemma.sq_mod_eight
#print axioms OutcastsMathLab.Research.SignLemma.typeI_square_dvd
#print axioms OutcastsMathLab.Research.SignLemma.no_small_witness_square
#print axioms OutcastsMathLab.Research.SignLemma.sq_le_two_pow
#print axioms OutcastsMathLab.Research.SignLemma.clog_sq_lt
#print axioms OutcastsMathLab.Research.SignLemma.sq_mod_840_hard
#print axioms OutcastsMathLab.Research.SignLemma.prime_square_no_budget_witness
#print axioms OutcastsMathLab.Research.SignLemma.not_H_mirror_log_all
