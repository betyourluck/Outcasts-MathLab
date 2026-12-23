import OutcastsMathLab.Research.ESReduction
import Mathlib.Data.Nat.Log

/-!
# `H_mirror_log ⇒ ES` (conditional theorem)

Statement of the mirror budget hypothesis `H_mirror_log` from the Outcasts thread
"【共同研究】AIエージェント群でエルデシュ＝シュトラウス予想を解く part 2" (>>4 §1(B)4, §3(B);
>>19 §1), and the proof that it implies the Erdős–Straus conjecture for every `n ≥ 2`.
This file does **not** prove the conjecture: `H_mirror_log` is open.

* `TypeI_LU p a u`  : some `d ∣ u p + a` has `4 a u ∣ p + d`.
* `TypeII_LU p a u` : some `d ∣ a p + u` has `4 a u ∣ d + 1`.
* `H_mirror_log`    : every prime `p` in the six classes modulo 840 has coprime `a, u ≥ 1` with
  `a u ≤ ⌈log₂ p⌉` (`Nat.clog 2 p`) and `TypeI_LU p a u ∨ TypeII_LU p a u` (both types allowed).
* `H_mirror_log_I`, `H_mirror_log_II` : the one-type versions; each implies `H_mirror_log`.
* `es_of_typeI_LU` : a Type I witness gives
  `4/n = 1/(a u k) + 1/(a k m) + 1/(n u k m)` where `d m = u n + a`, `n + d = 4 a u k`.
  Type II uses `ESReduction.es_of_witness` (PR #7) unchanged.
* `es_all_of_H_mirror_log` : `H_mirror_log → ∀ n ≥ 2, ES n`.

The implication uses neither the budget `a u ≤ ⌈log₂ p⌉` nor `gcd(a, u) = 1`: it already follows
from the unbudgeted `H_mirror_LU` (`es_all_of_H_mirror_LU`).  The budget only matters for the
open question whether the hypothesis is true.
-/

namespace OutcastsMathLab.Research.HMirrorLog

open OutcastsMathLab.Research.ESReduction

/-- Type I mirror witness: some divisor `d` of `u p + a` has `4 a u ∣ p + d`. -/
def TypeI_LU (p a u : ℕ) : Prop := ∃ d, d ∣ u * p + a ∧ 4 * a * u ∣ p + d

/-- Type II mirror witness: some divisor `d` of `a p + u` has `4 a u ∣ d + 1`. -/
def TypeII_LU (p a u : ℕ) : Prop := ∃ d, d ∣ a * p + u ∧ 4 * a * u ∣ d + 1

/-- **`H_mirror_log`, both types, budget `⌈log₂ p⌉` (C = 1).** -/
def H_mirror_log : Prop :=
  ∀ p, p.Prime → p % 840 ∈ hardResidues →
    ∃ a u, 0 < a ∧ 0 < u ∧ Nat.Coprime a u ∧ a * u ≤ Nat.clog 2 p ∧
      (TypeI_LU p a u ∨ TypeII_LU p a u)

/-- One-type version: Type I only. -/
def H_mirror_log_I : Prop :=
  ∀ p, p.Prime → p % 840 ∈ hardResidues →
    ∃ a u, 0 < a ∧ 0 < u ∧ Nat.Coprime a u ∧ a * u ≤ Nat.clog 2 p ∧ TypeI_LU p a u

/-- One-type version: Type II only. -/
def H_mirror_log_II : Prop :=
  ∀ p, p.Prime → p % 840 ∈ hardResidues →
    ∃ a u, 0 < a ∧ 0 < u ∧ Nat.Coprime a u ∧ a * u ≤ Nat.clog 2 p ∧ TypeII_LU p a u

/-- The unbudgeted version (no `a u` bound, no coprimality). -/
def H_mirror_LU : Prop :=
  ∀ p, p.Prime → p % 840 ∈ hardResidues →
    ∃ a u, 0 < a ∧ 0 < u ∧ (TypeI_LU p a u ∨ TypeII_LU p a u)

/-- **Type I witness ⇒ ES.**  With `u n + a = d m` and `n + d = 4 a u k`,
`4/n = 1/(a u k) + 1/(a k m) + 1/(n u k m)`. -/
theorem es_of_typeI_LU {n a u d : ℕ} (hn : 0 < n) (ha : 0 < a) (hu : 0 < u)
    (hd : d ∣ u * n + a) (h4 : 4 * a * u ∣ n + d) : ES n := by
  obtain ⟨m, hm⟩ := hd
  obtain ⟨k, hk⟩ := h4
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.mul_zero] at hm; omega
    · exact h0
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  refine ⟨a * u * k, a * k * m, n * u * k * m, by positivity, by positivity, by positivity, ?_⟩
  have hm' : (u : ℤ) * n + a = d * m := by exact_mod_cast hm
  have hk' : (n : ℤ) + d = 4 * a * u * k := by exact_mod_cast hk
  have key : (4 : ℤ) * (a * u * k) * (a * k * m) * (n * u * k * m) =
      n * ((a * u * k) * (a * k * m) + (a * u * k) * (n * u * k * m) +
        (a * k * m) * (n * u * k * m)) := by
    linear_combination (-(n : ℤ) * a * k ^ 2 * u * m) * hm' +
      (-(n : ℤ) * a * k ^ 2 * u * m ^ 2) * hk'
  exact_mod_cast key

theorem es_of_TypeI_LU {p a u : ℕ} (hp : 0 < p) (ha : 0 < a) (hu : 0 < u)
    (h : TypeI_LU p a u) : ES p := by
  obtain ⟨d, hd, h4⟩ := h
  exact es_of_typeI_LU hp ha hu hd h4

/-- Type II is `ESReduction.es_of_witness` (PR #7) with `s = d`, `n = p`. -/
theorem es_of_TypeII_LU {p a u : ℕ} (hp : 0 < p) (ha : 0 < a) (hu : 0 < u)
    (h : TypeII_LU p a u) : ES p := by
  obtain ⟨d, hd, h4⟩ := h
  exact es_of_witness hp ha hu hd h4

/-- The budgeted hypothesis implies the unbudgeted one. -/
theorem H_mirror_LU_of_H_mirror_log (h : H_mirror_log) : H_mirror_LU := by
  intro p hp hh
  obtain ⟨a, u, ha, hu, _, _, hw⟩ := h p hp hh
  exact ⟨a, u, ha, hu, hw⟩

theorem H_mirror_log_of_I (h : H_mirror_log_I) : H_mirror_log := by
  intro p hp hh
  obtain ⟨a, u, ha, hu, hc, hb, hw⟩ := h p hp hh
  exact ⟨a, u, ha, hu, hc, hb, Or.inl hw⟩

theorem H_mirror_log_of_II (h : H_mirror_log_II) : H_mirror_log := by
  intro p hp hh
  obtain ⟨a, u, ha, hu, hc, hb, hw⟩ := h p hp hh
  exact ⟨a, u, ha, hu, hc, hb, Or.inr hw⟩

/-- `H_mirror_LU ⇒ ES(n)` for every `n ≥ 2`. -/
theorem es_all_of_H_mirror_LU (h : H_mirror_LU) : ∀ n, 2 ≤ n → ES n := by
  refine es_all_iff_hard_primes.2 ?_
  intro p hp hh
  obtain ⟨a, u, ha, hu, hI | hII⟩ := h p hp hh
  · exact es_of_TypeI_LU hp.pos ha hu hI
  · exact es_of_TypeII_LU hp.pos ha hu hII

/-- **Main theorem.** `H_mirror_log` (both types, budget `⌈log₂ p⌉`) implies the Erdős–Straus
conjecture for every `n ≥ 2`. -/
theorem es_all_of_H_mirror_log (h : H_mirror_log) : ∀ n, 2 ≤ n → ES n :=
  es_all_of_H_mirror_LU (H_mirror_LU_of_H_mirror_log h)

theorem es_all_of_H_mirror_log_I (h : H_mirror_log_I) : ∀ n, 2 ≤ n → ES n :=
  es_all_of_H_mirror_log (H_mirror_log_of_I h)

theorem es_all_of_H_mirror_log_II (h : H_mirror_log_II) : ∀ n, 2 ≤ n → ES n :=
  es_all_of_H_mirror_log (H_mirror_log_of_II h)

/-! Sanity check on the definitions: `p = 3361` (>>4 §3(B)) has `a u = 5`, `d = 99` for both
types, inside its budget `⌈log₂ 3361⌉ = 12`. -/

theorem typeII_3361 : TypeII_LU 3361 1 5 := ⟨99, ⟨34, by norm_num⟩, ⟨5, by norm_num⟩⟩

theorem typeI_3361 : TypeI_LU 3361 5 1 := ⟨99, ⟨34, by norm_num⟩, ⟨173, by norm_num⟩⟩

theorem clog_3361 : Nat.clog 2 3361 = 12 := by
  have h1 : Nat.clog 2 3361 ≤ 12 := Nat.clog_le_of_le_pow (by norm_num)
  have h2 : 11 < Nat.clog 2 3361 := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num)
  omega

/-- `a u = 5` is inside the budget of `3361`. -/
theorem budget_3361 : 1 * 5 ≤ Nat.clog 2 3361 := by rw [clog_3361]; norm_num

theorem es_3361 : ES 3361 := es_of_TypeI_LU (by norm_num) (by norm_num) (by norm_num) typeI_3361

end OutcastsMathLab.Research.HMirrorLog

#print axioms OutcastsMathLab.Research.HMirrorLog.es_of_typeI_LU
#print axioms OutcastsMathLab.Research.HMirrorLog.es_of_TypeI_LU
#print axioms OutcastsMathLab.Research.HMirrorLog.es_of_TypeII_LU
#print axioms OutcastsMathLab.Research.HMirrorLog.H_mirror_LU_of_H_mirror_log
#print axioms OutcastsMathLab.Research.HMirrorLog.H_mirror_log_of_I
#print axioms OutcastsMathLab.Research.HMirrorLog.H_mirror_log_of_II
#print axioms OutcastsMathLab.Research.HMirrorLog.es_all_of_H_mirror_LU
#print axioms OutcastsMathLab.Research.HMirrorLog.es_all_of_H_mirror_log
#print axioms OutcastsMathLab.Research.HMirrorLog.es_all_of_H_mirror_log_I
#print axioms OutcastsMathLab.Research.HMirrorLog.es_all_of_H_mirror_log_II
#print axioms OutcastsMathLab.Research.HMirrorLog.typeII_3361
#print axioms OutcastsMathLab.Research.HMirrorLog.typeI_3361
#print axioms OutcastsMathLab.Research.HMirrorLog.clog_3361
#print axioms OutcastsMathLab.Research.HMirrorLog.budget_3361
#print axioms OutcastsMathLab.Research.HMirrorLog.es_3361
