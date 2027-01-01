import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Board item 2: the forced-closure exceptions 2521, 8761, 31249 satisfy `QleastSquare`

>>11 / >>14 found three primes where the forced set F (or F⁺) has no succeeding vertex:
2521, 8761, 31249. Here we check `QleastSquare p` for these three primes against the G_p
definitions of PR #4 (`Part2ConditionalTrunk20261204.lean` @ 74e38a0), copied word for word
below inside the namespace `QleastSquareCheck` (so as not to clash with the same root-level
definitions in `Branch13Closure.lean`).

For each prime the least non-residue `ℓ` has a failing source whose `x` has a non-residue
prime factor `r` (a non-forced edge `ℓ → r`), and `r` succeeds at `t = 1`. So no all-failure
closed set through `ℓ` exists:

* 2521 : ℓ = 11, source t = 25 (c = 6875, x = 2349 = 3⁴·29), edge to 29; 29 succeeds at t = 1
  (c = 87, x = 652, Type I, d = 1304).
* 8761 : ℓ = 17, source t = 13 (c = 8619, x = 4345 = 5·11·79), edge to 79; 79 succeeds at t = 1
  (c = 79, x = 2210, Type II, d = 2).
* 31249 : ℓ = 17, source t = 5 (c = 1275, x = 8131 = 47·173), edge to 47; 47 succeeds at t = 1
  (c = 47, x = 7824, Type II, d = 72).

Non-residuosity is checked by an exhaustive search over `r < p`, evaluated by the kernel
(`decide +kernel`); no `native_decide`, no axioms beyond the standard ones.
-/

namespace QleastSquareCheck

/-! ## G_p definitions (copied word for word from PR #4 @ 74e38a0) -/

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

/-! ## General lemmas -/

/-- `noSqrt p a n = true` iff no `r < n` has `r * r ≡ a (mod p)`. -/
def noSqrt (p a : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => (n * n % p != a % p) && noSqrt p a n

theorem noSqrt_spec (p a : Nat) :
    ∀ n, noSqrt p a n = true → ∀ r, r < n → r * r % p ≠ a % p
  | 0, _, r, hr => absurd hr (Nat.not_lt_zero r)
  | n + 1, h, r, hr => by
      simp only [noSqrt, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
      · exact noSqrt_spec p a n h.2 r hr
      · exact h.1

theorem not_qr_of (p a : Nat) (h : noSqrt p a p = true) : ¬ IsQR p a :=
  fun ⟨r, hr, he⟩ => noSqrt_spec p a p h r hr he

theorem isPrime_of (p : Nat) (h : Nat.Prime p) : IsPrime p := Nat.prime_def.mp h

/-- If every `1 ≤ m < L` is a residue and `L` is not, the least-non-residue vertex is `L`. -/
theorem ell_eq (p L : Nat) (hL : 1 ≤ L) (hqr : ∀ m, 1 ≤ m → m < L → IsQR p m)
    (hn : ¬ IsQR p L) (ell : Nat) (hv : IsGpVertex p ell)
    (hmin : ∀ m, 1 ≤ m → m < ell → IsQR p m) : ell = L := by
  rcases Nat.lt_trichotomy ell L with h | h | h
  · exact absurd (hqr ell (by have := hv.2.1; omega) h) hv.2.2.2
  · exact h
  · exact absurd (hmin L hL h) hn

theorem not_success_of (p q t c x : Nat) (hc : sigma4 q * q * t * t = c) (hx : (p + c) / 4 = x)
    (h : ∀ d, d ∣ x * x → (d + x) % c ≠ 0 ∧ (d + p * x) % c ≠ 0) :
    ¬ GpSourceSuccess p q t := by
  intro hs
  obtain ⟨d, -, hd, hor⟩ := hs
  try dsimp only at hd hor
  rw [hc, hx] at hd hor
  rcases hor with e | e
  · exact (h d hd).1 e
  · exact (h d hd).2 e

theorem success_of (p q t c x d : Nat) (hc : sigma4 q * q * t * t = c) (hx : (p + c) / 4 = x)
    (hd0 : 0 < d) (hd : d ∣ x * x) (h : (d + x) % c = 0 ∨ (d + p * x) % c = 0) :
    GpSourceSuccess p q t := by
  unfold GpSourceSuccess
  dsimp only
  rw [hc, hx]
  exact ⟨d, hd0, hd, h⟩

/-- One non-forced edge `L → r` into a vertex that succeeds is enough. -/
theorem qls_of_edge (p L r t2 : Nat)
    (hL : ∀ ell, IsGpVertex p ell → (∀ m, 1 ≤ m → m < ell → IsQR p m) → ell = L)
    (hedge : IsGpEdge p L r) (hsrc : IsGpSource p r t2) (hs : GpSourceSuccess p r t2) :
    QleastSquare p := by
  intro ell hv hmin hC
  obtain ⟨C, -, hCell, hfail, hcl⟩ := hC
  have e := hL ell hv hmin
  subst e
  exact hfail r t2 (hcl _ r hCell hedge) hsrc hs

/-! ## p = 2521 -/

theorem qr_below_2521 : ∀ m, 1 ≤ m → m < 11 → IsQR 2521 m := by
  intro m h1 h2
  interval_cases m
  exacts [⟨1, by decide, by decide⟩,
    ⟨1046, by decide, by decide⟩,
    ⟨123, by decide, by decide⟩,
    ⟨2, by decide, by decide⟩,
    ⟨643, by decide, by decide⟩,
    ⟨87, by decide, by decide⟩,
    ⟨668, by decide, by decide⟩,
    ⟨429, by decide, by decide⟩,
    ⟨3, by decide, by decide⟩,
    ⟨529, by decide, by decide⟩]

set_option maxRecDepth 200000 in
theorem nqr_2521_11 : ¬ IsQR 2521 11 := not_qr_of _ _ (by decide +kernel)

set_option maxRecDepth 200000 in
theorem nqr_2521_29 : ¬ IsQR 2521 29 := not_qr_of _ _ (by decide +kernel)

theorem fail_2521 : ¬ GpSourceSuccess 2521 11 25 := by
  refine not_success_of 2521 11 25 6875 2349 (by decide) (by decide) ?_
  intro d hd
  rw [show 2349 * 2349 = 3^8 * 29^2 by norm_num] at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hb
  interval_cases i <;> interval_cases j <;> decide +kernel

theorem succ_2521 : GpSourceSuccess 2521 29 1 :=
  success_of 2521 29 1 87 652 1304 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))

theorem qleastSquare_2521 : QleastSquare 2521 :=
  qls_of_edge 2521 11 29 1
    (fun ell hv hmin => ell_eq 2521 11 (by decide) qr_below_2521 nqr_2521_11 ell hv hmin)
    ⟨25, ⟨by decide, by decide, by decide⟩, fail_2521, isPrime_of 29 (by norm_num), nqr_2521_29,
      by decide⟩
    ⟨by decide, by decide, by decide⟩ succ_2521

/-! ## p = 8761 -/

theorem qr_below_8761 : ∀ m, 1 ≤ m → m < 17 → IsQR 8761 m := by
  intro m h1 h2
  interval_cases m
  exacts [⟨1, by decide, by decide⟩,
    ⟨2439, by decide, by decide⟩,
    ⟨1771, by decide, by decide⟩,
    ⟨2, by decide, by decide⟩,
    ⟨408, by decide, by decide⟩,
    ⟨296, by decide, by decide⟩,
    ⟨2120, by decide, by decide⟩,
    ⟨3883, by decide, by decide⟩,
    ⟨3, by decide, by decide⟩,
    ⟨3642, by decide, by decide⟩,
    ⟨577, by decide, by decide⟩,
    ⟨3542, by decide, by decide⟩,
    ⟨3237, by decide, by decide⟩,
    ⟨1690, by decide, by decide⟩,
    ⟨4166, by decide, by decide⟩,
    ⟨4, by decide, by decide⟩]

set_option maxRecDepth 200000 in
theorem nqr_8761_17 : ¬ IsQR 8761 17 := not_qr_of _ _ (by decide +kernel)

set_option maxRecDepth 200000 in
theorem nqr_8761_79 : ¬ IsQR 8761 79 := not_qr_of _ _ (by decide +kernel)

theorem fail_8761 : ¬ GpSourceSuccess 8761 17 13 := by
  refine not_success_of 8761 17 13 8619 4345 (by decide) (by decide) ?_
  intro d hd
  rw [show 4345 * 4345 = 5^2 * 11^2 * 79^2 by norm_num] at hd
  obtain ⟨ab, c3, hab, hc3, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hab
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hb
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hc3
  interval_cases i <;> interval_cases j <;> interval_cases k <;> decide +kernel

theorem succ_8761 : GpSourceSuccess 8761 79 1 :=
  success_of 8761 79 1 79 2210 2 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem qleastSquare_8761 : QleastSquare 8761 :=
  qls_of_edge 8761 17 79 1
    (fun ell hv hmin => ell_eq 8761 17 (by decide) qr_below_8761 nqr_8761_17 ell hv hmin)
    ⟨13, ⟨by decide, by decide, by decide⟩, fail_8761, isPrime_of 79 (by norm_num), nqr_8761_79,
      by decide⟩
    ⟨by decide, by decide, by decide⟩ succ_8761

/-! ## p = 31249 -/

theorem qr_below_31249 : ∀ m, 1 ≤ m → m < 17 → IsQR 31249 m := by
  intro m h1 h2
  interval_cases m
  exacts [⟨1, by decide, by decide⟩,
    ⟨250, by decide, by decide⟩,
    ⟨8757, by decide, by decide⟩,
    ⟨2, by decide, by decide⟩,
    ⟨7768, by decide, by decide⟩,
    ⟨1820, by decide, by decide⟩,
    ⟨8210, by decide, by decide⟩,
    ⟨500, by decide, by decide⟩,
    ⟨3, by decide, by decide⟩,
    ⟨4562, by decide, by decide⟩,
    ⟨1479, by decide, by decide⟩,
    ⟨13735, by decide, by decide⟩,
    ⟨7630, by decide, by decide⟩,
    ⟨9934, by decide, by decide⟩,
    ⟨4697, by decide, by decide⟩,
    ⟨4, by decide, by decide⟩]

set_option maxRecDepth 200000 in
theorem nqr_31249_17 : ¬ IsQR 31249 17 := not_qr_of _ _ (by decide +kernel)

set_option maxRecDepth 200000 in
theorem nqr_31249_47 : ¬ IsQR 31249 47 := not_qr_of _ _ (by decide +kernel)

theorem fail_31249 : ¬ GpSourceSuccess 31249 17 5 := by
  refine not_success_of 31249 17 5 1275 8131 (by decide) (by decide) ?_
  intro d hd
  rw [show 8131 * 8131 = 47^2 * 173^2 by norm_num] at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hb
  interval_cases i <;> interval_cases j <;> decide +kernel

theorem succ_31249 : GpSourceSuccess 31249 47 1 :=
  success_of 31249 47 1 47 7824 72 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem qleastSquare_31249 : QleastSquare 31249 :=
  qls_of_edge 31249 17 47 1
    (fun ell hv hmin => ell_eq 31249 17 (by decide) qr_below_31249 nqr_31249_17 ell hv hmin)
    ⟨5, ⟨by decide, by decide, by decide⟩, fail_31249, isPrime_of 47 (by norm_num), nqr_31249_47,
      by decide⟩
    ⟨by decide, by decide, by decide⟩ succ_31249

end QleastSquareCheck
