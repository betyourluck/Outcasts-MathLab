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

#print axioms forced_edge
