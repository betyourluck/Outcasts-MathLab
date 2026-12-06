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
