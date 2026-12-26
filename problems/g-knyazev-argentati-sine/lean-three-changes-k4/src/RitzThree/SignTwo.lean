import RitzThree.PlusPlusMinus

/-!
Module S3: the sign lemma for two fixed vectors. If `M x = x`, `N y = y` and the difference
`X M X* - Y N Y*` has norm at most `s` with `s² < 1 - |⟨x, C y⟩|²`, then
`(Cy)* M (Cy)` and `(Cx)* N (Cx)` are both larger than `|⟨x, C y⟩|²`.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. The real inequality -/

theorem sign_real (r s m n : ℝ) (hs : 0 ≤ s) (hrs : s ^ 2 < 1 - r ^ 2)
    (h : ∀ a b : ℝ, |a ^ 2 * (1 - r ^ 2 - n) - b ^ 2 * (1 - r ^ 2 - m)| ≤
      s * (a ^ 2 + b ^ 2 + 2 * a * b * r)) : 0 < m ∧ 0 < n := by
  have h0 : 0 < 1 - r ^ 2 := lt_of_le_of_lt (sq_nonneg s) hrs
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt (1 - r ^ 2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    exact Real.sqrt_pos.2 h0
  have hw2 : w ^ 2 = 1 - r ^ 2 := by
    rw [hw]
    exact Real.sq_sqrt h0.le
  have hsw : s < w := by
    rw [← hw2] at hrs
    by_contra hc
    have hc' := pow_le_pow_left₀ hw0.le (not_lt.1 hc) 2
    linarith
  have h1w : (1 + w) ≠ 0 := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a * (1 + w) = -r := ⟨-r / (1 + w), div_mul_cancel₀ _ h1w⟩
  have har : a * r = w - 1 := by
    refine mul_right_cancel₀ h1w ?_
    have h1 : a * r * (1 + w) = a * (1 + w) * r := by ring
    rw [h1, ha]
    linear_combination -hw2
  have ha2 : a ^ 2 * (1 + w) = 1 - w := by
    refine mul_right_cancel₀ h1w ?_
    have h1 : a ^ 2 * (1 + w) * (1 + w) = (a * (1 + w)) ^ 2 := by ring
    rw [h1, ha]
    linear_combination hw2
  obtain ⟨p, hp⟩ : ∃ p, p = a ^ 2 := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact sq_nonneg a
  rw [← hp] at ha2
  obtain ⟨v, hv⟩ : ∃ v, v = p + 2 * w - 1 := ⟨_, rfl⟩
  have hvw : v * (1 + w) = 2 * w ^ 2 := by
    rw [hv]
    linear_combination ha2
  have hv0 : 0 < v := by
    have h1 : 0 < v * (1 + w) := by
      rw [hvw]
      positivity
    by_contra hc
    have h2 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity : 0 ≤ 1 + w)
    linarith
  have hid : (1 - p) * w ^ 2 = w * v := by
    rw [hv]
    linear_combination (-w) * ha2
  have hp1 : p < 1 := by
    have h1 : (1 - p) * w ^ 2 > 0 := by
      rw [hid]
      exact mul_pos hw0 hv0
    by_contra hc
    have h2 := mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hc] : 1 - p ≤ 0) (sq_nonneg w)
    linarith
  have hsv : s * v < w * v := mul_lt_mul_of_pos_right hsw hv0
  have h1 := (abs_le.1 (h 1 a)).2
  have h2 := (abs_le.1 (h a 1)).1
  have e1 : (1 : ℝ) ^ 2 + a ^ 2 + 2 * 1 * a * r = v := by
    rw [hv, ← hp]
    linear_combination 2 * har
  have e2 : a ^ 2 + (1 : ℝ) ^ 2 + 2 * a * 1 * r = v := by
    rw [hv, ← hp]
    linear_combination 2 * har
  rw [e1, ← hw2, ← hp] at h1
  rw [e2, ← hw2, ← hp] at h2
  have k1 : p * m < n := by linarith
  have k2 : p * n < m := by linarith
  have k3 : 0 < m := by
    by_contra hm
    have hm' := not_lt.1 hm
    have h3 : p * (p * m) ≤ p * n := mul_le_mul_of_nonneg_left k1.le hp0
    have h4 : p * p ≤ 1 := by
      have h6 := mul_le_mul hp1.le hp1.le hp0 zero_le_one
      linarith
    have h5 : 0 ≤ (1 - p * p) * (-m) := mul_nonneg (by linarith) (by linarith)
    linarith
  exact ⟨k3, lt_of_le_of_lt (mul_nonneg hp0 k3.le) k1⟩

/-! ## 2. Quadratic forms -/

theorem ip_mul {m n : ℕ} (K : Mat m n) (u : Fin n → ℂ) (w : Fin m → ℂ) :
    star (K *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ (Kᴴ *ᵥ w) := by
  rw [star_mulVec, ← dotProduct_mulVec]

theorem quad_fix {n : ℕ} (M : Mat n n) (hM : M.IsHermitian) (x p : Fin n → ℂ) (a b r : ℝ)
    (hx : star x ⬝ᵥ x = 1) (hMx : M *ᵥ x = x) (hr : star x ⬝ᵥ p = (r : ℂ)) :
    (star ((a : ℂ) • x + (b : ℂ) • p) ⬝ᵥ (M *ᵥ ((a : ℂ) • x + (b : ℂ) • p))).re =
      a ^ 2 + 2 * a * b * r + b ^ 2 * (star p ⬝ᵥ (M *ᵥ p)).re := by
  have h1 : star x ⬝ᵥ (M *ᵥ p) = (r : ℂ) := by
    have h2 := ip_mul M x p
    rw [hM.eq, hMx] at h2
    rw [← h2, hr]
  have h3 : star p ⬝ᵥ x = (r : ℂ) := by
    have h4 : star p ⬝ᵥ x = star (star x ⬝ᵥ p) := star_dotProduct p x
    rw [h4, hr, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨P, hP⟩ : ∃ P, P = star p ⬝ᵥ (M *ᵥ p) := ⟨_, rfl⟩
  have h5 : star ((a : ℂ) • x + (b : ℂ) • p) = (a : ℂ) • star x + (b : ℂ) • star p := by
    rw [star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have h6 : star ((a : ℂ) • x + (b : ℂ) • p) ⬝ᵥ (M *ᵥ ((a : ℂ) • x + (b : ℂ) • p)) =
      ((a ^ 2 + 2 * a * b * r : ℝ) : ℂ) + ((b ^ 2 : ℝ) : ℂ) * P := by
    rw [h5, mulVec_add, mulVec_smul, mulVec_smul, hMx, add_dotProduct, smul_dotProduct,
      smul_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, hx, h1, h3, ← hP]
    simp only [smul_eq_mul]
    push_cast
    ring
  rw [h6, ← hP, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]

theorem phase (z : ℂ) : ∃ θ : ℂ, ‖θ‖ = 1 ∧ star θ * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by rw [hz, mul_zero, norm_zero, Complex.ofReal_zero]⟩
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hn' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
  refine ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg z)),
      inv_mul_cancel₀ hn]
  · rw [star_mul', mul_assoc, sp_star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    congr 1
    field_simp

/-! ## 3. The sign lemma -/

theorem sign_two_real {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (hXY : Xᴴ * Y = lkD c) (M N : Mat k k) (hM : M.IsHermitian)
    (hN : N.IsHermitian) (x y : Fin k → ℂ) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (hMx : M *ᵥ x = x) (hNy : N *ᵥ y = y) (r s : ℝ) (hr : star x ⬝ᵥ (lkD c *ᵥ y) = (r : ℂ))
    (hs : 0 ≤ s) (hrs : s ^ 2 < 1 - r ^ 2)
    (hD : ∀ z, |(star z ⬝ᵥ (diff X Y M N *ᵥ z)).re| ≤ s * (star z ⬝ᵥ z).re) :
    r ^ 2 < (star (lkD c *ᵥ y) ⬝ᵥ (M *ᵥ (lkD c *ᵥ y))).re ∧
      r ^ 2 < (star (lkD c *ᵥ x) ⬝ᵥ (N *ᵥ (lkD c *ᵥ x))).re := by
  have hYX : Yᴴ * X = lkD c := lk_cos_symm X Y c hXY
  obtain ⟨P, hP⟩ : ∃ P, P = (star (lkD c *ᵥ y) ⬝ᵥ (M *ᵥ (lkD c *ᵥ y))).re := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (star (lkD c *ᵥ x) ⬝ᵥ (N *ᵥ (lkD c *ᵥ x))).re := ⟨_, rfl⟩
  have hr' : star y ⬝ᵥ (lkD c *ᵥ x) = (r : ℂ) := by
    have h1 := ip_mul (lkD c) y x
    rw [lkD_star] at h1
    have h2 : star (lkD c *ᵥ y) ⬝ᵥ x = star (star x ⬝ᵥ (lkD c *ᵥ y)) := star_dotProduct _ _
    rw [← h1, h2, hr, Complex.star_def, Complex.conj_ofReal]
  have key : ∀ a b : ℝ, |a ^ 2 * (1 - r ^ 2 - (Q - r ^ 2)) - b ^ 2 * (1 - r ^ 2 - (P - r ^ 2))| ≤
      s * (a ^ 2 + b ^ 2 + 2 * a * b * r) := by
    intro a b
    have h := hD ((a : ℂ) • (X *ᵥ x) + (b : ℂ) • (Y *ᵥ y))
    have hXz : Xᴴ *ᵥ ((a : ℂ) • (X *ᵥ x) + (b : ℂ) • (Y *ᵥ y)) =
        (a : ℂ) • x + (b : ℂ) • (lkD c *ᵥ y) := by
      rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hX, hXY, one_mulVec]
    have hYz : Yᴴ *ᵥ ((a : ℂ) • (X *ᵥ x) + (b : ℂ) • (Y *ᵥ y)) =
        (b : ℂ) • y + (a : ℂ) • (lkD c *ᵥ x) := by
      rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hY, hYX, one_mulVec,
        add_comm]
    have hform : ∀ (W : Mat d k) (K : Mat k k) (z : Fin d → ℂ),
        star z ⬝ᵥ ((W * K * Wᴴ) *ᵥ z) = star (Wᴴ *ᵥ z) ⬝ᵥ (K *ᵥ (Wᴴ *ᵥ z)) := by
      intro W K z
      have h1 := sp_compress Wᴴ K z
      rwa [conjTranspose_conjTranspose] at h1
    have hn := quad_fix (1 : Mat d d) isHermitian_one (X *ᵥ x) (Y *ᵥ y) a b r
      (by rw [sp_isometry X hX, hx]) (one_mulVec _)
      (by rw [ip_mul, mulVec_mulVec, hXY, hr])
    rw [one_mulVec, one_mulVec, sp_isometry Y hY, hy, Complex.one_re] at hn
    unfold diff at h
    rw [Matrix.sub_mulVec, dotProduct_sub, hform, hform, hXz, hYz, Complex.sub_re,
      quad_fix M hM x _ a b r hx hMx hr, quad_fix N hN y _ b a r hy hNy hr', ← hP, ← hQ, hn] at h
    have e1 : a ^ 2 * (1 - r ^ 2 - (Q - r ^ 2)) - b ^ 2 * (1 - r ^ 2 - (P - r ^ 2)) =
        a ^ 2 + 2 * a * b * r + b ^ 2 * P - (b ^ 2 + 2 * b * a * r + a ^ 2 * Q) := by ring
    have e2 : a ^ 2 + b ^ 2 + 2 * a * b * r = a ^ 2 + 2 * a * b * r + b ^ 2 * 1 := by ring
    rw [e1, e2]
    exact h
  obtain ⟨h1, h2⟩ := sign_real r s _ _ hs hrs key
  rw [← hP, ← hQ]
  exact ⟨by linarith, by linarith⟩

/-- **Sign lemma.** -/
theorem sign_two {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (hXY : Xᴴ * Y = lkD c) (M N : Mat k k) (hM : M.IsHermitian)
    (hN : N.IsHermitian) (x y : Fin k → ℂ) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (hMx : M *ᵥ x = x) (hNy : N *ᵥ y = y) (s : ℝ) (hs : 0 ≤ s)
    (hrs : s ^ 2 < 1 - ‖star x ⬝ᵥ (lkD c *ᵥ y)‖ ^ 2)
    (hD : ∀ z, |(star z ⬝ᵥ (diff X Y M N *ᵥ z)).re| ≤ s * (star z ⬝ᵥ z).re) :
    ‖star x ⬝ᵥ (lkD c *ᵥ y)‖ ^ 2 < (star (lkD c *ᵥ y) ⬝ᵥ (M *ᵥ (lkD c *ᵥ y))).re ∧
      ‖star x ⬝ᵥ (lkD c *ᵥ y)‖ ^ 2 < (star (lkD c *ᵥ x) ⬝ᵥ (N *ᵥ (lkD c *ᵥ x))).re := by
  obtain ⟨θ, hθ, hθz⟩ := phase (star x ⬝ᵥ (lkD c *ᵥ y))
  have hx' : star (θ • x) ⬝ᵥ (θ • x) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, hx, smul_eq_mul, smul_eq_mul, mul_one,
      sp_star_mul, hθ, one_pow, Complex.ofReal_one]
  have hr : star (θ • x) ⬝ᵥ (lkD c *ᵥ y) = ((‖star x ⬝ᵥ (lkD c *ᵥ y)‖ : ℝ) : ℂ) := by
    rw [star_smul, smul_dotProduct, smul_eq_mul, hθz]
  have h := sign_two_real X Y c hX hY hXY M N hM hN (θ • x) y hx' hy
    (by rw [mulVec_smul, hMx]) hNy _ s hr hs hrs hD
  rw [mulVec_smul, form_smul, hθ, one_pow, one_mul] at h
  exact h

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.sign_real
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.sign_two
