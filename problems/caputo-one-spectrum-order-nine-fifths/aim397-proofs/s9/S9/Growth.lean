import S9.Limits

/-! # Section 9, step 3: growth in the complex plane (9.4) and Phragmén–Lindelöf

`|e(y)|, |w(y)| ≤ e^{σy}` for `|λ| = σ^α`, `σ ≥ 1`; `|Δ_p(λ)| ≤ C e^σ`; and an entire function of
such growth which is bounded on the real axis is constant. -/

open MeasureTheory Set Filter Topology

namespace AIM397.S9

open AIM397.NonrealZero AIM397.Kernels

lemma e_growth {lam : ℂ} {σ y : ℝ} (hσ : 1 ≤ σ) (h : ‖lam‖ = σ ^ alpha) (hy : 0 ≤ y) :
    ‖eK alpha lam y‖ ≤ Real.exp (σ * y) := by
  have h0 : 0 < σ := by linarith
  have h1 : 0 ≤ σ * y := by positivity
  have hs : 1 ≤ σ ^ (alpha - 1) := Real.one_le_rpow hσ (by norm_num [alpha])
  have hn : ‖-lam * ((y ^ alpha : ℝ) : ℂ)‖ = (σ * y) ^ alpha := by
    rw [norm_mul, norm_neg, h, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow h0.le hy]
  have h2 := ML_norm_le_real one_lt_alpha one_lt_alpha.le (-lam * ((y ^ alpha : ℝ) : ℂ))
  rw [hn] at h2
  have h3 := lemma_1_2_a h1
  have h4 := A_nonneg (σ * y)
  have h5 : Real.exp (σ * y) / alpha ≤ Real.exp (σ * y) :=
    div_le_self (Real.exp_pos _).le one_lt_alpha.le
  have h6 : 0 ≤ y ^ (alpha - 1) := Real.rpow_nonneg hy _
  have h7 : 0 ≤ y ^ (alpha - 1) * MLr alpha alpha ((σ * y) ^ alpha) :=
    mul_nonneg h6 ((norm_nonneg _).trans h2)
  rw [eK, norm_mul, Complex.norm_real, Real.norm_of_nonneg h6]
  calc _ ≤ y ^ (alpha - 1) * MLr alpha alpha ((σ * y) ^ alpha) := by gcongr
    _ ≤ σ ^ (alpha - 1) * (y ^ (alpha - 1) * MLr alpha alpha ((σ * y) ^ alpha)) :=
        le_mul_of_one_le_left h7 hs
    _ = Real.exp (σ * y) / alpha - A (σ * y) := by
        rw [← h3, Real.mul_rpow (z := alpha - 1) h0.le hy]; ring
    _ ≤ _ := by linarith

lemma w_growth {lam : ℂ} {σ y : ℝ} (hσ : 1 ≤ σ) (h : ‖lam‖ = σ ^ alpha) (hy : 0 ≤ y) :
    ‖wK alpha lam y‖ ≤ Real.exp (σ * y) := by
  have h0 : 0 < σ := by linarith
  have h1 : 0 ≤ σ * y := by positivity
  have hn : ‖-lam * ((y ^ alpha : ℝ) : ℂ)‖ = (σ * y) ^ alpha := by
    rw [norm_mul, norm_neg, h, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow h0.le hy]
  have h2 := ML_norm_le_real one_lt_alpha one_le_two (-lam * ((y ^ alpha : ℝ) : ℂ))
  rw [hn] at h2
  have h3 := lemma_1_2_b h1
  have h4 := B_nonneg (σ * y)
  have h5 : Real.exp (σ * y) / alpha ≤ Real.exp (σ * y) :=
    div_le_self (Real.exp_pos _).le one_lt_alpha.le
  have h7 : 0 ≤ y * MLr alpha 2 ((σ * y) ^ alpha) := mul_nonneg hy ((norm_nonneg _).trans h2)
  rw [wK, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy]
  calc _ ≤ y * MLr alpha 2 ((σ * y) ^ alpha) := by gcongr
    _ ≤ σ * (y * MLr alpha 2 ((σ * y) ^ alpha)) := le_mul_of_one_le_left h7 hσ
    _ = Real.exp (σ * y) / alpha - B (σ * y) := by rw [← h3]; ring
    _ ≤ _ := by linarith

/-- `|Δ_p(λ)| ≤ C e^{|λ|^{1/α}}`. -/
theorem char_growth {p : ℝ → ℝ} (hp : ContinuousOn p (Icc 0 1)) {D : ℂ → ℂ}
    (hD : IsCharFun (9 / 5) p D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℂ) (σ : ℝ), 1 ≤ σ → ‖lam‖ = σ ^ alpha →
      ‖D lam‖ ≤ C * Real.exp σ := by
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  set M := max M' 1 with hMd
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖p t‖ ≤ M := fun t ht => (hM' t ht).trans (le_max_left _ _)
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨2 * Real.exp (2 * M), by positivity, fun lam σ hσ hl => ?_⟩
  obtain ⟨u, hu, hu1⟩ := hD lam
  obtain ⟨huc, hsol⟩ := (lemma_1_1_equiv one_lt_alpha lam (Foundations.isPotential_of_continuousOn hp) u).1 hu
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (0 : ℝ) 1) ⟨0, by simp⟩
    (f := fun y => Real.exp (-((σ + 2 * M) * y)) * ‖u y‖)
    ((by fun_prop : Continuous fun y : ℝ => Real.exp (-((σ + 2 * M) * y))).continuousOn.mul huc.norm)
  set S := Real.exp (-((σ + 2 * M) * x)) * ‖u x‖ with hS
  have hS0 : 0 ≤ S := by positivity
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ S * Real.exp ((σ + 2 * M) * t) := fun t ht => by
    have h : Real.exp (-((σ + 2 * M) * t)) * ‖u t‖ ≤ S := hmax ht
    rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm] at h
  have hcv : ‖cv (eK alpha lam) (fun t => (p t : ℂ) * u t) x‖ ≤
      S / 2 * Real.exp ((σ + 2 * M) * x) := by
    have h1 : ‖cv (eK alpha lam) (fun t => (p t : ℂ) * u t) x‖ ≤
        ∫ t in Ioo (0 : ℝ) x, M * S * Real.exp (σ * x) * Real.exp (2 * M * t) := by
      refine norm_integral_le_of_norm_le ?_ ?_
      · exact ((by fun_prop : Continuous fun t : ℝ =>
          M * S * Real.exp (σ * x) * Real.exp (2 * M * t)).continuousOn
          |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hx.2⟩
        rw [norm_mul, norm_mul, Complex.norm_real]
        calc _ ≤ Real.exp (σ * (x - t)) * (M * (S * Real.exp ((σ + 2 * M) * t))) := by
              gcongr
              · exact e_growth hσ hl (by linarith [ht.2])
              · exact hM t ht'
              · exact hle t ht'
          _ = M * S * (Real.exp (σ * (x - t)) * Real.exp ((σ + 2 * M) * t)) := by ring
          _ = _ := by rw [← Real.exp_add, mul_assoc (M * S), ← Real.exp_add]; congr 2; ring
    refine h1.trans ?_
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1,
      intervalIntegral.integral_comp_mul_left (fun t => Real.exp t) (by positivity : 2 * M ≠ 0),
      integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
    calc M * S * Real.exp (σ * x) * ((2 * M)⁻¹ * (Real.exp (2 * M * x) - 1)) ≤
          M * S * Real.exp (σ * x) * ((2 * M)⁻¹ * Real.exp (2 * M * x)) := by gcongr; linarith
      _ = S / 2 * (Real.exp (σ * x) * Real.exp (2 * M * x)) := by field_simp
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hS2 : S ≤ 2 := by
    have h1 : ‖u x‖ ≤ Real.exp (σ * x) + S / 2 * Real.exp ((σ + 2 * M) * x) := by
      rw [hsol x hx]
      exact (norm_add_le _ _).trans (add_le_add (w_growth hσ hl hx.1) hcv)
    have h2 : Real.exp (σ * x) ≤ Real.exp ((σ + 2 * M) * x) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg hM0.le hx.1])
    have h3 : S ≤ 1 + S / 2 := by
      nth_rw 1 [hS]
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith
    linarith
  have h := hle 1 (by simp)
  rw [hu1, mul_one, Real.exp_add] at h
  calc _ ≤ S * (Real.exp σ * Real.exp (2 * M)) := h
    _ ≤ 2 * (Real.exp σ * Real.exp (2 * M)) := by gcongr
    _ = _ := by ring

/-- Phragmén–Lindelöf and Liouville, for order `5/9 < 1`: an entire function bounded by
`C e^{|λ|^{5/9}}` and bounded on the real axis is constant. -/
theorem entire_const {g : ℂ → ℂ} (hg : Differentiable ℂ g) {C B : ℝ}
    (hgr : ∀ (lam : ℂ) (σ : ℝ), 1 ≤ σ → ‖lam‖ = σ ^ alpha → ‖g lam‖ ≤ C * Real.exp σ)
    (hb : ∀ x : ℝ, ‖g (x : ℂ)‖ ≤ B) (z w : ℂ) : g z = g w := by
  set h : ℂ → ℂ := fun z => g (z ^ 2) with hh
  have hd : Differentiable ℂ h := hg.comp (differentiable_id.pow 2)
  have hre : ∀ x : ℝ, ‖h x‖ ≤ B := fun x => by
    have := hb (x ^ 2); rw [hh]; push_cast at this; exact this
  have him : ∀ x : ℝ, ‖h (x * Complex.I)‖ ≤ B := fun x => by
    have := hb (-(x ^ 2)); rw [hh]
    simp only [mul_pow, Complex.I_sq, mul_neg_one]; push_cast at this; exact this
  have hO : ∀ s : Set ℂ, ∃ c < (2 : ℝ), ∃ B,
      h =O[Bornology.cobounded ℂ ⊓ 𝓟 s] fun z => Real.exp (B * ‖z‖ ^ c) := by
    intro s
    refine ⟨10 / 9, by norm_num, 1, Asymptotics.IsBigO.of_bound C ?_⟩
    refine Filter.Eventually.filter_mono inf_le_left ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with z hz
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine hgr (z ^ 2) _ (Real.one_le_rpow hz (by norm_num)) ?_
    rw [norm_pow, ← Real.rpow_mul (norm_nonneg _), alpha, ← Real.rpow_natCast]
    norm_num
  have hbd : ∀ z, ‖h z‖ ≤ B := by
    intro z
    rcases le_total 0 z.re with h1 | h1 <;> rcases le_total 0 z.im with h2 | h2
    · exact PhragmenLindelof.quadrant_I hd.diffContOnCl (hO _) (fun x _ => hre x)
        (fun x _ => him x) h1 h2
    · exact PhragmenLindelof.quadrant_IV hd.diffContOnCl (hO _) (fun x _ => hre x)
        (fun x _ => him x) h1 h2
    · exact PhragmenLindelof.quadrant_II hd.diffContOnCl (hO _) (fun x _ => hre x)
        (fun x _ => him x) h1 h2
    · exact PhragmenLindelof.quadrant_III hd.diffContOnCl (hO _) (fun x _ => hre x)
        (fun x _ => him x) h1 h2
  have hconst := hd.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨B, by rintro _ ⟨z, rfl⟩; exact hbd z⟩)
  obtain ⟨z', hz'⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  obtain ⟨w', hw'⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
  have h3 : g (z' ^ 2) = g (w' ^ 2) := hconst z' w'
  rwa [hz', hw'] at h3

end AIM397.S9
