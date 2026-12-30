import Nufft.Defs
/-!
# The Paley-Wiener direction that is needed

An entire function of exponential type `A` with cubic decay on horizontal lines has a Fourier
transform that vanishes outside `[-A/2π, A/2π]`. The proof moves the line of integration.
-/
open MeasureTheory Filter Topology Complex
open scoped FourierTransform

namespace Nufft

/-- Exponential type `A` with cubic decay. -/
def PW (F : ℂ → ℂ) (A C : ℝ) : Prop :=
  ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (A * |z.im|) * (1 + z.re^2)⁻¹ * (1 + |z.re|)⁻¹

lemma PW.nonneg {F : ℂ → ℂ} {A C : ℝ} (h : PW F A C) : 0 ≤ C := by
  have := (norm_nonneg _).trans (h 0)
  simpa using this

lemma PW.le {F : ℂ → ℂ} {A C : ℝ} (h : PW F A C) (z : ℂ) :
    ‖F z‖ ≤ C * Real.exp (A * |z.im|) * (1 + z.re^2)⁻¹ := by
  refine (h z).trans ?_
  have hC := h.nonneg
  refine mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ ?_)
  linarith [abs_nonneg z.re]

lemma line_continuous {F : ℂ → ℂ} (hF : Continuous F) (h : ℝ) :
    Continuous fun t : ℝ => F (t + h * I) := by fun_prop

lemma PW.integrable_line {F : ℂ → ℂ} {A C : ℝ} (hF : Continuous F) (h : PW F A C) (y : ℝ) :
    Integrable fun t : ℝ => F (t + y * I) := by
  refine (integrable_inv_one_add_sq.const_mul (C * Real.exp (A * |y|))).mono'
    (line_continuous hF y).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  simpa using h.le (t + y * I)

/-- Moving the line of integration. -/
lemma integral_line_eq {G : ℂ → ℂ} (hG : Differentiable ℂ G) (h : ℝ) {D : ℝ}
    (hb : ∀ z : ℂ, |z.im| ≤ |h| → ‖G z‖ ≤ D * (1 + z.re^2)⁻¹) :
    ∫ t : ℝ, G t = ∫ t : ℝ, G (t + h * I) := by
  have hD : 0 ≤ D := by
    have := (norm_nonneg _).trans (hb 0 (by simp))
    simpa using this
  have hi : ∀ y : ℝ, |y| ≤ |h| → Integrable fun t : ℝ => G (t + y * I) := fun y hy =>
    (integrable_inv_one_add_sq.const_mul D).mono'
      (line_continuous hG.continuous y).aestronglyMeasurable
      (ae_of_all _ fun t => by simpa using hb (t + y * I) (by simpa using hy))
  have h0 : Integrable fun t : ℝ => G t := by simpa using hi 0 (by simp)
  have l0 : Tendsto (fun R : ℝ => ∫ t in (-R)..R, G t) atTop (𝓝 (∫ t : ℝ, G t)) :=
    intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have l1 : Tendsto (fun R : ℝ => ∫ t in (-R)..R, G (t + h * I)) atTop
      (𝓝 (∫ t : ℝ, G (t + h * I))) :=
    intervalIntegral_tendsto_integral (hi h le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have lim0 : Tendsto (fun R : ℝ => D * (1 + R^2)⁻¹ * |h|) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => (1 + R^2)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num))
    simpa using ((tendsto_inv_atTop_zero.comp this).const_mul D).mul_const |h|
  have side : ∀ s : ℝ, s^2 = 1 → Tendsto (fun R : ℝ => I • ∫ y in (0:ℝ)..h, G ((s*R : ℝ) + y * I))
      atTop (𝓝 0) := by
    intro s hs
    refine squeeze_zero_norm (fun R => ?_) lim0
    rw [norm_smul, norm_I, one_mul]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
      (f := fun y : ℝ => G ((s*R : ℝ) + y * I)) (C := D * (1 + R^2)⁻¹) (fun y hy => by
        have hy' : |y| ≤ |h| := by
          rcases Set.mem_uIoc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_pos h1]; exact h2.trans (le_abs_self h)
          · rw [abs_of_nonpos h2]; linarith [neg_abs_le h]
        have := hb ((s*R : ℝ) + y * I) (by simpa using hy')
        simpa [mul_pow, hs] using this)
    simpa using this
  have key : ∀ R : ℝ, (∫ t in (-R)..R, G t) - (∫ t in (-R)..R, G (t + h * I)) +
      I • (∫ y in (0:ℝ)..h, G ((1*R : ℝ) + y * I)) -
      I • (∫ y in (0:ℝ)..h, G (((-1)*R : ℝ) + y * I)) = 0 := by
    intro R
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ((-R : ℝ) : ℂ)
      ((R : ℂ) + h * I) hG.differentiableOn
    simpa using this
  have lim := ((l0.sub l1).add (side 1 (by norm_num))).sub (side (-1) (by norm_num))
  have : Tendsto (fun _ : ℝ => (0:ℂ)) atTop
      (𝓝 ((∫ t : ℝ, G t) - (∫ t : ℝ, G (t + h * I)) + 0 - 0)) := lim.congr key
  have := tendsto_nhds_unique this tendsto_const_nhds
  simp only [add_zero, sub_zero] at this
  exact sub_eq_zero.mp this

/-- **Paley-Wiener**, the direction used here. -/
theorem fourier_eq_zero {F : ℂ → ℂ} {A C : ℝ} (hF : Differentiable ℂ F) (h : PW F A C)
    (hA : 0 ≤ A) {y : ℝ} (hy : A < 2 * Real.pi * |y|) :
    𝓕 (fun t : ℝ => F t) y = 0 := by
  have hC := h.nonneg
  set G : ℂ → ℂ := fun z => exp (-2 * Real.pi * y * z * I) * F z with hGdef
  have hG : Differentiable ℂ G := by
    have : Differentiable ℂ fun z : ℂ => exp (-2 * Real.pi * y * z * I) := by fun_prop
    exact this.mul hF
  have hnorm : ∀ z : ℂ, ‖exp (-2 * Real.pi * y * z * I)‖ = Real.exp (2 * Real.pi * y * z.im) := by
    intro z
    rw [norm_exp]
    congr 1
    have : (-2 * Real.pi * y * z * I : ℂ) = ((-2 * Real.pi * y : ℝ) : ℂ) * (z * I) := by
      push_cast; ring
    rw [this, re_ofReal_mul]; simp
  have e0 : 𝓕 (fun t : ℝ => F t) y = ∫ t : ℝ, G t := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hGdef, smul_eq_mul]
    congr 2; push_cast; ring
  set K := ∫ t : ℝ, (1 + t^2)⁻¹
  have hK : 0 ≤ K := integral_nonneg fun t => by positivity
  have bound : ∀ H : ℝ, 0 ≤ H →
      ‖𝓕 (fun t : ℝ => F t) y‖ ≤ C * K * Real.exp (-(2 * Real.pi * |y| - A) * H) := by
    intro H hH
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, |s| = 1 ∧ y * s = -|y| := by
      rcases le_total 0 y with h | h
      · exact ⟨-1, by simp, by rw [abs_of_nonneg h]; ring⟩
      · exact ⟨1, by simp, by rw [abs_of_nonpos h]; ring⟩
    have hsH : |s * H| = H := by rw [abs_mul, hs, one_mul, abs_of_nonneg hH]
    rw [e0, integral_line_eq hG (s * H)
      (D := Real.exp (2 * Real.pi * |y| * H) * (C * Real.exp (A * H))) ?_]
    · refine (norm_integral_le_of_norm_le
        (integrable_inv_one_add_sq.const_mul (C * Real.exp (-(2 * Real.pi * |y| - A) * H)))
        (ae_of_all _ fun t => ?_)).trans ?_
      · have h1 := h.le (t + (s * H : ℝ) * I)
        simp only [hGdef, norm_mul, hnorm]
        have im : ((t:ℂ) + (s * H : ℝ) * I).im = s * H := by simp
        have re : ((t:ℂ) + (s * H : ℝ) * I).re = t := by simp
        rw [im, re, hsH] at h1
        rw [im]
        have : 2 * Real.pi * y * (s * H) = -(2 * Real.pi * |y|) * H := by
          linear_combination (2 * Real.pi * H) * hs'
        rw [this]
        calc _ ≤ Real.exp (-(2 * Real.pi * |y|) * H) *
              (C * Real.exp (A * H) * (1 + t^2)⁻¹) := by gcongr
          _ = C * (Real.exp (-(2 * Real.pi * |y|) * H) * Real.exp (A * H)) * (1 + t^2)⁻¹ := by ring
          _ = _ := by rw [← Real.exp_add]; congr 3; ring
      · rw [integral_const_mul]; apply le_of_eq; ring
    · intro z hz
      rw [hsH] at hz
      simp only [hGdef, norm_mul, hnorm]
      have h1 := h.le z
      have h2 : 2 * Real.pi * y * z.im ≤ 2 * Real.pi * |y| * H := by
        have : y * z.im ≤ |y| * H := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
        nlinarith [Real.pi_pos]
      have h3 : ‖F z‖ ≤ C * Real.exp (A * H) * (1 + z.re^2)⁻¹ := h1.trans (by gcongr)
      calc _ ≤ Real.exp (2 * Real.pi * |y| * H) *
            (C * Real.exp (A * H) * (1 + z.re^2)⁻¹) :=
            mul_le_mul (Real.exp_le_exp.mpr h2) h3 (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring
  have lim : Tendsto (fun H : ℝ => C * K * Real.exp (-(2 * Real.pi * |y| - A) * H)) atTop
      (𝓝 0) := by
    have : Tendsto (fun H : ℝ => -(2 * Real.pi * |y| - A) * H) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul (C * K)
  have := ge_of_tendsto lim ((eventually_ge_atTop 0).mono bound)
  exact norm_le_zero_iff.mp this

/-- A continuous Lipschitz function supported in `[-L, L]` has bounded variation. -/
lemma boundedVariation_of_lipschitz {ψ : ℝ → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ) {L : ℝ}
    (hL : 0 ≤ L) (hs : ∀ x, L < |x| → ψ x = 0) : BoundedVariationOn ψ Set.univ := by
  have hLL : -L ≤ L := by linarith
  have hcl : ∀ x, L ≤ |x| → ψ x = 0 := by
    intro x hx
    rcases hx.lt_or_eq with h | h
    · exact hs x h
    · have hc : ({x | ψ x = 0} : Set ℝ) ∈ 𝓝[{x | L < |x|}] x :=
        mem_of_superset self_mem_nhdsWithin hs
      have hcl : IsClosed {x | ψ x = 0} := isClosed_eq hψ.continuous continuous_const
      have : x ∈ closure {x : ℝ | L < |x|} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        rcases le_total 0 x with h0 | h0
        · refine ⟨x + ε/2, ?_, ?_⟩
          · change L < |_|; rw [abs_of_nonneg h0] at h
            rw [abs_of_nonneg (by linarith)]; linarith
          · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        · refine ⟨x - ε/2, ?_, ?_⟩
          · change L < |_|; rw [abs_of_nonpos h0] at h
            rw [abs_of_nonpos (by linarith)]; linarith
          · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      exact (hcl.closure_subset_iff.mpr (fun x hx => hs x hx)) this
  have h1 : BoundedVariationOn ψ (Set.Icc (-L) L) := by
    have := hψ.locallyBoundedVariationOn Set.univ (-L) L trivial trivial
    simpa using this
  have h2 : ψ = ψ ∘ fun x => (Set.projIcc (-L) L hLL x : ℝ) := by
    ext x
    simp only [Function.comp]
    by_cases hx : x ∈ Set.Icc (-L) L
    · rw [Set.projIcc_of_mem hLL hx]
    · have hx' : L ≤ |x| := by
        by_contra hc
        push Not at hc
        exact hx ⟨(abs_lt.mp hc).1.le, (abs_lt.mp hc).2.le⟩
      rw [hcl x hx']
      symm
      rcases le_total x (-L) with h | h
      · rw [Set.projIcc_of_le_left hLL h]; exact hcl _ (by simp [abs_of_nonneg hL])
      · have : L ≤ x := by
          by_contra hc
          exact hx ⟨h, by linarith⟩
        rw [Set.projIcc_of_right_le hLL this]; exact hcl _ (by simp [abs_of_nonneg hL])
  rw [h2]
  refine ne_top_of_le_ne_top h1 (eVariationOn.comp_le_of_monotoneOn ψ _ ?_ ?_)
  · exact fun x _ y _ hxy => Set.monotone_projIcc hLL hxy
  · exact fun x _ => (Set.projIcc (-L) L hLL x).2

/-- From an entire function `F`, real and even on the real line, to the kernel with
`ψ̂(ξ) = F(ξ/n)`. -/
theorem exists_kernel {F : ℂ → ℂ} {A C : ℝ} (hF : Differentiable ℂ F) (h : PW F A C)
    (hA : 0 ≤ A) (hreal : ∀ t : ℝ, (F t).im = 0) (heven : ∀ t : ℝ, F (-t) = F t)
    {n : ℝ} (hn : 0 < n) :
    ∃ ψ : ℝ → ℝ, IsKernel ψ (A / n) ∧ Continuous ψ ∧ (∀ x, ψ (-x) = ψ x) ∧
      ∀ ξ : ℝ, ft ψ ξ = F ((ξ / n : ℝ)) := by
  have hC := h.nonneg
  have hpi := Real.pi_pos
  set f : ℝ → ℂ := fun t => F t with hf
  have fc : Continuous f := hF.continuous.comp continuous_ofReal
  have fi : Integrable f := by simpa using h.integrable_line hF.continuous 0
  have fi' : Integrable fun x : ℝ => x • f x := by
    refine (integrable_inv_one_add_sq.const_mul C).mono'
      (by fun_prop) (ae_of_all _ fun t => ?_)
    have h1 := h t
    simp only [ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one, ofReal_re] at h1
    rw [norm_smul, Real.norm_eq_abs]
    have h2 : |t| * (1 + |t|)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
    calc |t| * ‖F t‖ ≤ |t| * (C * (1 + t^2)⁻¹ * (1 + |t|)⁻¹) := by gcongr
      _ = C * (1 + t^2)⁻¹ * (|t| * (1 + |t|)⁻¹) := by ring
      _ ≤ C * (1 + t^2)⁻¹ * 1 := by gcongr
      _ = _ := by ring
  set g : ℝ → ℂ := 𝓕 f with hg
  have gsupp : ∀ y : ℝ, A < 2 * Real.pi * |y| → g y = 0 := fun y hy => fourier_eq_zero hF h hA hy
  -- the transform is real and even
  have greal : ∀ y, (starRingEnd ℂ) (g y) = g y := by
    intro y
    simp only [hg]
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [smul_eq_mul, map_mul, hf]
    rw [ofReal_neg, heven, conj_eq_iff_im.mpr (hreal t), ← exp_conj]
    congr 2
    simp [Complex.conj_ofNat]
  have geven : ∀ y, g (-y) = g y := by
    intro y
    simp only [hg]
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [smul_eq_mul, hf]
    rw [ofReal_neg, heven]
    congr 2
    push_cast; ring
  -- the transform is Lipschitz
  obtain ⟨M, hM⟩ : ∃ M : NNReal, LipschitzWith M g := by
    refine ⟨Real.toNNReal (∫ x : ℝ, ‖(-2 * Real.pi * I * x) • f x‖), ?_⟩
    refine lipschitzWith_of_nnnorm_deriv_le
      (fun w => (Real.hasDerivAt_fourier fi fi' w).differentiableAt) fun w => ?_
    rw [Real.deriv_fourier fi fi', ← NNReal.coe_le_coe,
      Real.coe_toNNReal _ (integral_nonneg fun x => norm_nonneg _)]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have gc : Continuous g := hM.continuous
  have gcs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(A / (2 * Real.pi)))
      (b := A / (2 * Real.pi))) fun y hy => gsupp y ?_
    by_contra hc
    push Not at hc
    refine hy (abs_le.mp ?_)
    rw [le_div_iff₀ (by positivity)]; linarith
  have gi : Integrable g := gc.integrable_of_hasCompactSupport gcs
  have inv : 𝓕⁻ g = f := fc.fourierInv_fourier_eq fi gi
  set a : ℝ := n / (2 * Real.pi) with ha
  have ha0 : 0 < a := by positivity
  set ψ : ℝ → ℝ := fun x => a * (g (a * x)).re with hψ
  have hψc : ∀ x, (ψ x : ℂ) = a * g (a * x) := by
    intro x
    rw [hψ]; push_cast
    rw [conj_eq_iff_re.mp (greal _)]
  have ψsupp : ∀ x, A / n < |x| → ψ x = 0 := by
    intro x hx
    have : g (a * x) = 0 := by
      refine gsupp _ ?_
      rw [abs_mul, abs_of_pos ha0, ha]
      rw [div_lt_iff₀ hn] at hx
      have : 2 * Real.pi * (n / (2 * Real.pi) * |x|) = |x| * n := by field_simp
      linarith
    simp [hψ, this]
  have ψlip : LipschitzWith (a.toNNReal * (M * a.toNNReal)) ψ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := hM.dist_le_mul (a * x) (a * y)
    rw [dist_eq_norm, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ha0] at h1
    have h2 := (abs_re_le_norm (g (a * x) - g (a * y))).trans h1
    simp only [hψ]
    rw [← mul_sub, abs_mul, abs_of_pos ha0, ← sub_re]
    push_cast
    rw [Real.coe_toNNReal _ ha0.le]
    calc _ ≤ a * (M * (a * |x - y|)) := by gcongr
      _ = _ := by ring
  have ψc : Continuous ψ := ψlip.continuous
  have ψcs : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(A / n)) (b := A / n)) fun y hy =>
      ψsupp y ?_
    by_contra hc
    push Not at hc
    exact hy (abs_le.mp hc)
  refine ⟨ψ, ⟨ψc.integrable_of_hasCompactSupport ψcs,
    boundedVariation_of_lipschitz ψlip (by positivity) ψsupp, ψsupp⟩, ψc, ?_, ?_⟩
  · intro x
    simp only [hψ]
    rw [mul_neg, geven]
  · intro ξ
    unfold ft
    have e1 : ∀ x : ℝ, (ψ x : ℂ) * exp (I * ξ * x) =
        a * (fun y : ℝ => exp (((2 * Real.pi * (y * (ξ / n)) : ℝ) : ℂ) * I) * g y) (a * x) := by
      intro x
      simp only [hψc]
      have : (((2 * Real.pi * (a * x * (ξ / n)) : ℝ) : ℂ) * I) = I * ξ * x := by
        have : 2 * Real.pi * (a * x * (ξ / n)) = ξ * x := by rw [ha]; field_simp
        rw [this]; push_cast; ring
      rw [this]; ring
    simp_rw [e1]
    rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun y : ℝ => exp (((2 * Real.pi * (y * (ξ / n)) : ℝ) : ℂ) * I) * g y) a,
      abs_of_pos (inv_pos.mpr ha0)]
    have e2 := congrFun inv (ξ / n)
    rw [Real.fourierInv_eq'] at e2
    have e3 : ∫ y : ℝ, exp (((2 * Real.pi * (y * (ξ / n)) : ℝ) : ℂ) * I) * g y = f (ξ / n) := by
      rw [← e2]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp [mul_comm]
    rw [e3, real_smul]
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    push_cast
    field_simp
    simp [hf]

end Nufft
