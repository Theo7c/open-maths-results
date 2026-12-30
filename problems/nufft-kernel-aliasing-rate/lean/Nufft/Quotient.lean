import Nufft.CosSqrt
/-!
# Moving two zeros of `cos (τ √(s - d))`

If `z₀ ≠ z₁` are zeros of `cos (τ √(s - d))`, then
`cos (τ √(s - d)) (s² + Bs + D) / ((s - z₀)(s - z₁))` is entire, with the same growth.
-/
open Filter Topology

namespace Nufft

theorem exists_quotient {d τ z₀ z₁ : ℝ} (B D : ℝ) (hd : 0 ≤ d) (hτ : 0 ≤ τ)
    (h0 : cosq (τ^2 * (z₀ - d)) = 0) (h1 : cosq (τ^2 * (z₁ - d)) = 0) (hne : z₀ ≠ z₁) :
    ∃ (f : ℂ → ℂ) (fr : ℝ → ℝ), Differentiable ℂ f ∧ (∀ s : ℝ, f s = fr s) ∧ Continuous fr ∧
      (∃ C : ℝ, ∀ t : ℂ, ‖f (t^2)‖ ≤ C * Real.exp (τ * |t.im|)) ∧
      ∀ s, s ≠ z₀ → s ≠ z₁ →
        fr s = cosq (τ^2 * (s - d)) * ((s^2 + B * s + D) / ((s - z₀) * (s - z₁))) := by
  set c : ℂ → ℂ := fun z => cosqC (τ^2 * (z - d)) with hc
  have cd : Differentiable ℂ c :=
    differentiable_cosqC.comp ((differentiable_id.sub_const _).const_mul _)
  have creal : ∀ s : ℝ, c s = cosq (τ^2 * (s - d)) := by
    intro s
    simp only [hc]
    rw [← cosqC_real]; push_cast; rfl
  have hds : ∀ (F : ℂ → ℂ) (a : ℂ), Differentiable ℂ F → Differentiable ℂ (dslope F a) := by
    intro F a hF
    exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := Set.univ) (c := a)
      univ_mem).mpr hF.differentiableOn)
  set q₁ := dslope c z₀
  set q₂ := dslope q₁ z₁
  have q1d : Differentiable ℂ q₁ := hds _ _ cd
  have q2d : Differentiable ℂ q₂ := hds _ _ q1d
  have e1 : ∀ z, c z = (z - z₀) * q₁ z := by
    intro z
    have := sub_smul_dslope c (z₀ : ℂ) z
    rw [creal z₀, h0] at this
    simpa using this.symm
  have hz : (z₁ : ℂ) - z₀ ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hne.symm
  have q10 : q₁ z₁ = 0 := by
    have := e1 z₁
    rw [creal z₁, h1] at this
    simpa [hz] using this.symm
  have e2 : ∀ z, c z = (z - z₀) * (z - z₁) * q₂ z := by
    intro z
    have := sub_smul_dslope q₁ (z₁ : ℂ) z
    rw [q10] at this
    rw [e1 z, mul_assoc]
    congr 1
    simpa using this.symm
  set f : ℂ → ℂ := fun z => (z^2 + B * z + D) * q₂ z with hf
  have fd : Differentiable ℂ f := by
    refine Differentiable.mul ?_ q2d
    fun_prop
  have hoff : ∀ s : ℝ, s ≠ z₀ → s ≠ z₁ →
      f s = ((cosq (τ^2 * (s - d)) * ((s^2 + B * s + D) / ((s - z₀) * (s - z₁))) : ℝ) : ℂ) := by
    intro s hs0 hs1
    have a0 : (s : ℂ) - z₀ ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hs0
    have a1 : (s : ℂ) - z₁ ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hs1
    have := e2 s
    rw [creal] at this
    simp only [hf]
    push_cast
    rw [this]
    field_simp
  have him : ∀ s : ℝ, (f s).im = 0 := by
    have hdense : Dense (({z₀, z₁} : Set ℝ)ᶜ) :=
      (Set.Finite.countable (by simp)).dense_compl ℝ
    have : (fun s : ℝ => (f s).im) = fun _ => 0 := by
      refine Continuous.ext_on hdense
        (Complex.continuous_im.comp (fd.continuous.comp Complex.continuous_ofReal))
        continuous_const fun s hs => ?_
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
      rw [hoff s hs.1 hs.2, Complex.ofReal_im]
    exact fun s => congrFun this s
  refine ⟨f, fun s => (f s).re, fd, fun s => ?_,
    Complex.continuous_re.comp (fd.continuous.comp Complex.continuous_ofReal), ?_, ?_⟩
  · exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (him s))).symm
  · -- growth
    set R := 2 * |z₀| + 2 * |z₁| + 1 with hR
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
      fd.continuous.continuousOn
    set K := 4 * (1 + |B| + |D|)
    refine ⟨|M| + K * Real.exp (τ * Real.sqrt d), fun t => ?_⟩
    have he : 1 ≤ Real.exp (τ * |t.im|) := Real.one_le_exp (by positivity)
    have hKe : 0 ≤ K * Real.exp (τ * Real.sqrt d) := by positivity
    rcases le_total ‖t^2‖ R with h | h
    · calc _ ≤ M := hM _ (by simpa using h)
        _ ≤ |M| * 1 := by rw [mul_one]; exact le_abs_self M
        _ ≤ |M| * Real.exp (τ * |t.im|) := by gcongr
        _ ≤ _ := by gcongr; linarith
    · set z := t^2
      set r := ‖z‖
      have a0 := abs_nonneg z₀
      have a1 := abs_nonneg z₁
      have hr1 : 1 ≤ r := by linarith
      have b0 : r / 2 ≤ ‖z - z₀‖ := by
        have := norm_sub_norm_le z z₀
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        linarith
      have b1 : r / 2 ≤ ‖z - z₁‖ := by
        have := norm_sub_norm_le z z₁
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        linarith
      have hnum : ‖z^2 + B * z + D‖ ≤ (1 + |B| + |D|) * r^2 := by
        refine (norm_add₃_le).trans ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
        have h1 : r ≤ r^2 := by nlinarith
        have h2 : 1 ≤ r^2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg B),
          mul_le_mul_of_nonneg_left h2 (abs_nonneg D)]
      have hden : (r / 2) * (r / 2) * ‖q₂ z‖ ≤ ‖c z‖ := by
        rw [e2 z, norm_mul, norm_mul]
        gcongr
      have hcz := cosqC_growth hτ hd t
      calc ‖f z‖ ≤ (1 + |B| + |D|) * r^2 * ‖q₂ z‖ := by
            simp only [hf]; rw [norm_mul]; gcongr
        _ = K * ((r / 2) * (r / 2) * ‖q₂ z‖) := by ring
        _ ≤ K * (Real.exp (τ * Real.sqrt d) * Real.exp (τ * |t.im|)) := by
            exact mul_le_mul_of_nonneg_left (hden.trans hcz) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg M) (Real.exp_pos (τ * |t.im|)).le]
  · intro s h0 h1
    simp only
    rw [hoff s h0 h1, Complex.ofReal_re]

lemma cosq_half_int (k : ℕ) : cosq ((Real.pi * (k + 1/2))^2) = 0 := by
  rw [cosq_sq]
  have : Real.pi * (k + 1/2) = k * Real.pi + Real.pi / 2 := by ring
  rw [this, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

end Nufft
