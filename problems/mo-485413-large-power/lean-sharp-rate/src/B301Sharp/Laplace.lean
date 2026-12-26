/- Part 2: from the Laplace transform `(1+2s)^{-5/2}` to `E (Y/(1+Y))²`. -/
import B301Sharp.OneDim

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace B301Sharp

noncomputable section

/-! ### From a Laplace transform to the expectation -/

/-- `(y/(1+y))² = 1 - ∫₀^∞ (2-s) e^{-s(1+y)} ds`. -/
theorem ratio_eq {y : ℝ} (hy : 0 ≤ y) :
    ∫ s in Ioi (0 : ℝ), (2 - s) * Real.exp (-s) * Real.exp (-(s * y))
      = 1 - (y / (1 + y)) ^ 2 := by
  have hp : (0 : ℝ) < 1 + y := by linarith
  have a1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hp
  have a2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hp
  have b1 : ∫ s in Ioi (0 : ℝ), Real.exp (-((1 + y) * s)) = 1 / (1 + y) := by
    simpa using a1
  have b2 : ∫ s in Ioi (0 : ℝ), s * Real.exp (-((1 + y) * s)) = (1 / (1 + y)) ^ 2 := by
    have e : (2 : ℝ) - 1 = 1 := by norm_num
    simpa [e, Real.Gamma_two] using a2
  have c1 : IntegrableOn (fun s : ℝ => Real.exp (-((1 + y) * s))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [b1]; positivity)
  have c2 : IntegrableOn (fun s : ℝ => s * Real.exp (-((1 + y) * s))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [b2]; positivity)
  have e : ∀ s : ℝ, (2 - s) * Real.exp (-s) * Real.exp (-(s * y))
      = 2 * Real.exp (-((1 + y) * s)) - s * Real.exp (-((1 + y) * s)) := by
    intro s
    rw [mul_assoc, ← Real.exp_add, show -s + -(s * y) = -((1 + y) * s) by ring]
    ring
  simp_rw [e]
  rw [integral_sub (c1.const_mul 2) c2, integral_const_mul, b1, b2]
  field_simp
  ring

/-- Any nonnegative variable `Y` with `E e^{-sY} = (1+2s)^{-5/2}` satisfies
`E (Y/(1+Y))² = 3/2 - (4/3) √(πe/2) erfc(1/√2)`. This is the interface for later use: it applies
to a chi-squared variable however it arises. -/
theorem integral_ratio_of_laplace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hm : Measurable Y) (h0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hL : ∀ s, 0 ≤ s → ∫ ω, Real.exp (-(s * Y ω)) ∂μ = (√(1 + 2 * s))⁻¹ ^ 5) :
    ∫ ω, (Y ω / (1 + Y ω)) ^ 2 ∂μ
      = 3 / 2 - 4 / 3 * (√(Real.pi * Real.exp 1 / 2) * erfc (1 / √2)) := by
  have hF : Integrable (Function.uncurry fun (ω : Ω) (s : ℝ) =>
      (2 - s) * Real.exp (-s) * Real.exp (-(s * Y ω))) (μ.prod (volume.restrict (Ioi 0))) := by
    have hdom : Integrable (fun p : Ω × ℝ => (2 + p.2) * Real.exp (-p.2))
        (μ.prod (volume.restrict (Ioi 0))) := by
      have h := (integrable_const (1 : ℝ) (μ := μ)).mul_prod integrableOn_dom
      simpa using h
    refine hdom.mono' (by unfold Function.uncurry; fun_prop) ?_
    have hs : ∀ᵐ p ∂(μ.prod (volume.restrict (Ioi (0 : ℝ)))), (0 : ℝ) < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    have hy : ∀ᵐ p ∂(μ.prod (volume.restrict (Ioi (0 : ℝ)))), 0 ≤ Y p.1 :=
      Measure.quasiMeasurePreserving_fst.ae h0
    filter_upwards [hs, hy] with p hs hy
    simp only [Function.uncurry]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    have h1 : Real.exp (-(p.2 * Y p.1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hy))
    have h2 : |2 - p.2| ≤ 2 + p.2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |2 - p.2| * Real.exp (-p.2) * Real.exp (-(p.2 * Y p.1))
        ≤ |2 - p.2| * Real.exp (-p.2) * 1 := by gcongr
      _ ≤ (2 + p.2) * Real.exp (-p.2) := by rw [mul_one]; gcongr
  have hswap := integral_integral_swap hF
  have hl : ∫ ω, (∫ s in Ioi (0 : ℝ), (2 - s) * Real.exp (-s) * Real.exp (-(s * Y ω))) ∂μ
      = ∫ ω, (1 - (Y ω / (1 + Y ω)) ^ 2) ∂μ :=
    integral_congr_ae (h0.mono fun ω hω => ratio_eq hω)
  have hr : ∫ s in Ioi (0 : ℝ), ∫ ω, (2 - s) * Real.exp (-s) * Real.exp (-(s * Y ω)) ∂μ
      = 4 / 3 * J - 1 / 2 := by
    rw [← integral_main]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    try simp only
    rw [integral_const_mul, hL s (le_of_lt hs)]
    rfl
  have hi : Integrable (fun ω => (Y ω / (1 + Y ω)) ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      ((hm.div (hm.const_add 1)).pow_const 2).aestronglyMeasurable (h0.mono fun ω hω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  rw [hl, hr, integral_sub (integrable_const _) hi] at hswap
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hswap
  rw [erfc_eq_J]
  linarith

end

end B301Sharp
