/- For E4, pure measure theory. If `∫ e^{isθ} dν → 0` along the naturals, then `sθ` is asymptotically
uniform mod `2π`, and events that asymptotically say "`cos sθ < 0`" have half the mass of `ν`. -/
import Mathlib

open MeasureTheory Set Filter Topology AddCircle

namespace B301Angle

local instance instTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

lemma fourier_coe_two_pi (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle (2 * Real.pi)) = Complex.exp (((k : ℝ) * x : ℝ) * Complex.I) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {θ : Ω → ℝ}

lemma integrable_comp_circle (hθ : Measurable θ) (f : C(AddCircle (2 * Real.pi), ℂ)) (s : ℕ) :
    Integrable (fun v => f (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi))) ν := by
  have h1 : Continuous fun x : ℝ => f (x : AddCircle (2 * Real.pi)) :=
    f.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have h2 : Measurable fun v => f (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi)) :=
    h1.measurable.comp (hθ.const_mul (s : ℝ))
  exact Integrable.of_bound h2.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun v => f.norm_coe_le_norm _)

/-- Every harmonic: the k-th one is the hypothesis along the naturals `k s`. -/
lemma weyl_harmonic (h : Tendsto (fun s : ℕ => ∫ v, Complex.exp (((s : ℝ) * θ v : ℝ) * Complex.I) ∂ν)
    atTop (𝓝 0)) (k : ℤ) :
    Tendsto (fun s : ℕ => ∫ v, fourier k (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi)) ∂ν) atTop
      (𝓝 ((ν.real univ : ℂ) * ∫ x, fourier k x ∂(haarAddCircle (T := 2 * Real.pi)))) := by
  have hzero : ∀ k : ℤ, k ≠ 0 →
      ∫ x, fourier k x ∂(haarAddCircle (T := 2 * Real.pi)) = 0 := fun k hk =>
    integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hk Real.two_pi_pos)
  have hpos : ∀ k : ℕ, k ≠ 0 → Tendsto (fun s : ℕ => ∫ v,
      fourier (k : ℤ) (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi)) ∂ν) atTop (𝓝 0) := by
    intro k hk
    have hk' : Tendsto (fun s : ℕ => k * s) atTop atTop :=
      tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero hk)) tendsto_id
    refine (h.comp hk').congr fun s => ?_
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [fourier_coe_two_pi]
    congr 2
    push_cast
    ring
  rcases eq_or_ne k 0 with rfl | hk
  · have h1 : ∀ x : AddCircle (2 * Real.pi), fourier 0 x = 1 := fun x => fourier_zero
    simp only [h1, integral_const, probReal_univ, one_smul, mul_one, Complex.real_smul]
    exact tendsto_const_nhds
  · rw [hzero k hk, mul_zero]
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact hpos m (by simpa using hk)
    · have h2 := (Complex.continuous_conj.tendsto 0).comp (hpos m (by simpa using hk))
      rw [map_zero] at h2
      refine h2.congr fun s => ?_
      rw [Function.comp_apply, ← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun v => fourier_neg.symm)

/-- **Equidistribution** of `sθ` mod `2π` under `ν`, tested on continuous functions. -/
theorem weyl (hθ : Measurable θ)
    (h : Tendsto (fun s : ℕ => ∫ v, Complex.exp (((s : ℝ) * θ v : ℝ) * Complex.I) ∂ν) atTop (𝓝 0))
    (f : C(AddCircle (2 * Real.pi), ℂ)) :
    Tendsto (fun s : ℕ => ∫ v, f (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi)) ∂ν) atTop
      (𝓝 ((ν.real univ : ℂ) * ∫ x, f x ∂(haarAddCircle (T := 2 * Real.pi)))) := by
  have hint : ∀ g : C(AddCircle (2 * Real.pi), ℂ),
      Integrable (fun x => g x) (haarAddCircle (T := 2 * Real.pi)) := fun g =>
    Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun x => g.norm_coe_le_norm x)
  let S : Submodule ℂ C(AddCircle (2 * Real.pi), ℂ) :=
    { carrier := {f | Tendsto (fun s : ℕ => ∫ v, f (((s : ℝ) * θ v : ℝ) :
          AddCircle (2 * Real.pi)) ∂ν) atTop
          (𝓝 ((ν.real univ : ℂ) * ∫ x, f x ∂(haarAddCircle (T := 2 * Real.pi))))}
      zero_mem' := by simp
      add_mem' := by
        intro f g hf hg
        have hf' : Tendsto (fun s : ℕ => ∫ v, f (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi)) ∂ν) atTop
          (𝓝 ((ν.real univ : ℂ) * ∫ x, f x ∂(haarAddCircle (T := 2 * Real.pi)))) := hf
        have hg' : Tendsto (fun s : ℕ => ∫ v, g (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi)) ∂ν) atTop
          (𝓝 ((ν.real univ : ℂ) * ∫ x, g x ∂(haarAddCircle (T := 2 * Real.pi)))) := hg
        have h1 := hf'.add hg'
        rw [← mul_add, ← integral_add (hint f) (hint g)] at h1
        refine h1.congr fun s => ?_
        rw [← integral_add (integrable_comp_circle hθ f s) (integrable_comp_circle hθ g s)]
        rfl
      smul_mem' := by
        intro c f hf
        have hf' : Tendsto (fun s : ℕ => ∫ v, f (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi)) ∂ν) atTop
          (𝓝 ((ν.real univ : ℂ) * ∫ x, f x ∂(haarAddCircle (T := 2 * Real.pi)))) := hf
        have h1 := hf'.const_mul c
        rw [mul_left_comm, ← integral_const_mul] at h1
        refine h1.congr fun s => ?_
        rw [← integral_const_mul]
        rfl }
  have hspan : Submodule.span ℂ (range (@fourier (2 * Real.pi))) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact weyl_harmonic h k
  have hcl : f ∈ closure (S : Set C(AddCircle (2 * Real.pi), ℂ)) := by
    have h1 : f ∈ (Submodule.span ℂ (range (@fourier (2 * Real.pi)))).topologicalClosure := by
      rw [span_fourier_closure_eq_top]
      exact Submodule.mem_top
    exact closure_mono hspan h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K := ν.real univ with hK
  have hK0 : 0 ≤ K := measureReal_nonneg
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hcl (ε / (3 * (K + 1))) (by positivity)
  have hg' : Tendsto (fun s : ℕ => ∫ v, g (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi)) ∂ν) atTop
          (𝓝 ((K : ℂ) * ∫ x, g x ∂(haarAddCircle (T := 2 * Real.pi)))) := hg
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg' (ε / 3) (by positivity)
  refine ⟨N, fun s hs => ?_⟩
  have hd : ∀ x, ‖f x - g x‖ ≤ ε / (3 * (K + 1)) := fun x => by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist x).trans hfg.le
  have hsmall : ε / (3 * (K + 1)) * K ≤ ε / 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e1 : dist (∫ v, f (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi)) ∂ν)
      (∫ v, g (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi)) ∂ν) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (integrable_comp_circle hθ f s)
      (integrable_comp_circle hθ g s)]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun v => hd _)).trans hsmall
  have e2 : dist ((K : ℂ) * ∫ x, g x ∂(haarAddCircle (T := 2 * Real.pi)))
      ((K : ℂ) * ∫ x, f x ∂(haarAddCircle (T := 2 * Real.pi))) ≤ ε / 3 := by
    rw [dist_comm, dist_eq_norm, ← mul_sub, ← integral_sub (hint f) (hint g), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hK0, mul_comm]
    refine (mul_le_mul_of_nonneg_right ?_ hK0).trans hsmall
    have h1 := norm_integral_le_of_norm_le_const (μ := haarAddCircle (T := 2 * Real.pi))
      (Eventually.of_forall fun x => hd x)
    rwa [probReal_univ, mul_one] at h1
  have e3 := hN s hs
  have e4 := dist_triangle4 (∫ v, f (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi)) ∂ν)
    (∫ v, g (((s : ℝ) * θ v : ℝ) : AddCircle (2 * Real.pi)) ∂ν)
    ((K : ℂ) * ∫ x, g x ∂(haarAddCircle (T := 2 * Real.pi)))
    ((K : ℂ) * ∫ x, f x ∂(haarAddCircle (T := 2 * Real.pi)))
  linarith

/-- The mean of `g (cos x)` over a period. -/
noncomputable def meanCos (g : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), g (Real.cos x)

/-- Equidistribution tested on functions of the cosine. -/
theorem weyl_cos (hθ : Measurable θ)
    (h : Tendsto (fun s : ℕ => ∫ v, Complex.exp (((s : ℝ) * θ v : ℝ) * Complex.I) ∂ν) atTop (𝓝 0))
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun s : ℕ => ∫ v, g (Real.cos ((s : ℝ) * θ v)) ∂ν) atTop
      (𝓝 (ν.real univ * meanCos g)) := by
  let f : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun x => ((g (fourier 1 x).re : ℝ) : ℂ), Complex.continuous_ofReal.comp
      (hg.comp (Complex.continuous_re.comp (fourier 1).continuous))⟩
  have hf : ∀ x : ℝ, f (x : AddCircle (2 * Real.pi)) = ((g (Real.cos x) : ℝ) : ℂ) := by
    intro x
    change ((g (fourier 1 (x : AddCircle (2 * Real.pi))).re : ℝ) : ℂ) = _
    rw [fourier_coe_two_pi, Int.cast_one, one_mul, Complex.exp_ofReal_mul_I_re]
  have hmean : ∫ x, f x ∂(haarAddCircle (T := 2 * Real.pi)) = ((meanCos g : ℝ) : ℂ) := by
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0,
      zero_add]
    simp only [hf]
    rw [intervalIntegral.integral_ofReal, Complex.real_smul, meanCos, Complex.ofReal_mul]
  have h1 := weyl hθ h f
  rw [hmean, ← Complex.ofReal_mul] at h1
  simp only [hf, integral_complex_ofReal] at h1
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  simpa only [Function.comp_def, Complex.ofReal_re] using h2

end B301Angle

#print axioms B301Angle.weyl_cos
