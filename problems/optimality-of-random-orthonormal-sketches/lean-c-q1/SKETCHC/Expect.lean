import SKETCHC.Gauss2

/-! Expectations for a standard Gaussian vector in `ℂ³`. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal

namespace SKETCHC

abbrev E3 := EuclideanSpace ℂ (Fin 3)
noncomputable abbrev P3 : Measure E3 := stdGaussian E3

/-- All coordinates are nonzero almost surely. -/
theorem ae_pos (i : Fin 3) : ∀ᵐ z ∂P3, 0 < ‖z i‖ ^ 2 := by
  have hu : ‖(EuclideanSpace.single i (1 : ℂ) : E3)‖ = 1 := by simp
  filter_upwards [std_inner_ne hu] with z hz
  have : z i ≠ 0 := by
    intro h; apply hz
    rw [real_inner_eq]; simp [h]
  positivity

theorem inv2 : ∫⁻ y : Fin 2 → ℂ, ENNReal.ofReal (1 / (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2))
    ∂(Measure.pi fun _ => stdGaussian ℂ) = ENNReal.ofReal (1 / 2) := by
  have hf : finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
    rw [finrank_eu]; simp
  have h := std_inv (E := EuclideanSpace ℂ (Fin 2)) (by rw [hf]; norm_num)
  have hp := std_pi (E := fun _ : Fin 2 => ℂ)
  rw [hf] at h
  change ∫⁻ x, _ ∂(stdGaussian (PiLp 2 fun _ : Fin 2 => ℂ)) = _ at h
  rw [← hp, lintegral_map (by fun_prop) (by fun_prop)] at h
  norm_num at h ⊢
  rw [← h]
  refine lintegral_congr fun y => ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem ratio0 : ∫⁻ z : E3, ENNReal.ofReal (‖z 0‖ ^ 2 / (‖z 1‖ ^ 2 + ‖z 2‖ ^ 2)) ∂P3 = 1 := by
  have hp := std_pi (E := fun _ : Fin 3 => ℂ)
  change ∫⁻ z, _ ∂(stdGaussian (PiLp 2 fun _ : Fin 3 => ℂ)) = _
  rw [← hp, lintegral_map (by fun_prop) (by fun_prop)]
  have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => stdGaussian ℂ) 0).lintegral_comp
    (f := fun x : ℂ × (Fin 2 → ℂ) => ENNReal.ofReal (‖x.1‖ ^ 2) *
      ENNReal.ofReal (1 / (‖x.2 0‖ ^ 2 + ‖x.2 1‖ ^ 2))) (by fun_prop)
  have hm := lintegral_prod_mul (μ := stdGaussian ℂ) (ν := Measure.pi fun _ : Fin 2 => stdGaussian ℂ)
    (f := fun x : ℂ => ENNReal.ofReal (‖x‖ ^ 2))
    (g := fun y : Fin 2 → ℂ => ENNReal.ofReal (1 / (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2)))
    (by fun_prop) (by fun_prop)
  rw [std_sq, inv2] at hm
  replace hs := hs.trans hm
  have : ((finrank ℝ ℂ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [Complex.finrank_real_complex, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp)]
    norm_num
  rw [this] at hs
  rw [← hs]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_one_div]
  rfl

noncomputable def a1 (z : E3) : ℝ :=
  (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) * ‖z 1‖ ^ 2 / (‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) ^ 2
noncomputable def a2 (z : E3) : ℝ :=
  (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) * ‖z 2‖ ^ 2 / (‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) ^ 2
noncomputable def w12 (z : E3) : ℝ := ‖z 1‖ ^ 2 * ‖z 2‖ ^ 2 / (‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) ^ 2

@[fun_prop] theorem a1_meas : Measurable a1 := by unfold a1; fun_prop
@[fun_prop] theorem a2_meas : Measurable a2 := by unfold a2; fun_prop
@[fun_prop] theorem w12_meas : Measurable w12 := by unfold w12; fun_prop
theorem a1_nonneg (z : E3) : 0 ≤ a1 z := by unfold a1; positivity
theorem a2_nonneg (z : E3) : 0 ≤ a2 z := by unfold a2; positivity
theorem w12_nonneg (z : E3) : 0 ≤ w12 z := by unfold w12; positivity

theorem unitary_inv (A : Matrix (Fin 3) (Fin 3) ℂ) (h : A * Aᴴ = 1) (f : E3 → ℝ≥0∞)
    (hf : Measurable f) : ∫⁻ z, f (app A z) ∂P3 = ∫⁻ z, f z ∂P3 := by
  conv_rhs => rw [P3, ← std_matrix A h]
  rw [lintegral_map hf (app A).continuous.measurable]

theorem swap_eq : ∫⁻ z, ENNReal.ofReal (a1 z) ∂P3 = ∫⁻ z, ENNReal.ofReal (a2 z) ∂P3 := by
  rw [← unitary_inv !![1, 0, 0; 0, 0, 1; 0, 1, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three])
    (fun z => ENNReal.ofReal (a1 z)) (by fun_prop)]
  refine lintegral_congr fun z => ?_
  congr 1
  have e0 : (app !![1, 0, 0; 0, 0, 1; 0, 1, 0] z) 0 = z 0 := by
    simp [app_apply, dotProduct, Fin.sum_univ_three]
  have e1 : (app !![1, 0, 0; 0, 0, 1; 0, 1, 0] z) 1 = z 2 := by
    simp [app_apply, dotProduct, Fin.sum_univ_three]
  have e2 : (app !![1, 0, 0; 0, 0, 1; 0, 1, 0] z) 2 = z 1 := by
    simp [app_apply, dotProduct, Fin.sum_univ_three]
  rw [a1, a2, e0, e1, e2]
  ring

theorem a1_a2 : ∫⁻ z, ENNReal.ofReal (a1 z) ∂P3 = 1 ∧ ∫⁻ z, ENNReal.ofReal (a2 z) ∂P3 = 1 := by
  have h : ∫⁻ z, ENNReal.ofReal (a1 z) ∂P3 + ∫⁻ z, ENNReal.ofReal (a2 z) ∂P3 = 2 := by
    rw [← lintegral_add_left (by fun_prop)]
    have : (2 : ℝ≥0∞) = ∫⁻ z : E3, (1 + ENNReal.ofReal (‖z 0‖ ^ 2 / (‖z 1‖ ^ 2 + ‖z 2‖ ^ 2))) ∂P3 := by
      rw [lintegral_add_left measurable_const, ratio0]; simp; norm_num
    refine Eq.trans ?_ this.symm
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos 1, ae_pos 2] with z h1 h2
    rw [← ENNReal.ofReal_add (a1_nonneg z) (a2_nonneg z), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    congr 1
    rw [a1, a2]; field_simp; ring
  rw [← swap_eq] at h ⊢
  have : ∫⁻ z, ENNReal.ofReal (a1 z) ∂P3 = 1 := by
    rw [← two_mul] at h
    have h2 : (2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (a1 z) ∂P3 = 2 * 1 := by rw [h, mul_one]
    exact (ENNReal.mul_right_inj two_ne_zero (by simp)).1 h2
  exact ⟨this, this⟩

/-- `E[p₁p₂/(p₁+p₂)²]`; the value (`1/6`) is not needed, only `0 < κ ≤ 1/4`. -/
noncomputable def kap : ℝ := (∫⁻ z, ENNReal.ofReal (w12 z) ∂P3).toReal

theorem kap_lint_le : ∫⁻ z, ENNReal.ofReal (w12 z) ∂P3 ≤ ENNReal.ofReal (1 / 4) := by
  calc _ ≤ ∫⁻ _z : E3, ENNReal.ofReal (1 / 4) ∂P3 := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_pos 1, ae_pos 2] with z h1 h2
        refine ENNReal.ofReal_le_ofReal ?_
        rw [w12, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg (‖z 1‖ ^ 2 - ‖z 2‖ ^ 2)]
    _ = _ := by simp

theorem kap_eq : ENNReal.ofReal kap = ∫⁻ z, ENNReal.ofReal (w12 z) ∂P3 :=
  ENNReal.ofReal_toReal (kap_lint_le.trans_lt ENNReal.ofReal_lt_top).ne

theorem kap_le : kap ≤ 1 / 4 := by
  have h := kap_lint_le
  rw [← kap_eq] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h

theorem kap_pos : 0 < kap := by
  rw [← ENNReal.ofReal_pos, kap_eq, pos_iff_ne_zero, Ne, lintegral_eq_zero_iff (by fun_prop)]
  intro h
  have : ∀ᵐ _z ∂P3, False := by
    filter_upwards [ae_pos 1, ae_pos 2, h] with z h1 h2 h3
    have : 0 < w12 z := by unfold w12; positivity
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h3
    linarith
  exact absurd (by simpa using this) (IsProbabilityMeasure.ne_zero P3)

/-- Integrated form of a pointwise bound. -/
theorem expect_le {f : E3 → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) {b l1 l2 d : ℝ}
    (hb : 0 ≤ b) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (hd : 0 ≤ d)
    (h : ∀ᵐ z ∂P3, f z + b * w12 z ≤ l1 * a1 z + l2 * a2 z + d) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂P3 ≤ ENNReal.ofReal (l1 + l2 + d - b * kap) := by
  have key : ∫⁻ z, ENNReal.ofReal (f z) ∂P3 + ENNReal.ofReal (b * kap) ≤
      ENNReal.ofReal (l1 + l2 + d) := by
    calc _ = ∫⁻ z, (ENNReal.ofReal (f z) + ENNReal.ofReal b * ENNReal.ofReal (w12 z)) ∂P3 := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), ← kap_eq,
            ENNReal.ofReal_mul hb]
      _ ≤ ∫⁻ z, ((ENNReal.ofReal l1 * ENNReal.ofReal (a1 z) +
            ENNReal.ofReal l2 * ENNReal.ofReal (a2 z)) + ENNReal.ofReal d) ∂P3 := by
          refine lintegral_mono_ae ?_
          filter_upwards [h] with z hz
          have := a1_nonneg z
          have := a2_nonneg z
          have := w12_nonneg z
          rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2,
            ← ENNReal.ofReal_add (hf0 z) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) hd]
          exact ENNReal.ofReal_le_ofReal hz
      _ = _ := by
          rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
            lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
            a1_a2.1, a1_a2.2]
          simp only [mul_one, lintegral_const, measure_univ]
          rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (by positivity) hd]
  have hk : 0 ≤ b * kap := mul_nonneg hb kap_pos.le
  rw [ENNReal.ofReal_sub _ hk]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top key

end SKETCHC
