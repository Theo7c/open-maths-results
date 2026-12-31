import SketchReal.Comb

/-! Deterministic estimates shared by the two near cases, and the passage from a pointwise gain to a
gain in the mean. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix Filter Topology
open scoped ENNReal ComplexOrder RealInnerProductSpace

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {n q m p l : ℕ}

/-- An orthogonal projection does not increase norms. -/
theorem proj_le {P : Matrix ι ι 𝕜} (h1 : Pᴴ = P) (h2 : P * P = P) (x : EuclideanSpace 𝕜 ι) :
    ‖app P x‖ ≤ ‖x‖ := by
  have h3 : ‖app P x‖ ^ 2 = ⟪x, app P x⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_app, app_app, h1, h2]
  have h4 := real_inner_le_norm x (app P x)
  rw [← h3] at h4
  rcases (norm_nonneg (app P x)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

theorem one_sub_prj_star (E : Matrix ι κ 𝕜) : (1 - prj E)ᴴ = 1 - prj E := by
  rw [conjTranspose_sub, conjTranspose_one, prj_star]

theorem one_sub_prj_sq (E : Matrix ι κ 𝕜) : (1 - prj E) * (1 - prj E) = 1 - prj E := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, prj_sq]; simp

theorem prj_mul_self {E : Matrix ι κ 𝕜} (h : IsUnit (Eᴴ * E).det) : prj E * E = E := by
  rw [prj, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.mul_one]

theorem app_sub_mat (A B : Matrix κ ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    app (A - B) x = app A x - app B x := by
  simp [app_apply, sub_mulVec]

/-- `tr((A* A)⁻¹)`. -/
noncomputable def kap1 (A : Matrix ι κ 𝕜) : ℝ := RCLike.re ((Aᴴ * A)⁻¹).trace

theorem kap1_nonneg (A : Matrix ι κ 𝕜) : 0 ≤ kap1 A := trace_psd (inv_psd A)

theorem kap1_meas : Measurable (kap1 : Matrix ι κ 𝕜 → ℝ) :=
  RCLike.measurable_re.comp (meas_trace (meas_inv (meas_mul (meas_star measurable_id) measurable_id)))

/-- The projection onto the range of `E`, estimated by `E* x`. -/
theorem prj_app_sq (E : Matrix ι κ 𝕜) (x : EuclideanSpace 𝕜 ι) :
    ‖app (prj E) x‖ ^ 2 ≤ kap1 E * ‖app Eᴴ x‖ ^ 2 := by
  have h1 : ‖app (prj E) x‖ ^ 2 = ⟪app Eᴴ x, app (Eᴴ * E)⁻¹ (app Eᴴ x)⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_app, app_app, prj_star, prj_sq, inner_app,
      conjTranspose_conjTranspose, app_app, app_app, prj]
  rw [h1]
  exact quad_le_trace (inv_psd E) _

theorem kap1_mono {A : Matrix ι κ 𝕜} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {B : Matrix ρ κ 𝕜}
    (hA : IsUnit (Aᴴ * A).det) (hB : IsUnit (Bᴴ * B).det) (h : (Aᴴ * A - Bᴴ * B).PosSemidef) :
    kap1 A ≤ kap1 B :=
  trace_mono (inv_anti (gram_psd A) (gram_psd B) hA hB h)

/-- From a pointwise gain to a gain in the mean. -/
theorem gain_int {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {e s x : X → ℝ} {B K c : ℝ} (hs : Measurable s) (hs0 : ∀ᵐ t ∂μ, 0 ≤ s t)
    (hB : 0 ≤ B) (hsB : ∫⁻ t, ENNReal.ofReal (s t) ∂μ ≤ ENNReal.ofReal B) (hx : Integrable x μ)
    (hK : K ≤ ∫ t, x t ∂μ) (hc : 0 ≤ c) (he0 : ∀ t, 0 ≤ e t)
    (he : ∀ᵐ t ∂μ, e t ≤ s t - c * x t) :
    ∫⁻ t, ENNReal.ofReal (e t) ∂μ ≤ ENNReal.ofReal (B - c * K) := by
  have h1 : Integrable s μ := by
    refine ⟨hs.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hs0]
    exact hsB.trans_lt ENNReal.ofReal_lt_top
  have h2 : ∫ t, s t ∂μ ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae hs0 hs.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB hsB
  have h3 : Integrable (fun t => s t - c * x t) μ := h1.sub (hx.const_mul c)
  calc _ ≤ ∫⁻ t, ENNReal.ofReal (s t - c * x t) ∂μ :=
        lintegral_mono_ae (he.mono fun t ht => ENNReal.ofReal_le_ofReal ht)
    _ = ENNReal.ofReal (∫ t, (s t - c * x t) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal h3 (he.mono fun t ht => (he0 t).trans ht)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_sub h1 (hx.const_mul c), integral_const_mul]
        linarith [mul_le_mul_of_nonneg_left hK hc]

/-- The part of the residual that lies in `ker Ω*` and in the range of `H`. -/
noncomputable def pF (J : Matrix (Fin n) κ 𝕜) (Ω : Matrix (Fin n) (Fin l) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 := J * (1 - prj (Jᴴ * Ω)) * Jᴴ

section
variable {J : Matrix (Fin n) κ 𝕜} (hJ : Jᴴ * J = 1) (Ω : Matrix (Fin n) (Fin l) 𝕜)

theorem pF_star : (pF J Ω)ᴴ = pF J Ω := by
  rw [pF, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, one_sub_prj_star,
    Matrix.mul_assoc]

include hJ

theorem pF_sq : pF J Ω * pF J Ω = pF J Ω := by
  calc _ = J * ((1 - prj (Jᴴ * Ω)) * (Jᴴ * J) * (1 - prj (Jᴴ * Ω))) * Jᴴ := by
        simp only [pF, Matrix.mul_assoc]
    _ = _ := by rw [hJ, Matrix.mul_one, one_sub_prj_sq, pF]

omit hJ in
theorem pF_mul (hA : IsUnit ((Jᴴ * Ω)ᴴ * (Jᴴ * Ω)).det) : pF J Ω * Ω = 0 := by
  rw [pF, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_mul, prj_mul_self hA, Matrix.one_mul,
    sub_self, Matrix.mul_zero]

theorem pF_app_le (x : EuclideanSpace 𝕜 (Fin n)) : ‖app (pF J Ω) x‖ ≤ ‖app Jᴴ x‖ := by
  have h1 : ‖app (pF J Ω) x‖ ^ 2 = ‖app (1 - prj (Jᴴ * Ω)) (app Jᴴ x)‖ ^ 2 := by
    rw [pF, ← app_app, ← app_app]
    rw [← real_inner_self_eq_norm_sq, inner_app J, app_app Jᴴ J, hJ, app_one,
      real_inner_self_eq_norm_sq]
  rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h1
  rw [h1]
  exact proj_le (one_sub_prj_star _) (one_sub_prj_sq _) _
end

/-- `H` dominates small multiples of the projection onto its range. -/
theorem low_quad_ge {J : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜} (hJ : Jᴴ * J = 1)
    {w : Fin q ⊕ Fin m → ℝ} {d : ℝ} (hd : ∀ i, d ≤ w i) (x : EuclideanSpace 𝕜 (Fin n)) :
    d * ‖app Jᴴ x‖ ^ 2 ≤ ⟪x, app (J * dg 𝕜 w * Jᴴ) x⟫ := by
  rw [low_quad hJ, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

theorem quad_sub {A B : Matrix ι ι 𝕜} (x : EuclideanSpace 𝕜 ι) :
    ⟪x, app (A - B) x⟫ = ⟪x, app A x⟫ - ⟪x, app B x⟫ := by rw [app_sub_mat, inner_sub_right]

theorem quad_smul {A : Matrix ι ι 𝕜} (a : ℝ) (x : EuclideanSpace 𝕜 ι) :
    ⟪x, app ((a : 𝕜) • A) x⟫ = a * ⟪x, app A x⟫ := by
  have : app ((a : 𝕜) • A) x = a • app A x := by
    ext i; simp [app_apply, smul_mulVec, RCLike.real_smul_eq_coe_mul]
  rw [this, real_inner_smul_right]

/-- The error of `N + t G`, compared with a part `R'` of the residual. -/
theorem err_split {H R' G : Matrix (Fin n) (Fin n) 𝕜} {Ω : Matrix (Fin n) (Fin l) 𝕜}
    (hH : H.PosSemidef) (hK : IsUnit (Ωᴴ * (H * Ω)).det) {t : ℝ} (ht : 0 ≤ t) (hR : R'ᴴ = R')
    (hRΩ : R' * Ω = 0) (hle : ∀ x : EuclideanSpace 𝕜 (Fin n), t * ⟪x, app R' x⟫ ≤ ⟪x, app H x⟫) :
    nuclearNorm (H - (nys Ω (H * Ω) + (t : 𝕜) • G)) ≤
      RCLike.re (res H Ω).trace - t * (RCLike.re R'.trace - nuclearNorm (R' - G)) := by
  have h1 : ((t : 𝕜) • R')ᴴ = (t : 𝕜) • R' := by
    rw [conjTranspose_smul, hR, RCLike.star_def, RCLike.conj_ofReal]
  have h2 : (H - (t : 𝕜) • R').PosSemidef := by
    refine psd_of_quad (by rw [conjTranspose_sub, h1, hH.isHermitian.eq]) fun x => ?_
    rw [quad_sub, quad_smul]; linarith [hle x]
  have h3 := res_ge hH hK h1 (by rw [Matrix.smul_mul, hRΩ, smul_zero]) h2
  have e : H - (nys Ω (H * Ω) + (t : 𝕜) • G) =
      (res H Ω - (t : 𝕜) • R') + (t : 𝕜) • (R' - G) := by
    rw [res, smul_sub]; abel
  rw [e]
  refine (nuc_add_le _ _).trans ((add_le_add (nuc_psd_le h3) (nuc_smul_le _ _)).trans ?_)
  rw [trace_sub, trace_smul, smul_eq_mul, map_sub, RCLike.re_ofReal_mul, abs_of_nonneg ht]
  linarith

/-- Lower bound for `ν` in terms of quantities that do not depend on the eigenvalues. -/
noncomputable def lowNu (m : ℕ) (Ω : Matrix (Fin n) (Fin l) 𝕜) (k : ℝ) : ℝ :=
  min 1 ((2 * m * (frobSq Ω * k))⁻¹)

theorem lowNu_nonneg (Ω : Matrix (Fin n) (Fin l) 𝕜) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ lowNu m Ω k :=
  le_min zero_le_one (inv_nonneg.2 (by have := frobSq_nonneg Ω; positivity))

theorem lowNu_le (Ω : Matrix (Fin n) (Fin l) 𝕜) (k : ℝ) : lowNu m Ω k ≤ 1 := min_le_left _ _

theorem nu_low (hm : 0 < m) (hl : 0 < l) {J : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜} (hJ : Jᴴ * J = 1)
    {w : Fin q ⊕ Fin m → ℝ} (hw : ∀ i, 0 < w i) {T : ℝ} (hT : 0 < T)
    (hd : ∀ i, T / (2 * m) ≤ w i) {Ω : Matrix (Fin n) (Fin l) 𝕜}
    (hA : IsUnit ((Jᴴ * Ω)ᴴ * (Jᴴ * Ω)).det) :
    T * lowNu m Ω (kap1 (Jᴴ * Ω)) ≤ nu Ω (J * dg 𝕜 w * Jᴴ * Ω) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : IsUnit (Ωᴴ * (J * dg 𝕜 w * Jᴴ * Ω)).det := by
    rw [low_K hJ]; exact dg_gram hw hA
  let v : Fin l → 𝕜 := Pi.single ⟨0, hl⟩ 1
  have hx : app Ω (toLp 2 v) ≠ 0 := by
    intro h
    have h1 : app (Jᴴ * Ω) (toLp 2 v) = 0 := by rw [← app_app, h, map_zero]
    rw [app_apply] at h1
    have h2 := (gram_unit_iff _).1 hA v (congrArg ofLp h1)
    have h3 := congrFun h2 ⟨0, hl⟩
    simp [v] at h3
  have hle : (Ωᴴ * (J * dg 𝕜 w * Jᴴ * Ω) - ((T / (2 * m) : ℝ) : 𝕜) • ((Jᴴ * Ω)ᴴ * (Jᴴ * Ω))).PosSemidef := by
    have e : Ωᴴ * (J * dg 𝕜 w * Jᴴ * Ω) - ((T / (2 * m) : ℝ) : 𝕜) • ((Jᴴ * Ω)ᴴ * (Jᴴ * Ω)) =
        (Jᴴ * Ω)ᴴ * dg 𝕜 (fun i => w i - T / (2 * m)) * (Jᴴ * Ω) := by
      have h1 : dg 𝕜 (fun i => w i - T / (2 * m)) = dg 𝕜 w - ((T / (2 * m) : ℝ) : 𝕜) • 1 := by
        ext i j
        by_cases h : i = j
        · subst h; simp [dg]
        · simp [dg, h]
      rw [low_K hJ, h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.mul_assoc]
    rw [e]
    exact (dg_psd fun i => sub_nonneg.2 (hd i)).conjTranspose_mul_mul_same _
  have h1 := nu_ge (low_psd (J := J) hw) hK (Jᴴ * Ω) hA (d := T / (2 * m)) (by positivity) hle _ hx
  refine le_trans ?_ h1
  calc T * lowNu m Ω (kap1 (Jᴴ * Ω)) ≤ T * (2 * m * (frobSq Ω * kap1 (Jᴴ * Ω)))⁻¹ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hT.le
    _ = _ := by rw [mul_inv, kap1, div_eq_mul_inv, mul_assoc]

theorem lowNu_meas {X : Type*} [MeasurableSpace X] {f : X → Matrix (Fin n) (Fin l) 𝕜} {k : X → ℝ}
    (hf : Measurable f) (hk : Measurable k) : Measurable fun x => lowNu m (f x) (k x) :=
  measurable_const.min (((meas_frob hf).mul hk).const_mul _).inv

end SketchReal
