import SKETCH.Gauss1
import SKETCH.Mat

/-! Standard Gaussian matrices, stored as `p` independent Gaussian columns. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal RealInnerProductSpace

namespace SKETCH
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem real_inner_eq (x y : EuclideanSpace 𝕜 ι) :
    ⟪x, y⟫ = RCLike.re (ofLp y ⬝ᵥ star (ofLp x)) := by
  rw [PiLp.inner_apply, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_eq_re_inner 𝕜]
  simp [RCLike.inner_apply]

/-- `x ↦ A x`. -/
noncomputable def app (A : Matrix κ ι 𝕜) : EuclideanSpace 𝕜 ι →L[ℝ] EuclideanSpace 𝕜 κ :=
  LinearMap.toContinuousLinearMap ((toEuclideanLin A).restrictScalars ℝ)

theorem app_apply (A : Matrix κ ι 𝕜) (x : EuclideanSpace 𝕜 ι) : app A x = toLp 2 (A *ᵥ ofLp x) := rfl

theorem inner_app (A : Matrix κ ι 𝕜) (x : EuclideanSpace 𝕜 ι) (t : EuclideanSpace 𝕜 κ) :
    ⟪app A x, t⟫ = ⟪x, app Aᴴ t⟫ := by
  rw [real_inner_eq, real_inner_eq, app_apply, app_apply]
  congr 1
  simp only [star_mulVec]
  rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]

theorem app_app {ρ : Type} [Fintype ρ] [DecidableEq ρ] (A : Matrix κ ι 𝕜) (B : Matrix ι ρ 𝕜)
    (x : EuclideanSpace 𝕜 ρ) : app A (app B x) = app (A * B) x := by
  simp [app_apply, mulVec_mulVec]

theorem app_one (x : EuclideanSpace 𝕜 ι) : app (1 : Matrix ι ι 𝕜) x = x := by simp [app_apply]

theorem std_matrix (A : Matrix κ ι 𝕜) (h : A * Aᴴ = 1) :
    (stdGaussian (EuclideanSpace 𝕜 ι)).map (app A) = stdGaussian (EuclideanSpace 𝕜 κ) := by
  refine std_map_coiso (app A) (app Aᴴ) (inner_app A) fun t => ?_
  have : ‖app Aᴴ t‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_app, app_app, h, app_one, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- Law of `p` independent Gaussian columns. -/
noncomputable def gam (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (p : ℕ) :
    Measure (Fin p → EuclideanSpace 𝕜 ι) := Measure.pi fun _ => stdGaussian (EuclideanSpace 𝕜 ι)

instance (p : ℕ) : IsProbabilityMeasure (gam 𝕜 ι p) := by unfold gam; infer_instance

/-- The matrix with the given columns. -/
def col {p : ℕ} (h : Fin p → EuclideanSpace 𝕜 ι) : Matrix ι (Fin p) 𝕜 := Matrix.of fun i j => h j i

@[fun_prop]
theorem col_meas {p : ℕ} : Measurable (col : (Fin p → EuclideanSpace 𝕜 ι) → Matrix ι (Fin p) 𝕜) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [col, of_apply]
  fun_prop

theorem finrank_eu : finrank ℝ (EuclideanSpace 𝕜 ι) = Fintype.card ι * finrank ℝ 𝕜 := by
  rw [← finrank_mul_finrank ℝ 𝕜 (EuclideanSpace 𝕜 ι), finrank_euclideanSpace, mul_comm]

theorem gam_unitary {p : ℕ} (A : Matrix ι ι 𝕜) (h : A * Aᴴ = 1) :
    MeasurePreserving (fun h : Fin p → EuclideanSpace 𝕜 ι => fun j => app A (h j))
      (gam 𝕜 ι p) (gam 𝕜 ι p) :=
  measurePreserving_pi _ _ fun _ => ⟨(app A).continuous.measurable, std_matrix A h⟩

theorem col_app {p : ℕ} (A : Matrix κ ι 𝕜) (h : Fin p → EuclideanSpace 𝕜 ι) :
    col (fun j => app A (h j)) = A * col h := by
  ext i j; simp [col, app_apply, mul_apply, mulVec, dotProduct]

/-- `|∑ x_j w_j|²` has mean `d ‖w‖²`. -/
theorem std_functional (w : κ → 𝕜) :
    ∫⁻ x, ENNReal.ofReal (‖∑ j, x j * w j‖ ^ 2) ∂(stdGaussian (EuclideanSpace 𝕜 κ)) =
      finrank ℝ 𝕜 * ENNReal.ofReal (∑ j, ‖w j‖ ^ 2) := by
  set s := ∑ j, ‖w j‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  rcases hs0.eq_or_lt with h0 | hpos
  · have : ∀ j, w j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖w j‖)).1 (hs ▸ h0.symm) j
        (Finset.mem_univ j)
      simpa using this
    simp [this, ← h0]
  · let A : Matrix (Fin 1) κ 𝕜 := Matrix.of fun _ j => ((√s)⁻¹ : ℝ) * w j
    have hA : A * Aᴴ = 1 := by
      ext a b
      have : ∑ j, (((√s)⁻¹ : ℝ) * w j : 𝕜) * star (((√s)⁻¹ : ℝ) * w j : 𝕜) = 1 := by
        have : ∀ j, (((√s)⁻¹ : ℝ) * w j : 𝕜) * star (((√s)⁻¹ : ℝ) * w j : 𝕜) =
            ((s⁻¹ * ‖w j‖ ^ 2 : ℝ) : 𝕜) := fun j => by
          rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs,
            inv_pow, Real.sq_sqrt hs0]
        simp_rw [this]
        rw [← RCLike.ofReal_sum, ← Finset.mul_sum, ← hs, inv_mul_cancel₀ hpos.ne', RCLike.ofReal_one]
      rw [Subsingleton.elim a b, one_apply_eq, mul_apply]
      exact this
    have h1 := std_sq (E := EuclideanSpace 𝕜 (Fin 1))
    rw [← std_matrix A hA, lintegral_map (by fun_prop) (app A).continuous.measurable,
      finrank_eu] at h1
    have h2 : ∀ x : EuclideanSpace 𝕜 κ, ENNReal.ofReal (‖∑ j, x j * w j‖ ^ 2) =
        ENNReal.ofReal s * ENNReal.ofReal (‖app A x‖ ^ 2) := by
      intro x
      rw [← ENNReal.ofReal_mul hs0]
      congr 1
      have : ∑ j, A 0 j * x j = ((√s)⁻¹ : ℝ) * ∑ j, x j * w j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; simp only [A, of_apply]; ring
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, app_apply]
      change _ = s * ‖∑ j, A 0 j * x j‖ ^ 2
      rw [this, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs, inv_pow, Real.sq_sqrt hs0]
      field_simp
    simp_rw [h2]
    rw [lintegral_const_mul _ (by fun_prop), h1]
    simp [mul_comm]

/-- `E ‖T W‖² = |ι| d ‖W‖²` for a Gaussian matrix `T`. -/
theorem gam_mul {p : ℕ} (W : Matrix (Fin p) κ 𝕜) :
    ∫⁻ t, ENNReal.ofReal (frobSq (col t * W)) ∂(gam 𝕜 ι p) =
      ENNReal.ofReal (Fintype.card ι * finrank ℝ 𝕜 * frobSq W) := by
  have hrow : ∀ i : ι, MeasurePreserving
      (fun t : Fin p → EuclideanSpace 𝕜 ι => (toLp 2 (fun j => t j i) : EuclideanSpace 𝕜 (Fin p)))
      (gam 𝕜 ι p) (stdGaussian (EuclideanSpace 𝕜 (Fin p))) := by
    intro i
    have h1 : MeasurePreserving (fun x : EuclideanSpace 𝕜 ι => x i)
        (stdGaussian (EuclideanSpace 𝕜 ι)) (stdGaussian 𝕜) := by
      refine ⟨by fun_prop, ?_⟩
      refine std_map_coiso ((EuclideanSpace.proj (𝕜 := 𝕜) i).restrictScalars ℝ)
        (fun c => EuclideanSpace.single i c) (fun x t => ?_) (fun t => by simp)
      rw [real_inner_eq]
      simp [real_inner_eq_re_inner 𝕜, RCLike.inner_apply]
    have h2 := measurePreserving_pi (fun _ : Fin p => stdGaussian (EuclideanSpace 𝕜 ι))
      (fun _ => stdGaussian 𝕜) (fun _ => h1)
    exact (MeasurePreserving.mk (by fun_prop) (std_pi (E := fun _ : Fin p => 𝕜))).comp h2
  simp only [frobSq]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  have hm : ∀ i k, Measurable fun t : Fin p → EuclideanSpace 𝕜 ι =>
      ENNReal.ofReal (‖(col t * W) i k‖ ^ 2) := fun i k => by
    simp only [mul_apply, col, of_apply]; fun_prop
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun k _ => hm i k]
  simp_rw [lintegral_finsetSum _ fun k _ => hm _ k]
  have : ∀ i k, ∫⁻ t, ENNReal.ofReal (‖(col t * W) i k‖ ^ 2) ∂(gam 𝕜 ι p) =
      finrank ℝ 𝕜 * ENNReal.ofReal (∑ j, ‖W j k‖ ^ 2) := by
    intro i k
    rw [← std_functional]
    exact (hrow i).lintegral_comp (f := fun x : EuclideanSpace 𝕜 (Fin p) =>
      ENNReal.ofReal (‖∑ j, x j * W j k‖ ^ 2)) (by fun_prop)
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
    fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _, Finset.sum_comm, nsmul_eq_mul, mul_assoc,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  simp

end SKETCH
