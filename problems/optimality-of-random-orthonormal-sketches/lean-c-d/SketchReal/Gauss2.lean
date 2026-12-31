import SketchReal.Gauss1

/-! Copied from `SKETCH/Gauss2`: unitary images of a standard Gaussian vector. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal RealInnerProductSpace

namespace SketchReal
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

theorem finrank_eu : finrank ℝ (EuclideanSpace 𝕜 ι) = Fintype.card ι * finrank ℝ 𝕜 := by
  rw [← finrank_mul_finrank ℝ 𝕜 (EuclideanSpace 𝕜 ι), finrank_euclideanSpace, mul_comm]


end SketchReal
