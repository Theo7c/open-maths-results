import GOLDBERG.Resolvent
import GOLDBERG.Kreiss
import GOLDBERG.Cplx

/-! # Matrices: from Theorem 2's hypotheses to the resolvent condition -/

open scoped Matrix.Norms.L2Operator

namespace GOLDBERG

variable {n : ℕ}

theorem good_of (hn : 1 ≤ n) {S : Set (Mat n)} {δ : ℝ} (hc : Convex ℝ S)
    (hb : ∀ E : Mat n, ‖E‖ ≤ δ → E ∈ S) (hs : ∀ A ∈ S, rho A ≤ 1) :
    Good {X : RV n →L[ℝ] RV n | (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X ∈ S} δ where
  conv := by
    intro X hX Y hY a b ha hb hab
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, map_smul, map_smul]
    exact hc hX hY ha hb hab
  ball := by
    intro E hE
    apply hb
    rw [Matrix.cstar_norm_def, StarAlgEquiv.apply_symm_apply]; exact hE
  spec := by
    intro X hX α β v1 v2 h h1 h2
    set A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X with hA
    have hop : op A = X := StarAlgEquiv.apply_symm_apply _ _
    set w : CV n := ofV v1 + Complex.I • ofV v2 with hw
    have e : opC (toC A) w = (⟨α, β⟩ : ℂ) • w := by
      rw [hw, map_add, map_smul, ofV_op, ofV_op, hop, h1, h2]
      ext i
      simp only [ofV, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      apply Complex.ext <;> simp <;> ring
    have hw0 : w = 0 := by
      by_contra hne
      have h3 := (norm_le_rho hn A (mem_spec e hne)).trans (hs A hX)
      have h4 : ‖(⟨α, β⟩ : ℂ)‖ ^ 2 = α ^ 2 + β ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk]; ring
      nlinarith [norm_nonneg (⟨α, β⟩ : ℂ)]
    constructor
    · ext i
      have := congrArg (fun u : CV n => (u i).re) hw0
      simpa [hw, ofV] using this
    · ext i
      have := congrArg (fun u : CV n => (u i).im) hw0
      simpa [hw, ofV] using this

/-- **Resolvent condition** with constant `136 δ⁻²`, independent of `n`. -/
theorem resCond_of (hn : 1 ≤ n) {S : Set (Mat n)} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : Convex ℝ S) (hb : ∀ E : Mat n, ‖E‖ ≤ δ → E ∈ S) (hs : ∀ A ∈ S, rho A ≤ 1)
    {A : Mat n} (hA : A ∈ S) : ResCond (toC A) (136 * (δ ^ 2)⁻¹) := by
  intro z hz
  have hres : z ∈ resolventSet ℂ (toC A) := by
    by_contra h
    exact absurd ((norm_le_rho hn A h).trans (hs A hA)) (not_le.2 hz)
  refine ⟨hres, ?_⟩
  have hm : 0 < ‖z‖ - 1 := by linarith
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  set w := opC (resolvent (toC A) z) u with hw
  have hu : u = z • w - opC (toC A) w := by
    have h1 := Ring.mul_inverse_cancel _ hres
    have h2 : opC ((algebraMap ℂ _ z - toC A) * resolvent (toC A) z) u = u := by
      rw [resolvent, h1, opC, map_one]; rfl
    rw [opC, map_mul, map_sub, AlgHomClass.commutes] at h2
    exact h2.symm
  have hA' : op A ∈ {X : RV n →L[ℝ] RV n | (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X ∈ S} := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ∈ S
    rw [StarAlgEquiv.symm_apply_apply]; exact hA
  have hzz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have key := resolvent_real (good_of hn hc hb hs) hδ hδ1 hA' hz hzz
    (v1 := reV w) (v2 := imV w) (u1 := reV u) (u2 := imV u)
    (by rw [← reV_op]
        ext i
        have := congrArg (fun y : CV n => (y i).re) hu
        simpa [reV, imV] using this)
    (by rw [← imV_op]
        ext i
        have := congrArg (fun y : CV n => (y i).im) hu
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.sub_im, Complex.mul_im]
          at this
        simp only [reV, imV, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        linarith)
  have h3 : δ ^ 2 * (‖z‖ - 1) * ‖w‖ ≤ 136 * ‖u‖ := by
    have := mul_le_mul_of_nonneg_left (norm_le_re_im w)
      (by positivity : 0 ≤ δ ^ 2 * (‖z‖ - 1))
    linarith [norm_reV_le u, norm_imV_le u]
  change ‖w‖ ≤ _
  have h4 : 136 * (δ ^ 2)⁻¹ / (‖z‖ - 1) * ‖u‖ = 136 * ‖u‖ / (δ ^ 2 * (‖z‖ - 1)) := by
    field_simp
  rw [h4, le_div_iff₀ (by positivity)]
  linarith

end GOLDBERG
