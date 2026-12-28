import MSM.Defs

/-! Euclidean and spectral norms: elementary bounds. -/

namespace MSM

open Matrix

variable {n : ℕ}

theorem vnorm_nonneg (x : Fin n → ℝ) : 0 ≤ vnorm x := norm_nonneg _
theorem mnorm_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ mnorm A := norm_nonneg _

theorem vnorm_sq (x : Fin n → ℝ) : vnorm x ^ 2 = ∑ i, x i ^ 2 := by
  rw [vnorm, EuclideanSpace.norm_sq_eq]; simp

theorem vnorm_le {x : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∑ i, x i ^ 2 ≤ c ^ 2) : vnorm x ≤ c :=
  le_of_sq_le_sq (by rw [vnorm_sq]; exact h) hc

theorem abs_le_vnorm (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ vnorm x := by
  refine abs_le_of_sq_le_sq ?_ (vnorm_nonneg x)
  rw [vnorm_sq]
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem vnorm_pos {x : Fin n → ℝ} {i : Fin n} (h : x i ≠ 0) : 0 < vnorm x :=
  (abs_pos.2 h).trans_le (abs_le_vnorm x i)

theorem vnorm_mulVec_le (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    vnorm (A *ᵥ x) ≤ mnorm A * vnorm x := by
  have := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 x)
  simpa [vnorm, mnorm] using this

theorem mnorm_le_of {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, vnorm (A *ᵥ x) ≤ c * vnorm x) : mnorm A ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have := h (WithLp.ofLp x)
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 (WithLp.ofLp x))‖ ≤ _
  rw [Matrix.toEuclideanCLM_toLp]; exact this

/-- The 2-norm is at most the Frobenius norm. -/
theorem mnorm_le {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ i, ∑ j, A i j ^ 2 ≤ c ^ 2) : mnorm A ≤ c := by
  refine mnorm_le_of hc fun x => vnorm_le (mul_nonneg hc (vnorm_nonneg x)) ?_
  rw [mul_pow, vnorm_sq]
  calc ∑ i, (A *ᵥ x) i ^ 2 ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, x j ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          simp only [mulVec, dotProduct]
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x
    _ = (∑ i, ∑ j, A i j ^ 2) * ∑ j, x j ^ 2 := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem mnorm_vecMulVec_le (u v : Fin n → ℝ) : mnorm (vecMulVec u v) ≤ vnorm u * vnorm v := by
  refine mnorm_le (mul_nonneg (vnorm_nonneg u) (vnorm_nonneg v)) (le_of_eq ?_)
  rw [mul_pow, vnorm_sq, vnorm_sq, Finset.sum_mul_sum]
  simp [vecMulVec_apply, mul_pow]

theorem mnorm_add_le (A B : Matrix (Fin n) (Fin n) ℝ) : mnorm (A + B) ≤ mnorm A + mnorm B := by
  unfold mnorm; rw [map_add]; exact norm_add_le _ _

theorem mnorm_upd_le (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    mnorm (upd A u v) ≤ mnorm A + vnorm u * vnorm v :=
  (mnorm_add_le _ _).trans (by have := mnorm_vecMulVec_le u v; linarith)

/-- `ω_s ≤ ω`. -/
theorem omegaS_le_omega (A : Matrix (Fin n) (Fin n) ℝ) (u v b x : Fin n → ℝ) (hb : 0 < vnorm b) :
    omegaS A u v b x ≤ omega (upd A u v) b x := by
  unfold omegaS omega
  refine div_le_div_of_nonneg_left (vnorm_nonneg _) ?_ ?_
  · have := mul_nonneg (mnorm_nonneg (upd A u v)) (vnorm_nonneg x); linarith
  · have := mul_le_mul_of_nonneg_right (mnorm_upd_le A u v) (vnorm_nonneg x); linarith

/-- A small residual gives the solver assumption, with a perturbation of the matrix only. -/
theorem solverOK_of {cs e : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {c x : Fin n → ℝ} (h0 : 0 ≤ cs * e)
    (hx : 0 < vnorm x) (h : vnorm (c - A *ᵥ x) ≤ cs * e * mnorm A * vnorm x) : SolverOK cs e A c x := by
  have hx2 : x ⬝ᵥ x = vnorm x ^ 2 := by rw [vnorm_sq]; simp [dotProduct, sq]
  have hne : vnorm x ^ 2 ≠ 0 := by positivity
  refine ⟨vecMulVec (c - A *ᵥ x) ((vnorm x ^ 2)⁻¹ • x), 0, ?_, ?_, ?_⟩
  · rw [add_mulVec, vecMulVec_mulVec, smul_dotProduct, hx2, smul_eq_mul, inv_mul_cancel₀ hne]
    simp
  · refine (mnorm_vecMulVec_le _ _).trans ?_
    have h1 : vnorm ((vnorm x ^ 2)⁻¹ • x) = (vnorm x)⁻¹ := by
      have : vnorm ((vnorm x ^ 2)⁻¹ • x) = |(vnorm x ^ 2)⁻¹| * vnorm x := by
        unfold vnorm; rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
      rw [this, abs_of_pos (by positivity)]; field_simp
    rw [h1, ← div_eq_mul_inv, div_le_iff₀ hx]; exact h
  · have : vnorm (0 : Fin n → ℝ) = 0 := by simp [vnorm]
    rw [this]; exact mul_nonneg h0 (vnorm_nonneg _)

end MSM
