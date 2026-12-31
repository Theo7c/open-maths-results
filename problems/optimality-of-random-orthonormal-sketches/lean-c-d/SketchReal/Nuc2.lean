import SketchReal.Nuc
import SketchReal.Mat

/-! The nuclear norm as a maximum over contractions, and what follows from it: the triangle
inequality, positive semidefinite and rank-one matrices, differences of projections, continuity. -/

open Matrix WithLp Module MeasureTheory Filter
open scoped ComplexOrder RealInnerProductSpace Topology

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

/-- `‖Q* x‖ ≤ ‖x‖` for all `x`. -/
def Contr (Q : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∀ x : EuclideanSpace 𝕜 (Fin n), ‖app Qᴴ x‖ ≤ ‖x‖

theorem contr_of {Q : Matrix (Fin n) (Fin n) 𝕜} (h : (Q * Qᴴ) * (Q * Qᴴ) = Q * Qᴴ) : Contr Q := by
  intro x
  have hE : (Q * Qᴴ)ᴴ = Q * Qᴴ := by simp
  have h1 : ‖app Qᴴ x‖ ^ 2 = ⟪x, app (Q * Qᴴ) x⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_app, app_app, conjTranspose_conjTranspose]
  have h2 : ‖app (Q * Qᴴ) x‖ ^ 2 = ⟪x, app (Q * Qᴴ) x⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_app, app_app, hE, h]
  have h3 := real_inner_le_norm x (app (Q * Qᴴ) x)
  rw [← h2] at h3
  have h4 : ‖app Qᴴ x‖ = ‖app (Q * Qᴴ) x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h1.trans h2.symm)
  rw [h4]
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg x]

theorem Contr.neg {Q : Matrix (Fin n) (Fin n) 𝕜} (h : Contr Q) : Contr (-Q) := by
  intro x
  have : app (-Q)ᴴ x = -app Qᴴ x := by
    simp [app_apply, neg_mulVec]
  rw [this, norm_neg]; exact h x

/-- Pairing with a contraction does not exceed the nuclear norm. -/
theorem dual_le (M Q : Matrix (Fin n) (Fin n) 𝕜) (hQ : Contr Q) :
    RCLike.re (Q * M).trace ≤ nuclearNorm M := by
  have hH := isHermitian_conjTranspose_mul_self M
  let v := hH.eigenvectorBasis
  have hv : ∀ i, ‖v i‖ = 1 := v.orthonormal.1
  let V : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j => v j i
  have hV : Vᴴ * V = 1 := (orth_cols V).2 v.orthonormal
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have htr : RCLike.re (Q * M).trace = ∑ i, ⟪v i, app (Q * M) (v i)⟫ := by
    have : (Q * M).trace = (Vᴴ * (Q * M) * V).trace := by
      rw [trace_mul_comm (Vᴴ * (Q * M)) V, ← Matrix.mul_assoc V, hV', Matrix.one_mul]
    rw [this, trace, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_eq, app_apply, diag, Matrix.mul_assoc, mul_apply, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by
      simp [V, mul_apply, mulVec, dotProduct, mul_comm]
  rw [htr]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖app M (v i)‖ = √(hH.eigenvalues i) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq
      ((posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i) (norm_nonneg _), ← sq,
      ← real_inner_self_eq_norm_sq, inner_app, app_app]
    have : app (Mᴴ * M) (v i) = hH.eigenvalues i • v i := by
      rw [app_apply]
      have := hH.mulVec_eigenvectorBasis i
      ext k; exact congrFun this k
    rw [this, inner_smul_right, real_inner_self_eq_norm_sq, hv]; simp
  calc _ = ⟪app Qᴴ (v i), app M (v i)⟫ := by rw [inner_app, app_app, conjTranspose_conjTranspose]
    _ ≤ ‖app Qᴴ (v i)‖ * ‖app M (v i)‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖app M (v i)‖ := mul_le_mul_of_nonneg_right ((hQ _).trans_eq (hv i)) (norm_nonneg _)
    _ = _ := by rw [one_mul, h1]

theorem diag_prod' {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : Matrix ι κ 𝕜) (hU : Uᴴ * U = 1) (d e : κ → ℝ) :
    (U * diagonal (fun i => (d i : 𝕜)) * Uᴴ) * (U * diagonal (fun i => (e i : 𝕜)) * Uᴴ) =
      U * diagonal (fun i => ((d i * e i : ℝ) : 𝕜)) * Uᴴ := by
  calc _ = U * (diagonal (fun i => (d i : 𝕜)) * (Uᴴ * U) * diagonal (fun i => (e i : 𝕜))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, diagonal_mul_diagonal]; congr 3; funext i; push_cast; rfl

/-- The nuclear norm is attained by a contraction. -/
theorem dual_attain (M : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ Q : Matrix (Fin n) (Fin n) 𝕜, Contr Q ∧ RCLike.re (Q * M).trace = nuclearNorm M := by
  have hH := isHermitian_conjTranspose_mul_self M
  have hnn := (posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg
  set e := hH.eigenvalues with he
  let V : Matrix (Fin n) (Fin n) 𝕜 := hH.eigenvectorUnitary.1
  have hV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  have hs : Mᴴ * M = V * diagonal (fun i => (e i : 𝕜)) * Vᴴ := hH.spectral_theorem
  set T : Matrix (Fin n) (Fin n) 𝕜 := V * diagonal (fun i => (((√(e i))⁻¹ : ℝ) : 𝕜)) * Vᴴ with hT
  have hTs : Tᴴ = T := by
    rw [hT, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, Matrix.mul_assoc]
    congr 3; funext i; simp
  have hQQ : (T * Mᴴ) * (T * Mᴴ)ᴴ =
      V * diagonal (fun i => (((√(e i))⁻¹ * e i * (√(e i))⁻¹ : ℝ) : 𝕜)) * Vᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hTs]
    calc _ = T * (Mᴴ * M) * T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hs, hT, diag_prod' V hV, diag_prod' V hV]
  refine ⟨T * Mᴴ, contr_of ?_, ?_⟩
  · rw [hQQ, diag_prod' V hV]
    congr 3; funext i; congr 1
    rcases (hnn i).eq_or_lt with h | h
    · simp [← he, ← h]
    · have h1 : √(e i) * √(e i) = e i := Real.mul_self_sqrt (hnn i)
      have h2 : √(e i) ≠ 0 := (Real.sqrt_pos.2 h).ne'
      have h3 : (√(e i))⁻¹ * e i * (√(e i))⁻¹ = 1 := by
        nth_rw 2 [← h1]; field_simp
      rw [h3, one_mul]
  · rw [Matrix.mul_assoc, hs, hT, diag_prod' V hV, trace_mul_comm, ← Matrix.mul_assoc, hV,
      Matrix.one_mul, trace_diagonal, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.ofReal_re, ← he, inv_mul_eq_div, Real.div_sqrt]

theorem nuc_nonneg (M : Matrix (Fin n) (Fin n) 𝕜) : 0 ≤ nuclearNorm M :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem nuc_add_le (A B : Matrix (Fin n) (Fin n) 𝕜) :
    nuclearNorm (A + B) ≤ nuclearNorm A + nuclearNorm B := by
  obtain ⟨Q, hQ, h⟩ := dual_attain (A + B)
  rw [← h, Matrix.mul_add, trace_add, map_add]
  exact add_le_add (dual_le A Q hQ) (dual_le B Q hQ)

theorem nuc_smul_le (c : ℝ) (A : Matrix (Fin n) (Fin n) 𝕜) :
    nuclearNorm ((c : 𝕜) • A) ≤ |c| * nuclearNorm A := by
  obtain ⟨Q, hQ, h⟩ := dual_attain ((c : 𝕜) • A)
  rw [← h, Matrix.mul_smul, trace_smul, smul_eq_mul, RCLike.re_ofReal_mul]
  have h1 := dual_le A Q hQ
  have h2 := dual_le A (-Q) hQ.neg
  rw [Matrix.neg_mul, trace_neg, map_neg] at h2
  calc _ ≤ |c * RCLike.re (Q * A).trace| := le_abs_self _
    _ = |c| * |RCLike.re (Q * A).trace| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, h1⟩) (abs_nonneg _)

theorem nuc_neg (A : Matrix (Fin n) (Fin n) 𝕜) : nuclearNorm (-A) ≤ nuclearNorm A := by
  have := nuc_smul_le (-1) A
  simpa using this

theorem nuc_sub_le (A B : Matrix (Fin n) (Fin n) 𝕜) :
    nuclearNorm (A - B) ≤ nuclearNorm A + nuclearNorm B := by
  rw [sub_eq_add_neg]; exact (nuc_add_le _ _).trans (add_le_add le_rfl (nuc_neg B))

theorem nuc_sum_le {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) 𝕜) :
    nuclearNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nuclearNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := nuc_smul_le 0 (0 : Matrix (Fin n) (Fin n) 𝕜)
    simpa using this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nuc_add_le _ _).trans (add_le_add le_rfl ih)

/-- Rank-one matrices. -/
theorem nuc_vec (x y : EuclideanSpace 𝕜 (Fin n)) :
    nuclearNorm (vecMulVec (ofLp x) (star (ofLp y))) ≤ ‖x‖ * ‖y‖ := by
  obtain ⟨Q, hQ, h⟩ := dual_attain (vecMulVec (ofLp x) (star (ofLp y)))
  have h1 : RCLike.re (Q * vecMulVec (ofLp x) (star (ofLp y))).trace = ⟪app Qᴴ y, x⟫ := by
    rw [inner_app, conjTranspose_conjTranspose, real_inner_eq, app_apply, mul_vecMulVec,
      trace_vecMulVec]
  rw [← h, h1, mul_comm]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hQ y) (norm_nonneg _))

theorem nuc_vec_sub (f v : EuclideanSpace 𝕜 (Fin n)) :
    nuclearNorm (vecMulVec (ofLp f) (star (ofLp f)) - vecMulVec (ofLp v) (star (ofLp v))) ≤
      ‖f - v‖ * (‖f‖ + ‖v‖) := by
  have h : vecMulVec (ofLp f) (star (ofLp f)) - vecMulVec (ofLp v) (star (ofLp v)) =
      vecMulVec (ofLp (f - v)) (star (ofLp f)) + vecMulVec (ofLp v) (star (ofLp (f - v))) := by
    ext i j; simp [vecMulVec_apply]; ring
  rw [h, mul_add]
  refine (nuc_add_le _ _).trans (add_le_add (nuc_vec _ _) ?_)
  exact (nuc_vec _ _).trans_eq (mul_comm _ _)

/-- For a positive semidefinite matrix the nuclear norm is the trace. -/
theorem nuc_psd_le {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.PosSemidef) :
    nuclearNorm M ≤ RCLike.re M.trace := by
  obtain ⟨Y, hY⟩ := exists_sqrt hM
  have h1 : M = ∑ i, vecMulVec (star (Y i)) (star (star (Y i))) := by
    rw [hY]; ext a b
    simp [mul_apply, Matrix.sum_apply, vecMulVec_apply]
  have h2 : ∀ i, nuclearNorm (vecMulVec (star (Y i)) (star (star (Y i)))) ≤ ∑ j, ‖Y i j‖ ^ 2 := by
    intro i
    have := nuc_vec (toLp 2 (star (Y i))) (toLp 2 (star (Y i)))
    refine this.trans (le_of_eq ?_)
    rw [← sq, EuclideanSpace.norm_sq_eq]; simp
  have h3 : RCLike.re M.trace = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
    rw [hY, ← frobSq_eq, RCLike.ofReal_re]; rfl
  rw [h3]
  conv_lhs => rw [h1]
  exact (nuc_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h2 i)

/-- Two orthogonal projections of rank `p` onto orthogonal spaces are at distance `2p`. -/
theorem nuc_two_proj {p : ℕ} (C D : Matrix (Fin n) (Fin p) 𝕜) (hC : Cᴴ * C = 1) (hD : Dᴴ * D = 1)
    (hCD : Cᴴ * D = 0) : (2 * p : ℝ) ≤ nuclearNorm (C * Cᴴ - D * Dᴴ) := by
  have hDC : Dᴴ * C = 0 := by
    have := congrArg conjTranspose hCD
    simpa [conjTranspose_mul] using this
  have a1 : (C * Cᴴ) * (C * Cᴴ) = C * Cᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hC, Matrix.one_mul]
  have a2 : (D * Dᴴ) * (D * Dᴴ) = D * Dᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, hD, Matrix.one_mul]
  have a3 : (C * Cᴴ) * (D * Dᴴ) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hCD]; simp
  have a4 : (D * Dᴴ) * (C * Cᴴ) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, hDC]; simp
  set Q := C * Cᴴ - D * Dᴴ with hQ
  have hQs : Qᴴ = Q := by simp [hQ, conjTranspose_mul]
  have hQQ : Q * Q = C * Cᴴ + D * Dᴴ := by
    rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, a1, a2, a3, a4]; abel
  have hc : Contr Q := by
    apply contr_of
    rw [hQs, hQQ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, a1, a2, a3, a4]; simp
  have := dual_le Q Q hc
  rw [hQQ, trace_add, trace_mul_comm C, trace_mul_comm D, hC, hD] at this
  simp at this
  linarith

theorem nuc_entry_le (M : Matrix (Fin n) (Fin n) 𝕜) : nuclearNorm M ≤ ∑ i, ∑ j, ‖M i j‖ := by
  have h : M = ∑ i, ∑ j, vecMulVec (ofLp (EuclideanSpace.single i (M i j)))
      (star (ofLp (EuclideanSpace.single j (1 : 𝕜)))) := by
    ext a b
    simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply, Finset.sum_ite_eq]
  conv_lhs => rw [h]
  refine (nuc_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (nuc_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (nuc_vec _ _).trans_eq (by simp)

theorem nuc_continuous : Continuous (nuclearNorm : Matrix (Fin n) (Fin n) 𝕜 → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro M
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun X : Matrix (Fin n) (Fin n) 𝕜 => ∑ i, ∑ j, ‖(X - M) i j‖) (𝓝 M) (𝓝 0) := by
    have : Continuous fun X : Matrix (Fin n) (Fin n) 𝕜 => ∑ i, ∑ j, ‖(X - M) i j‖ := by
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact ((continuous_id.sub continuous_const).matrix_elem i j).norm
    simpa using this.tendsto M
  refine squeeze_zero (fun _ => norm_nonneg _) (fun X => ?_) h1
  have h2 := nuc_entry_le (X - M)
  have h3 := nuc_add_le (X - M) M
  have h4 := nuc_add_le (-(X - M)) X
  have h5 := nuc_neg (X - M)
  rw [sub_add_cancel] at h3
  rw [neg_sub, sub_add_cancel] at h4
  rw [neg_sub] at h5
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem meas_nuc {X : Type*} [MeasurableSpace X] {f : X → Matrix (Fin n) (Fin n) 𝕜}
    (hf : Measurable f) : Measurable fun x => nuclearNorm (f x) :=
  nuc_continuous.measurable.comp hf

end SketchReal
