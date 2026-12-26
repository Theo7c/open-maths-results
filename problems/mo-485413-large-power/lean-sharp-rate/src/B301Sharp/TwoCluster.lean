/- Bridge D3, part 3: Lemma 6(b) of the sharp-rate note. If the relative gap `g` of the two smallest
eigenvalues of `W` is at most `8 X₀` and the third eigenvalue is away, then `g < 2 Ã - ẽ` gives a
dominant simple nonreal pair and `g > 2 Ã + ẽ` gives a dominant simple real eigenvalue.
`Ã` and `ẽ` do not depend on the smallest eigenvalue. The constant in `ẽ` is 20. -/
import B301Sharp.PencilPoly

open Matrix Finset B301 Polynomial
open scoped BigOperators

namespace B301Sharp

variable {d : ℕ}

/-! ### The symmetric and the antisymmetric part of `R = Pᵀ T(W) P` -/

/-- `S = Pᵀ (D - (tr W/d) I) P`. -/
noncomputable def Spart (P W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Pᵀ * (Matrix.diagonal (fun i => W i i) - (W.trace / d) • (1 : Matrix (Fin d) (Fin d) ℝ)) * P

/-- `A' = Pᵀ (2 K) P`, with `K = skewK W`. -/
noncomputable def Apart (P W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Pᵀ * ((2 : ℝ) • skewK W) * P

lemma Spart_add_Apart (P W : Matrix (Fin d) (Fin d) ℝ) :
    Pᵀ * Tmat W * P = Spart P W + Apart P W := by
  unfold Spart Apart Tmat
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  abel

lemma Spart_symm (P W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Spart P W j i = Spart P W i j := by
  have h : (Spart P W)ᵀ = Spart P W := by
    unfold Spart
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.mul_assoc]
  exact congrFun (congrFun h i) j

lemma Apart_antisymm (P W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Apart P W j i = -Apart P W i j := by
  have h : (Apart P W)ᵀ = (-1 : ℝ) • Apart P W := by
    unfold Apart
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, det_skewK_transpose, smul_comm (2 : ℝ) (-1 : ℝ), Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
  have h1 : (Apart P W)ᵀ i j = ((-1 : ℝ) • Apart P W) i j := by rw [h]
  rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, neg_one_mul] at h1
  exact h1

/-- `Ã = |Ã'₁₂|`: the eigenvalue at `i₁` is replaced by `l'`. -/
noncomputable def Atilde (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (i₁ i₂ : Fin d)
    (l' : ℝ) : ℝ := |Apart P (deflated P e i₁ l') i₁ i₂|

/-- `ẽ = 20 (|S̃₁₁| + |S̃₂₂| + |S̃₁₂| + ℓ₂ + m̃² + X₀²/ε)`. -/
noncomputable def etilde (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (i₁ i₂ : Fin d)
    (l' ε : ℝ) : ℝ :=
  20 * (|Spart P (deflated P e i₁ l') i₁ i₁| + |Spart P (deflated P e i₁ l') i₂ i₂| +
    |Spart P (deflated P e i₁ l') i₁ i₂| + l' + ((deflated P e i₁ l').trace / d - 1) ^ 2 +
    X0 P e i₁ l' ^ 2 / ε)

/-- `Ã` does not depend on the eigenvalue at `i₁`. -/
theorem Atilde_update (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (i₁ i₂ : Fin d)
    (l' a : ℝ) : Atilde P (Function.update e i₁ a) i₁ i₂ l' = Atilde P e i₁ i₂ l' := by
  simp only [Atilde, deflated, Function.update_idem]

/-- `ẽ` does not depend on the eigenvalue at `i₁`. -/
theorem etilde_update (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (i₁ i₂ : Fin d)
    (l' ε a : ℝ) : etilde P (Function.update e i₁ a) i₁ i₂ l' ε = etilde P e i₁ i₂ l' ε := by
  have h : deflated P (Function.update e i₁ a) i₁ l' = deflated P e i₁ l' := by
    simp only [deflated, Function.update_idem]
  unfold etilde
  rw [h, X0_update]

/-! ### Replacing `ℓ₁` by `ℓ₂` costs at most `ℓ₂` -/

lemma sum_sq_single {i₀ : Fin d} (c : ℝ) :
    ∑ i, ∑ j, (Matrix.diagonal (Function.update (0 : Fin d → ℝ) i₀ c)) i j ^ 2 = c ^ 2 := by
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀, Matrix.diagonal_apply_eq,
    Function.update_self]
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne _ hj.symm]
    ring
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Function.update_of_ne hi, Pi.zero_apply]
      ring
    · rw [Matrix.diagonal_apply_ne _ hij]
      ring
  · intro h; exact absurd (Finset.mem_univ _) h

lemma defl_split (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (i₀ : Fin d) (l' : ℝ) :
    P * Matrix.diagonal e * Pᵀ = deflated P e i₀ l' +
      P * Matrix.diagonal (Function.update (0 : Fin d → ℝ) i₀ (e i₀ - l')) * Pᵀ := by
  rw [deflated, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  congr 3
  funext i
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self, Function.update_self]
    ring
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, Pi.zero_apply, add_zero]

/-- Entrywise change of `R`. -/
lemma defl_entry (hd : 0 < d) {P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} {i₀ : Fin d}
    {l' : ℝ} (hP : Pᵀ * P = 1) (hP' : P * Pᵀ = 1) (he : 0 < e i₀) (hl : e i₀ ≤ l')
    (i j : Fin d) :
    |(Pᵀ * Tmat (P * Matrix.diagonal e * Pᵀ) * P) i j -
      (Pᵀ * Tmat (deflated P e i₀ l') * P) i j| ≤ l' := by
  set N : Matrix (Fin d) (Fin d) ℝ :=
    P * Matrix.diagonal (Function.update (0 : Fin d → ℝ) i₀ (e i₀ - l')) * Pᵀ with hN
  have hNs : Nᵀ = N := by
    rw [hN, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hdiff : (Pᵀ * Tmat (P * Matrix.diagonal e * Pᵀ) * P) i j -
      (Pᵀ * Tmat (deflated P e i₀ l') * P) i j = (Pᵀ * Tmat N * P) i j := by
    rw [defl_split P e i₀ l', ← hN, Tmat_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    ring
  have h1 : Pᵀ * N * P =
      Matrix.diagonal (Function.update (0 : Fin d → ℝ) i₀ (e i₀ - l')) := by
    calc Pᵀ * N * P = (Pᵀ * P) *
          Matrix.diagonal (Function.update (0 : Fin d → ℝ) i₀ (e i₀ - l')) * (Pᵀ * P) := by
          rw [hN]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP, Matrix.one_mul, Matrix.mul_one]
  have h2 : ∑ i, ∑ j, N i j ^ 2 = (e i₀ - l') ^ 2 := by
    rw [← sum_sq_conj hP' N, h1, sum_sq_single]
  have h3 : fro (Pᵀ * Tmat N * P) ≤ l' := by
    refine Real.sqrt_le_iff.2 ⟨he.le.trans hl, ?_⟩
    rw [sum_sq_conj hP']
    refine (sum_sq_Tmat_le hd hNs).trans ?_
    rw [h2]
    nlinarith
  rw [hdiff]
  exact (abs_le_fro _ i j).trans h3

lemma defl_trace (hd : 0 < d) {P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} {i₀ : Fin d}
    {l' : ℝ} (hP : Pᵀ * P = 1) (he : 0 < e i₀) (hl : e i₀ ≤ l') :
    |(P * Matrix.diagonal e * Pᵀ).trace / d - (deflated P e i₀ l').trace / d| ≤ l' := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (P * Matrix.diagonal (Function.update (0 : Fin d → ℝ) i₀ (e i₀ - l')) * Pᵀ).trace =
      e i₀ - l' := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul, Matrix.trace_diagonal,
      Finset.sum_eq_single i₀, Function.update_self]
    · intro j _ hj
      rw [Function.update_of_ne hj, Pi.zero_apply]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [defl_split P e i₀ l', Matrix.trace_add, h1, add_div, add_sub_cancel_left, abs_div,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ))]
  have h2 : |e i₀ - l'| ≤ l' := abs_le.2 ⟨by linarith, by linarith⟩
  exact (div_le_self (abs_nonneg _) hd1).trans h2

/-! ### The matrix `B` -/

/-- The off-diagonal data `√(h_i h_j) R_ij`, with `h_i = l/e_i`. -/
noncomputable def Nmat (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (l : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => √(l / e i) * √(l / e j) * (Pᵀ * Tmat W * P) i j

/-- `B = (1+m) H₀ + P`. -/
noncomputable def Bmat (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (l : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i => W.trace / d * (l / e i)) + Nmat P e l W

lemma fro_Nmat {P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} {l : ℝ}
    (W : Matrix (Fin d) (Fin d) ℝ) (he : ∀ i, 0 < e i) (hl : 0 < l) :
    fro (Nmat P e l W) = √(xiSq P e l W) := by
  unfold fro xiSq
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (√(l / e i) * √(l / e j) * (Pᵀ * Tmat W * P) i j) ^ 2 = _
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hl (he i)).le, Real.sq_sqrt (div_pos hl (he j)).le]

/-- `det (z W - Q) = (∏ e_i) · charpoly B (z)`. -/
lemma det_eq_Bmat {W P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} {l : ℝ} (hWs : Wᵀ = W)
    (hP' : P * Pᵀ = 1) (hWP : W = P * Matrix.diagonal e * Pᵀ) (he : ∀ i, 0 < e i) (hl : 0 < l)
    (z : ℂ) :
    (z • cx W - cx (Qmat W l)).det =
      ((∏ i, e i : ℝ) : ℂ) * ((Bmat P e l W).charpoly.map (algebraMap ℝ ℂ)).eval z := by
  let σ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i => √(e i)
  have hσσ : σ * σ = Matrix.diagonal e := by
    change (Matrix.diagonal fun i => √(e i)) * (Matrix.diagonal fun i => √(e i)) = _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (he i).le
  have hsq : ∀ i, √(e i) * √(l / e i) = √l := fun i => by
    rw [← Real.sqrt_mul (he i).le, mul_div_cancel₀ l (he i).ne']
  have hσB : σ * Bmat P e l W * σ =
      l • (Pᵀ * Tmat W * P) + (W.trace / d * l) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    have h1 : (σ * Bmat P e l W * σ) i j = √(e i) * Bmat P e l W i j * √(e j) := by
      change ((Matrix.diagonal fun i => √(e i)) * Bmat P e l W *
        (Matrix.diagonal fun i => √(e i))) i j = _
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h2 : Bmat P e l W i j = Matrix.diagonal (fun i => W.trace / d * (l / e i)) i j +
        √(l / e i) * √(l / e j) * (Pᵀ * Tmat W * P) i j := rfl
    have h3 : √l * √l = l := Real.mul_self_sqrt hl.le
    rw [h1, h2, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have h4 : √(e i) * (√(l / e i) * √(l / e j) * (Pᵀ * Tmat W * P) i j) * √(e j) =
        l * (Pᵀ * Tmat W * P) i j := by
      calc √(e i) * (√(l / e i) * √(l / e j) * (Pᵀ * Tmat W * P) i j) * √(e j)
          = (√(e i) * √(l / e i)) * (√(e j) * √(l / e j)) * (Pᵀ * Tmat W * P) i j := by ring
        _ = _ := by rw [hsq, hsq, h3]
    have h5 : √(e i) * Matrix.diagonal (fun i => W.trace / d * (l / e i)) i j * √(e j) =
        W.trace / d * l * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
        have h6 : √(e i) * √(e i) = e i := Real.mul_self_sqrt (he i).le
        have h7 : e i * (l / e i) = l := mul_div_cancel₀ l (he i).ne'
        calc √(e i) * (W.trace / d * (l / e i)) * √(e i)
            = W.trace / d * ((√(e i) * √(e i)) * (l / e i)) := by ring
          _ = _ := by rw [h6, h7]
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, mul_zero, zero_mul, mul_zero]
    calc √(e i) * (Matrix.diagonal (fun i => W.trace / d * (l / e i)) i j +
          √(l / e i) * √(l / e j) * (Pᵀ * Tmat W * P) i j) * √(e j)
        = √(e i) * (√(l / e i) * √(l / e j) * (Pᵀ * Tmat W * P) i j) * √(e j) +
          √(e i) * Matrix.diagonal (fun i => W.trace / d * (l / e i)) i j * √(e j) := by ring
      _ = _ := by rw [h4, h5]
  have hQ : Qmat W l = (P * σ) * Bmat P e l W * (σ * Pᵀ) := by
    have h1 : (P * σ) * Bmat P e l W * (σ * Pᵀ) = P * (σ * Bmat P e l W * σ) * Pᵀ := by
      simp only [Matrix.mul_assoc]
    have h2 : P * (Pᵀ * Tmat W * P) * Pᵀ = Tmat W := by
      calc P * (Pᵀ * Tmat W * P) * Pᵀ = (P * Pᵀ) * Tmat W * (P * Pᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hP', Matrix.one_mul, Matrix.mul_one]
    rw [h1, hσB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h2,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP', Qmat_eq_Tmat hWs]
  have hW1 : W = (P * σ) * (σ * Pᵀ) := by
    calc W = P * Matrix.diagonal e * Pᵀ := hWP
      _ = P * (σ * σ) * Pᵀ := by rw [hσσ]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hfac : z • cx W - cx (Qmat W l) =
      cx (P * σ) * (Matrix.scalar (Fin d) z - cx (Bmat P e l W)) * cx (σ * Pᵀ) := by
    have h1 : cx W = cx (P * σ) * cx (σ * Pᵀ) := by rw [← det_cx_mul, ← hW1]
    have h2 : cx (Qmat W l) = cx (P * σ) * cx (Bmat P e l W) * cx (σ * Pᵀ) := by
      rw [← det_cx_mul, ← det_cx_mul, ← hQ]
    have h3 : (Matrix.scalar (Fin d) z : Matrix (Fin d) (Fin d) ℂ) = z • 1 := by
      rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [h1, h2, h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
  have hdet : (P * σ).det * (σ * Pᵀ).det = ∏ i, e i := by
    have h1 : W.det = ∏ i, e i := by
      have h2 : P.det * Pᵀ.det = 1 := by rw [← Matrix.det_mul, hP', Matrix.det_one]
      rw [hWP, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      linear_combination (∏ i, e i) * h2
    rw [← Matrix.det_mul, ← hW1, h1]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, cx_det, cx_det, cx_charpoly, Matrix.eval_charpoly,
    ← hdet, Complex.ofReal_mul]
  ring

/-! ### Every eigenvalue: size of the imaginary part, positivity of the real part -/

lemma root_bounds {W P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} {l ξ : ℝ} (hW : W.PosDef)
    (hP' : P * Pᵀ = 1) (hWP : W = P * Matrix.diagonal e * Pᵀ) (he : ∀ i, 0 < e i) (hl : 0 < l)
    (hξ : √(xiSq P e l W) ≤ ξ) {k w m : ℝ} (hm : 0 < m) (hmW : ∀ i, m ≤ W i i) (hw : 0 < w)
    (hwW : ∀ y, (sesq W y y).re ≤ w * nsq y)
    (hK : ∀ y, ‖sesq (skewK W) y y‖ ≤ k * nsq y) {z : ℂ}
    {y : Fin d → ℂ} (hy : y ≠ 0) (hy0 : (z • cx W - cx (Qmat W l)) *ᵥ y = 0) :
    0 < z.re ∧ |z.im| ≤ ξ ∧ m * |z.im| ≤ 2 * k * z.re ∧ m * l ≤ w * z.re := by
  have hsym := det_transpose_eq hW
  obtain ⟨r, hr⟩ := det_normalise hW hy
  set y' : Fin d → ℂ := (r : ℂ) • y with hy'
  have hy1 : sesq W y' y' = 1 := by rw [hy', det_sesq_scale, hr]
  have hQy : sesq (Qmat W l) y' y' = z := by
    rw [hy', det_sesq_scale, det_eigen_test (Qmat W l) z y hy0 y]
    linear_combination z * hr
  have hy1' : (sesq W y' y').re = 1 := by rw [hy1, Complex.one_re]
  have hfy := form_bound hP' hWP he hl hξ y' y' zero_le_one hy1' hy1'
  rw [mul_one] at hfy
  have hzre : z.re = l * ∑ i, W i i * ‖y' i‖ ^ 2 := by
    rw [← (det_Q_self W hsym l y').1, hQy]
  have hzim : z.im = 2 * l * (sesq (skewK W) y' y').im := by
    rw [← (det_Q_self W hsym l y').2, hQy]
  have him : z.im = (sesq (l • Tmat W) y' y').im := by
    rw [← hQy, Qmat_eq_Tmat hsym l, det_sesq_add_mat, det_sesq_smul_mat (W.trace / d * l),
      det_sesq_one_self, ← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im, add_zero]
  have hwN := hwW y'
  rw [hy1'] at hwN
  have hN : 0 < nsq y' := by
    rcases (det_nsq_nonneg y').eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hwN
      linarith
    · exact h0
  have hDlow : m * nsq y' ≤ ∑ i, W i i * ‖y' i‖ ^ 2 := by
    unfold nsq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmW i) (sq_nonneg _)
  have hlow : l * (m * nsq y') ≤ z.re := by
    rw [hzre]
    exact mul_le_mul_of_nonneg_left hDlow hl.le
  have hk : 0 ≤ k := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK y')) hN
  refine ⟨lt_of_lt_of_le (mul_pos hl (mul_pos hm hN)) hlow, ?_, ?_, ?_⟩
  · rw [him]
    exact (Complex.abs_im_le_norm _).trans hfy
  · have h1 : |z.im| ≤ 2 * l * (k * nsq y') := by
      rw [hzim, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * l)]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hK y')) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hm.le
    have h3 := mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ 2 * k)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hwN (mul_pos hm hl).le
    have h2 := mul_le_mul_of_nonneg_left hlow hw.le
    linarith

/-! ### The discriminant: bookkeeping of the errors -/

set_option maxHeartbeats 1000000 in
/-- `x = X₀`, `u = X₀²/ε`, `L = ℓ₂`, `h = ℓ₁/ℓ₂`, `r = √h`, `a = 1 + m`, `mt = m̃`. -/
lemma disc_sign {a h r x u L mt s₁ s₂ s₁₂ A R₁₁ R₂₂ R₁₂ R₂₁ η₁ η₂ η₃ η₄ E₁ E₂ E₃ E₄ : ℝ}
    (hr0 : 0 ≤ r) (hrh : r ^ 2 = h) (hh1 : h ≤ 1) (hg : 1 - h ≤ 8 * x)
    (hL0 : 0 ≤ L) (hL : L ≤ 1 / 400) (hu0 : 0 ≤ u) (hxu : x ^ 2 ≤ u / 4)
    (hm : |a - 1 - mt| ≤ L) (hA : |A| ≤ x)
    (h11 : |R₁₁ - s₁| ≤ L) (h22 : |R₂₂ - s₂| ≤ L) (h12 : |R₁₂ - (s₁₂ + A)| ≤ L)
    (h21 : |R₂₁ - (s₁₂ - A)| ≤ L) (e1 : |η₁| ≤ 2 * u) (e2 : |η₂| ≤ 2 * u) (e3 : |η₃| ≤ 2 * u)
    (e4 : |η₄| ≤ 2 * u) (hE1 : E₁ = a + R₁₁ + η₁) (hE2 : E₂ = r * R₁₂ + η₂)
    (hE3 : E₃ = r * R₂₁ + η₃) (hE4 : E₄ = a * h + h * R₂₂ + η₄) :
    (1 - h < 2 * |A| - 20 * (|s₁| + |s₂| + |s₁₂| + L + mt ^ 2 + u) →
      (E₁ - E₄) ^ 2 + 4 * (E₂ * E₃) < 0) ∧
    (2 * |A| + 20 * (|s₁| + |s₂| + |s₁₂| + L + mt ^ 2 + u) < 1 - h →
      0 < (E₁ - E₄) ^ 2 + 4 * (E₂ * E₃)) := by
  have hh0 : 0 ≤ h := hrh ▸ sq_nonneg r
  have hr1 : r ≤ 1 := by
    by_contra hc
    have h1 : 1 < r := not_le.1 hc
    nlinarith
  have hx0 : 0 ≤ x := (abs_nonneg A).trans hA
  have hs₁ := abs_nonneg s₁
  have hs₂ := abs_nonneg s₂
  have hs₁₂ := abs_nonneg s₁₂
  have hmt := sq_nonneg mt
  -- `h * |R₂₂| ≤ |s₂| + L`
  have k22 : |h * R₂₂| ≤ |s₂| + L := by
    have h1 : |R₂₂| ≤ |s₂| + L := by
      have h2 := abs_add_le (R₂₂ - s₂) s₂
      rw [sub_add_cancel] at h2
      linarith
    rw [abs_mul, abs_of_nonneg hh0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh1).trans h1
  have k11 : |R₁₁| ≤ |s₁| + L := by
    have h2 := abs_add_le (R₁₁ - s₁) s₁
    rw [sub_add_cancel] at h2
    linarith
  -- `|m| g ≤ 4 (m² + x²)`
  have kmg : |(a - 1) * (1 - h)| ≤ 8 * mt ^ 2 + L / 50 + u := by
    have hmsq : (a - 1) ^ 2 ≤ 2 * mt ^ 2 + 2 * L ^ 2 := by
      have h1 : (a - 1 - mt) ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hm).1]) (abs_le.1 hm).2
      nlinarith [sq_nonneg (a - 1 - 2 * mt)]
    have hLL : L ^ 2 ≤ L * (1 / 400) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hL hL0
    have h1 : |a - 1| * (1 - h) ≤ |a - 1| * (8 * x) :=
      mul_le_mul_of_nonneg_left hg (abs_nonneg _)
    have h2 : |a - 1| * (8 * x) ≤ 4 * (a - 1) ^ 2 + 4 * x ^ 2 := by
      have h3 := sq_nonneg (|a - 1| - x)
      have h4 : |a - 1| ^ 2 = (a - 1) ^ 2 := sq_abs _
      nlinarith
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - h)]
    linarith
  -- the diagonal difference
  have kG : |(E₁ - E₄) - (1 - h)| ≤
      |s₁| + |s₂| + 3 * L + 8 * mt ^ 2 + 5 * u := by
    have h1 : (E₁ - E₄) - (1 - h) = (a - 1) * (1 - h) + R₁₁ - h * R₂₂ + η₁ - η₄ := by
      rw [hE1, hE4]; ring
    rw [h1]
    obtain ⟨a1, a2⟩ := abs_le.1 kmg
    obtain ⟨b1, b2⟩ := abs_le.1 k11
    obtain ⟨c1, c2⟩ := abs_le.1 k22
    obtain ⟨d1, d2⟩ := abs_le.1 e1
    obtain ⟨f1, f2⟩ := abs_le.1 e4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the symmetric part of the off-diagonal entries
  obtain ⟨p1, p2⟩ := abs_le.1 h12
  obtain ⟨q1, q2⟩ := abs_le.1 h21
  obtain ⟨m1, m2⟩ := abs_le.1 e2
  obtain ⟨n1, n2⟩ := abs_le.1 e3
  have kS : |E₂ + E₃| ≤ 2 * |s₁₂| + 2 * L + 4 * u := by
    have h1 : |R₁₂ + R₂₁| ≤ 2 * |s₁₂| + 2 * L := by
      obtain ⟨a1, a2⟩ := abs_le.1 (le_refl |s₁₂|)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |r * (R₁₂ + R₂₁)| ≤ 2 * |s₁₂| + 2 * L := by
      rw [abs_mul, abs_of_nonneg hr0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans h1
    obtain ⟨a1, a2⟩ := abs_le.1 h2
    have h3 : E₂ + E₃ = r * (R₁₂ + R₂₁) + η₂ + η₃ := by rw [hE2, hE3]; ring
    rw [h3]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the antisymmetric part
  have kK : |(E₂ - E₃) - 2 * A| ≤ 2 * L + 8 * u := by
    have h1 : |R₁₂ - R₂₁ - 2 * A| ≤ 2 * L := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |r * (R₁₂ - R₂₁ - 2 * A)| ≤ 2 * L := by
      rw [abs_mul, abs_of_nonneg hr0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans h1
    have h3 : |(1 - r) * A| ≤ 2 * u := by
      have h4 : 1 - r ≤ 8 * x := by nlinarith
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - r)]
      have h5 : (1 - r) * |A| ≤ 8 * x * x :=
        mul_le_mul h4 hA (abs_nonneg _) (by linarith)
      nlinarith
    obtain ⟨a1, a2⟩ := abs_le.1 h2
    obtain ⟨b1, b2⟩ := abs_le.1 h3
    have h6 : (E₂ - E₃) - 2 * A =
        r * (R₁₂ - R₂₁ - 2 * A) - 2 * ((1 - r) * A) + η₂ - η₃ := by rw [hE2, hE3]; ring
    rw [h6]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hD : (E₁ - E₄) ^ 2 + 4 * (E₂ * E₃) =
      (E₁ - E₄) ^ 2 + (E₂ + E₃) ^ 2 - (E₂ - E₃) ^ 2 := by ring
  have hAK : |2 * A| = 2 * |A| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hD]
  constructor
  · intro hlt
    have g1 : |E₁ - E₄| ≤ (1 - h) + (|s₁| + |s₂| + 3 * L + 8 * mt ^ 2 + 5 * u) := by
      obtain ⟨a1, a2⟩ := abs_le.1 kG
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have g2 : 2 * |A| ≤ |E₂ - E₃| + (2 * L + 8 * u) := by
      have h1 := abs_sub_abs_le_abs_sub (2 * A) (E₂ - E₃)
      rw [abs_sub_comm (2 * A) (E₂ - E₃), hAK] at h1
      linarith
    have g3 : |E₁ - E₄| + |E₂ + E₃| < |E₂ - E₃| := by linarith
    have g4 : (|E₁ - E₄| + |E₂ + E₃|) ^ 2 < |E₂ - E₃| ^ 2 :=
      pow_lt_pow_left₀ g3 (add_nonneg (abs_nonneg _) (abs_nonneg _)) two_ne_zero
    have g5 := mul_nonneg (abs_nonneg (E₁ - E₄)) (abs_nonneg (E₂ + E₃))
    have g6 : (|E₁ - E₄| + |E₂ + E₃|) ^ 2 =
        |E₁ - E₄| ^ 2 + 2 * (|E₁ - E₄| * |E₂ + E₃|) + |E₂ + E₃| ^ 2 := by ring
    rw [g6, sq_abs, sq_abs, sq_abs] at g4
    linarith
  · intro hlt
    have g1 : (1 - h) - (|s₁| + |s₂| + 3 * L + 8 * mt ^ 2 + 5 * u) ≤ E₁ - E₄ := by
      linarith [(abs_le.1 kG).1]
    have g2 : |E₂ - E₃| ≤ 2 * |A| + (2 * L + 8 * u) := by
      have h1 := abs_sub_abs_le_abs_sub (E₂ - E₃) (2 * A)
      rw [hAK] at h1
      linarith
    have g3 : |E₂ - E₃| < E₁ - E₄ := by linarith
    have g4 : |E₂ - E₃| ^ 2 < (E₁ - E₄) ^ 2 := pow_lt_pow_left₀ g3 (abs_nonneg _) two_ne_zero
    rw [sq_abs] at g4
    linarith [sq_nonneg (E₂ + E₃)]

/-! ### The dichotomy for one factorised polynomial -/

/-- From the factorisation to the two conclusions. `t` and `Δ` are the trace and the discriminant
of the 2 x 2 block, `β` separates the other roots. -/
lemma dichotomy {p c : ℂ[X]} {M : Matrix (Fin 2) (Fin 2) ℝ} {c₁ c₂ : ℂ} {l β : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hl : 0 < l)
    (hid : ∀ z : ℂ, z + (l : ℂ) ≠ 0 → c₁ * (z + l) ^ d * p.eval ((z - l) / (z + l)) =
      c₂ * (M.charpoly.map (algebraMap ℝ ℂ) * c).eval z)
    (hz : ∀ lam : ℂ, p.IsRoot lam → ∃ z : ℂ, z + (l : ℂ) ≠ 0 ∧ lam = (z - l) / (z + l))
    (hβ : 0 < β) (hc : ∀ z : ℂ, z + (l : ℂ) ≠ 0 → c.eval z = 0 → z.re < β ∧
      ∀ z₀ : ℂ, β ≤ z₀.re → ‖(z - l) / (z + l)‖ < ‖(z₀ - l) / (z₀ + l)‖)
    (ht : 2 * β ≤ M 0 0 + M 1 1) (hlβ : l < β) :
    ((M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0) < 0 → NonrealPoly p) ∧
    (0 < (M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0) →
      √((M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0)) ≤ M 0 0 + M 1 1 - 2 * l → GoodPoly p) := by
  set T : ℝ := M 0 0 + M 1 1 with hT
  set Δ : ℝ := (M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0) with hΔ
  set m : ℂ[X] := M.charpoly.map (algebraMap ℝ ℂ) with hm
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = (T ^ 2 - Δ) / 4 := by rw [hT, hΔ]; ring
  have hme : ∀ z, m.eval z = z ^ 2 - (T : ℂ) * z + (((T ^ 2 - Δ) / 4 : ℝ) : ℂ) := by
    intro z
    rw [hm, eval_charpoly_two, hdet, ← hT]
  have hmd : ∀ z, m.derivative.eval z = 2 * z - (T : ℂ) := by
    intro z
    rw [hm, eval_derivative_charpoly_two, ← hT]
  have hne : ∀ z : ℂ, 0 < z.re → z + (l : ℂ) ≠ 0 := by
    intro z hz0 h0
    have h1 := congrArg Complex.re h0
    rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h1
    linarith
  -- a root of `m` with real part at least `β` is a simple root of `p`
  have hsimple : ∀ z : ℂ, β ≤ z.re → m.eval z = 0 → 2 * z - (T : ℂ) ≠ 0 →
      p.rootMultiplicity ((z - l) / (z + l)) = 1 := by
    intro z hzβ hz0 hz1
    have hzl := hne z (hβ.trans_le hzβ)
    refine simple_transfer hc₁ hc₂ d hid hzl ?_ ?_
    · rw [Polynomial.eval_mul, hz0, zero_mul]
    · refine derivative_mul_ne hz0 (by rw [hmd]; exact hz1) fun h0 => ?_
      exact absurd (hc z hzl h0).1 (not_lt.2 hzβ)
  -- every root of `p` comes from a root of `m` or of `c`
  have hroots : ∀ lam : ℂ, p.IsRoot lam → ∃ z : ℂ, z + (l : ℂ) ≠ 0 ∧ lam = (z - l) / (z + l) ∧
      (m.eval z = 0 ∨ c.eval z = 0) := by
    intro lam hlam
    obtain ⟨z, hz1, hz2⟩ := hz lam hlam
    refine ⟨z, hz1, hz2, ?_⟩
    have h1 := hid z hz1
    have h2 : p.eval ((z - l) / (z + l)) = 0 := by rw [← hz2]; exact hlam
    rw [h2, mul_zero, Polynomial.eval_mul] at h1
    exact mul_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hc₂)
  constructor
  · intro hneg
    set b : ℝ := √(-Δ) / 2 with hb
    have hb0 : 0 < b := div_pos (Real.sqrt_pos.2 (by linarith)) two_pos
    have hb2 : b ^ 2 = -Δ / 4 := by
      rw [hb, div_pow, Real.sq_sqrt (by linarith : 0 ≤ -Δ)]
      norm_num
    let z₀ : ℂ := ⟨T / 2, b⟩
    have hzre : z₀.re = T / 2 := rfl
    have hzim : z₀.im = b := rfl
    have hz₀ : z₀ = ((T / 2 : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [hzre, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
          mul_zero, add_zero]
      · rw [hzim, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
          mul_one, zero_add]
    have hconj : (starRingEnd ℂ) z₀ = ((T / 2 : ℝ) : ℂ) - ((b : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [Complex.conj_re, hzre, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul,
          Complex.I_re, mul_zero, sub_zero]
      · rw [Complex.conj_im, hzim, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul,
          Complex.I_im, mul_one, zero_sub]
    have hb2C : ((b : ℝ) : ℂ) ^ 2 = -(Δ : ℂ) / 4 := by
      rw [← Complex.ofReal_pow, hb2]
      push_cast <;> ring
    have hfac : ∀ z, m.eval z = (z - z₀) * (z - (starRingEnd ℂ) z₀) := by
      intro z
      rw [hme, hconj, hz₀]
      push_cast
      linear_combination (-1 : ℂ) * hb2C + ((b : ℝ) : ℂ) ^ 2 * Complex.I_sq
    have hzβ : β ≤ z₀.re := by rw [hzre]; linarith
    have hzl := hne z₀ (hβ.trans_le hzβ)
    have him : z₀.im ≠ 0 := by rw [hzim]; exact hb0.ne'
    refine ⟨(z₀ - l) / (z₀ + l), mobius_im_ne hl hzl him, ?_, ?_⟩
    · refine hsimple z₀ hzβ (by rw [hfac, sub_self, zero_mul]) fun h0 => him ?_
      have h1 := congrArg Complex.im h0
      have h2 : (2 * z₀ - (T : ℂ)).im = 2 * z₀.im := by
        simp
      rw [h2, Complex.zero_im] at h1
      linarith
    · intro lam hlam hn1 hn2
      obtain ⟨z, hz1, rfl, hz2 | hz2⟩ := hroots lam hlam
      · rw [hfac] at hz2
        rcases mul_eq_zero.1 hz2 with h0 | h0
        · exact (hn1 (by rw [sub_eq_zero.1 h0])).elim
        · exact (hn2 (by rw [sub_eq_zero.1 h0, mobius_conj])).elim
      · exact (hc z hz1 hz2).2 z₀ hzβ
  · intro hpos hsmall
    set b : ℝ := √Δ / 2 with hb
    have hb0 : 0 < b := div_pos (Real.sqrt_pos.2 hpos) two_pos
    have hb2 : b ^ 2 = Δ / 4 := by
      rw [hb, div_pow, Real.sq_sqrt hpos.le]
      norm_num
    set z₁ : ℝ := T / 2 + b with hz₁
    set z₂ : ℝ := T / 2 - b with hz₂
    have hfac : ∀ z, m.eval z = (z - (z₁ : ℂ)) * (z - (z₂ : ℂ)) := by
      intro z
      have hb2C : ((b : ℝ) : ℂ) ^ 2 = (Δ : ℂ) / 4 := by
        rw [← Complex.ofReal_pow, hb2]
        push_cast <;> ring
      rw [hme, hz₁, hz₂]
      push_cast
      linear_combination hb2C
    have hz₂l : l ≤ z₂ := by
      have h1 : b = √Δ / 2 := hb
      rw [hz₂, h1]
      linarith
    have h12 : z₂ < z₁ := by rw [hz₁, hz₂]; linarith
    have hz₁β : β ≤ z₁ := by rw [hz₁]; linarith
    have hz₁l : l < z₁ := hlβ.trans_le hz₁β
    have hq : 0 < z₁ + l := by linarith
    have hreal : (((z₁ - l) / (z₁ + l) : ℝ) : ℂ) = ((z₁ : ℂ) - l) / ((z₁ : ℂ) + l) := by
      push_cast <;> rfl
    have hnorm : ‖((z₁ : ℂ) - l) / ((z₁ : ℂ) + l)‖ = (z₁ - l) / (z₁ + l) := by
      rw [← hreal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith) hq)]
    refine ⟨(z₁ - l) / (z₁ + l), div_pos (by linarith) hq, (div_lt_one hq).2 (by linarith),
      ?_, ?_⟩
    · rw [hreal]
      refine hsimple (z₁ : ℂ) (by rw [Complex.ofReal_re]; exact hz₁β)
        (by rw [hfac, sub_self, zero_mul]) fun h0 => ?_
      have h1 : (((2 * z₁ - T : ℝ)) : ℂ) = 0 := by
        rw [← h0]
        push_cast <;> ring
      have h2 : 2 * z₁ - T = 0 := Complex.ofReal_eq_zero.1 h1
      rw [hz₁] at h2
      linarith
    · intro lam hlam hn1
      rw [hreal] at hn1
      rw [← hnorm]
      obtain ⟨z, hz1, rfl, hz2 | hz2⟩ := hroots lam hlam
      · rw [hfac] at hz2
        rcases mul_eq_zero.1 hz2 with h0 | h0
        · exact (hn1 (by rw [sub_eq_zero.1 h0])).elim
        · rw [sub_eq_zero.1 h0]
          refine mobius_lt_real hl (hl.trans_le hz₂l) h12 ?_
          calc l ^ 2 = l * l := sq l
            _ < z₁ * z₂ := mul_lt_mul hz₁l hz₂l hl (by linarith)
      · exact (hc z hz1 hz2).2 (z₁ : ℂ) (by rw [Complex.ofReal_re]; exact hz₁β)

/-! ### Lemma 6(b) -/

/-- The indices `i₁, i₂` first, then the others. -/
noncomputable def splitEquiv {i₁ i₂ : Fin d} (h12 : i₁ ≠ i₂) :
    Fin 2 ⊕ {i : Fin d // i ≠ i₁ ∧ i ≠ i₂} ≃ Fin d :=
  Equiv.ofBijective (Sum.elim ![i₁, i₂] Subtype.val) (by
    constructor
    · rintro (i | i) (j | j) hij
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij h12
        · exact absurd hij h12.symm
        · rfl
      · exfalso
        fin_cases i
        · exact j.2.1 hij.symm
        · exact j.2.2 hij.symm
      · exfalso
        fin_cases j
        · exact i.2.1 hij
        · exact i.2.2 hij
      · exact congrArg Sum.inr (Subtype.ext hij)
    · intro i
      by_cases h1 : i = i₁
      · exact ⟨Sum.inl 0, h1.symm⟩
      · by_cases h2 : i = i₂
        · exact ⟨Sum.inl 1, h2.symm⟩
        · exact ⟨Sum.inr ⟨i, h1, h2⟩, rfl⟩)

/-- **Lemma 6(b) of the sharp-rate note** (with `36` for the norm bound `9`, `1 + log d` for `g_d`
and `C = 20`). `W` is positive definite with orthonormal eigenvectors the columns of `P` and
eigenvalues `e`; `e i₁ ≤ e i₂` are the two smallest, and `1 - e i₂ / e i ≥ ε` for all others. On
the event `D ≥ 1/2`, `‖W‖ ≤ 36`, `|tr W/d - 1| ≤ 1/100`, `X₀ ≤ 10⁻⁴/(1 + log d)`, with
`X₀ ≤ ε/100` and `g = 1 - e i₁ / e i₂ ≤ 8 X₀`:
`g < 2 Ã - ẽ` gives `N_d` and `g > 2 Ã + ẽ` gives `Good_d`. -/
theorem two_cluster {W P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} {i₁ i₂ : Fin d} {ε : ℝ}
    (hd : 0 < d) (hW : W.PosDef) (hP : Pᵀ * P = 1) (hP' : P * Pᵀ = 1)
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (he : ∀ i, 0 < e i) (h12 : i₁ ≠ i₂)
    (hle : e i₁ ≤ e i₂) (hε : 0 < ε) (hε4 : ε < 1 / 4)
    (hthird : ∀ i, i ≠ i₁ → i ≠ i₂ → ε ≤ 1 - e i₂ / e i)
    (hdiag : ∀ i, 1 / 2 ≤ W i i) (hnorm : ∀ i, hW.isHermitian.eigenvalues i ≤ 36)
    (htr : |W.trace / d - 1| ≤ 1 / 100)
    (hX : X0 P e i₁ (e i₂) ≤ 1 / 10000 / (1 + Real.log d)) (hXε : X0 P e i₁ (e i₂) ≤ ε / 100)
    (hgap : 1 - e i₁ / e i₂ ≤ 8 * X0 P e i₁ (e i₂)) :
    (1 - e i₁ / e i₂ < 2 * Atilde P e i₁ i₂ (e i₂) - etilde P e i₁ i₂ (e i₂) ε →
      NonrealPoly (pencilPoly W)) ∧
    (2 * Atilde P e i₁ i₂ (e i₂) + etilde P e i₁ i₂ (e i₂) ε < 1 - e i₁ / e i₂ →
      GoodPoly (pencilPoly W)) := by
  set l : ℝ := e i₁ with hl_def
  set L : ℝ := e i₂ with hL_def
  set X : ℝ := X0 P e i₁ L with hXd
  set a : ℝ := W.trace / d with ha_def
  set Wt : Matrix (Fin d) (Fin d) ℝ := deflated P e i₁ L with hWt
  have hl0 : 0 < l := he i₁
  have hL0 : 0 < L := he i₂
  have hWs : Wᵀ = W := det_transpose_eq hW
  have hdiag0 : ∀ i, 0 < W i i := fun i => lt_of_lt_of_le (by norm_num) (hdiag i)
  have hoth : ∀ i, i ≠ i₁ → L ≤ e i := by
    intro i hi
    by_cases h2 : i = i₂
    · rw [h2]
    · have h3 := hthird i hi h2
      have h4 : L / e i ≤ 1 := by linarith
      exact (div_le_one (he i)).1 h4
  have hLX : L ≤ X := by
    rw [hXd, X0]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hX0 : 0 < X := hL0.trans_le hLX
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hgX : (1 + Real.log d) * X ≤ 1 / 10000 := by
    rw [le_div_iff₀ (by linarith)] at hX
    linarith
  have hXs : X ≤ 1 / 10000 := by linarith [mul_nonneg hlog hX0.le]
  obtain ⟨t1, t2⟩ := abs_le.1 htr
  have ha1 : 99 / 100 ≤ a := by linarith
  have ha2 : a ≤ 101 / 100 := by linarith
  have hξ : √(xiSq P e l W) ≤ X := by
    have h := xi_le_X0 (e := e) (i₀ := i₁) (l' := L) hd hP hP' he hle hoth
    rwa [← hWP] at h
  have hNX : fro (Nmat P e l W) ≤ X := by rw [fro_Nmat W he hl0]; exact hξ
  -- the split matrix
  let σ := splitEquiv h12
  have hσ0 : σ (Sum.inl 0) = i₁ := rfl
  have hσ1 : σ (Sum.inl 1) = i₂ := rfl
  have hσr : ∀ i : {i : Fin d // i ≠ i₁ ∧ i ≠ i₂}, σ (Sum.inr i) = i.1 := fun i => rfl
  let Q : Matrix (Fin 2 ⊕ {i : Fin d // i ≠ i₁ ∧ i ≠ i₂})
    (Fin 2 ⊕ {i : Fin d // i ≠ i₁ ∧ i ≠ i₂}) ℝ := (Nmat P e l W).submatrix σ σ
  have hQfro : fro Q ≤ X := by
    refine le_trans (le_of_eq ?_) hNX
    unfold fro
    congr 1
    calc ∑ i, ∑ j, Q i j ^ 2 = ∑ i, ∑ j, Nmat P e l W (σ i) (σ j) ^ 2 := rfl
      _ = ∑ i, ∑ j, Nmat P e l W (σ i) j ^ 2 :=
          Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => Nmat P e l W (σ i) j ^ 2
      _ = ∑ i, ∑ j, Nmat P e l W i j ^ 2 :=
          Equiv.sum_comp σ fun i => ∑ j, Nmat P e l W i j ^ 2
  set h : ℝ := l / L with hh_def
  have hh0 : 0 < h := div_pos hl0 hL0
  have hh1 : h ≤ 1 := (div_le_one hL0).2 hle
  have hk : ∀ i : {i : Fin d // i ≠ i₁ ∧ i ≠ i₂}, l / e i.1 ≤ 1 - ε := by
    intro i
    have h1 := hthird i.1 i.2.1 i.2.2
    have h2 : l / e i.1 ≤ L / e i.1 := div_le_div_of_nonneg_right hle (he i.1).le
    linarith
  obtain ⟨η, C', hη, hfacR, hC'⟩ := block_reduction (a := a) (h₂ := h) (ε := ε) (X := X)
    (k := fun i : {i : Fin d // i ≠ i₁ ∧ i ≠ i₂} => l / e i.1) (Q := Q) hQfro ha1 ha2 hε
    hX0.le hXε (by linarith) hh1 hk
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, a * h] + Q.toBlocks₁₁ + η with hM
  have hBchar : (Bmat P e l W).charpoly = M.charpoly * C'.charpoly := by
    have h1 : Matrix.reindex σ.symm σ.symm (Bmat P e l W) =
        Matrix.diagonal (Sum.elim ![a, a * h]
          fun i : {i : Fin d // i ≠ i₁ ∧ i ≠ i₂} => a * (l / e i.1)) + Q := by
      have h2 : (Matrix.diagonal fun i => a * (l / e i)).submatrix σ σ =
          Matrix.diagonal (Sum.elim ![a, a * h]
            fun i : {i : Fin d // i ≠ i₁ ∧ i ≠ i₂} => a * (l / e i.1)) := by
        rw [Matrix.submatrix_diagonal_equiv]
        congr 1
        funext i
        rcases i with i | i
        · fin_cases i
          · change a * (l / e i₁) = a
            rw [← hl_def, div_self hl0.ne', mul_one]
          · rfl
        · rfl
      rw [← h2]
      rfl
    have h3 : (Bmat P e l W).charpoly = (Matrix.diagonal (Sum.elim ![a, a * h]
        fun i : {i : Fin d // i ≠ i₁ ∧ i ≠ i₂} => a * (l / e i.1)) + Q).charpoly := by
      rw [← h1, Matrix.charpoly_reindex]
    exact h3.trans hfacR
  -- entries of the 2 x 2 block
  set u : ℝ := X ^ 2 / ε with hu
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg X) hε.le
  have huX : u ≤ X / 100 := by
    rw [hu, div_le_iff₀ hε]
    have h1 := mul_le_mul_of_nonneg_left hXε hX0.le
    linarith [sq X]
  have hXu : X ^ 2 ≤ u / 4 := by
    have h1 : X ^ 2 = u * ε := (div_mul_cancel₀ (X ^ 2) hε.ne').symm
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hε4.le hu0
    linarith
  have hηe : ∀ i j, |η i j| ≤ 2 * u := fun i j => (abs_le_fro η i j).trans hη
  set R : Matrix (Fin d) (Fin d) ℝ := Pᵀ * Tmat W * P with hR
  set r : ℝ := √h with hr
  have hrr : r * r = h := Real.mul_self_sqrt hh0.le
  have h11 : √(l / e i₁) = 1 := by rw [← hl_def, div_self hl0.ne', Real.sqrt_one]
  have hN00 : Nmat P e l W i₁ i₁ = R i₁ i₁ := by
    change √(l / e i₁) * √(l / e i₁) * R i₁ i₁ = _
    rw [h11, one_mul, one_mul]
  have hN01 : Nmat P e l W i₁ i₂ = r * R i₁ i₂ := by
    change √(l / e i₁) * r * R i₁ i₂ = _
    rw [h11, one_mul]
  have hN10 : Nmat P e l W i₂ i₁ = r * R i₂ i₁ := by
    change r * √(l / e i₁) * R i₂ i₁ = _
    rw [h11, mul_one]
  have hN11 : Nmat P e l W i₂ i₂ = h * R i₂ i₂ := by
    change r * r * R i₂ i₂ = _
    rw [hrr]
  have hM00 : M 0 0 = a + R i₁ i₁ + η 0 0 := by
    have h1 : M 0 0 = (Matrix.diagonal ![a, a * h]) 0 0 + Nmat P e l W i₁ i₁ + η 0 0 := rfl
    have h2 : (Matrix.diagonal ![a, a * h]) (0 : Fin 2) 0 = a :=
      (Matrix.diagonal_apply_eq ![a, a * h] 0).trans rfl
    rw [h1, h2, hN00]
  have hM01 : M 0 1 = r * R i₁ i₂ + η 0 1 := by
    have h1 : M 0 1 = (Matrix.diagonal ![a, a * h]) 0 1 + Nmat P e l W i₁ i₂ + η 0 1 := rfl
    have h2 : (Matrix.diagonal ![a, a * h]) (0 : Fin 2) 1 = 0 :=
      Matrix.diagonal_apply_ne _ (by decide)
    rw [h1, h2, zero_add, hN01]
  have hM10 : M 1 0 = r * R i₂ i₁ + η 1 0 := by
    have h1 : M 1 0 = (Matrix.diagonal ![a, a * h]) 1 0 + Nmat P e l W i₂ i₁ + η 1 0 := rfl
    have h2 : (Matrix.diagonal ![a, a * h]) (1 : Fin 2) 0 = 0 :=
      Matrix.diagonal_apply_ne _ (by decide)
    rw [h1, h2, zero_add, hN10]
  have hM11 : M 1 1 = a * h + h * R i₂ i₂ + η 1 1 := by
    have h1 : M 1 1 = (Matrix.diagonal ![a, a * h]) 1 1 + Nmat P e l W i₂ i₂ + η 1 1 := rfl
    have h2 : (Matrix.diagonal ![a, a * h]) (1 : Fin 2) 1 = a * h :=
      (Matrix.diagonal_apply_eq ![a, a * h] 1).trans rfl
    rw [h1, h2, hN11]
  -- passing to tildes
  have hent : ∀ i j, |R i j - (Spart P Wt i j + Apart P Wt i j)| ≤ L := by
    intro i j
    have h1 := defl_entry (e := e) (i₀ := i₁) (l' := L) hd hP hP' hl0 hle i j
    rw [← hWP] at h1
    have h2 : (Pᵀ * Tmat (deflated P e i₁ L) * P) i j = Spart P Wt i j + Apart P Wt i j := by
      rw [Spart_add_Apart, Matrix.add_apply]
    rw [h2] at h1
    exact h1
  have hAdiag : ∀ i, Apart P Wt i i = 0 := fun i => by
    have h1 := Apart_antisymm P Wt i i
    linarith
  have hE11 : |R i₁ i₁ - Spart P Wt i₁ i₁| ≤ L := by
    have h1 := hent i₁ i₁
    rwa [hAdiag, add_zero] at h1
  have hE22 : |R i₂ i₂ - Spart P Wt i₂ i₂| ≤ L := by
    have h1 := hent i₂ i₂
    rwa [hAdiag, add_zero] at h1
  have hE21 : |R i₂ i₁ - (Spart P Wt i₁ i₂ - Apart P Wt i₁ i₂)| ≤ L := by
    have h1 := hent i₂ i₁
    rwa [Spart_symm P Wt i₁ i₂, Apart_antisymm P Wt i₁ i₂, ← sub_eq_add_neg] at h1
  have htrace : |a - 1 - (Wt.trace / d - 1)| ≤ L := by
    have h1 := defl_trace (e := e) (i₀ := i₁) (l' := L) hd hP hl0 hle
    rw [← hWP] at h1
    have h2 : a - 1 - (Wt.trace / d - 1) = a - Wt.trace / d := by ring
    rw [h2]
    exact h1
  -- `|Ã'₁₂| ≤ ξ̃ ≤ X₀`
  have hAX : |Apart P Wt i₁ i₂| ≤ X := by
    set e' : Fin d → ℝ := Function.update e i₁ L with he'
    have he'1 : e' i₁ = L := Function.update_self ..
    have he'2 : e' i₂ = L := Function.update_of_ne h12.symm ..
    have he'0 : ∀ i, 0 < e' i := fun i => by
      by_cases hi : i = i₁
      · rw [hi, he'1]; exact hL0
      · rw [he', Function.update_of_ne hi]; exact he i
    have h1 : fro (Nmat P e' L Wt) ≤ X := by
      rw [fro_Nmat Wt he'0 hL0]
      have h2 : X = √(xiSq P e' L Wt) + L := rfl
      rw [h2]
      exact le_add_of_nonneg_right hL0.le
    have hs1 : √(L / e' i₁) = 1 := by rw [he'1, div_self hL0.ne', Real.sqrt_one]
    have hs2 : √(L / e' i₂) = 1 := by rw [he'2, div_self hL0.ne', Real.sqrt_one]
    have h3 : Nmat P e' L Wt i₁ i₂ = Spart P Wt i₁ i₂ + Apart P Wt i₁ i₂ := by
      change √(L / e' i₁) * √(L / e' i₂) * (Pᵀ * Tmat Wt * P) i₁ i₂ = _
      rw [hs1, hs2, one_mul, one_mul, Spart_add_Apart, Matrix.add_apply]
    have h4 : Nmat P e' L Wt i₂ i₁ = Spart P Wt i₁ i₂ - Apart P Wt i₁ i₂ := by
      change √(L / e' i₂) * √(L / e' i₁) * (Pᵀ * Tmat Wt * P) i₂ i₁ = _
      rw [hs1, hs2, one_mul, one_mul, Spart_add_Apart, Matrix.add_apply,
        Spart_symm P Wt i₁ i₂, Apart_antisymm P Wt i₁ i₂, ← sub_eq_add_neg]
    have h5 := (abs_le_fro (Nmat P e' L Wt) i₁ i₂).trans h1
    have h6 := (abs_le_fro (Nmat P e' L Wt) i₂ i₁).trans h1
    rw [h3] at h5
    rw [h4] at h6
    obtain ⟨a1, a2⟩ := abs_le.1 h5
    obtain ⟨b1, b2⟩ := abs_le.1 h6
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the sign of the discriminant
  have hdisc := disc_sign (a := a) (h := h) (r := r) (x := X) (u := u) (L := L)
    (mt := Wt.trace / d - 1) (s₁ := Spart P Wt i₁ i₁) (s₂ := Spart P Wt i₂ i₂)
    (s₁₂ := Spart P Wt i₁ i₂) (A := Apart P Wt i₁ i₂) (R₁₁ := R i₁ i₁) (R₂₂ := R i₂ i₂)
    (R₁₂ := R i₁ i₂) (R₂₁ := R i₂ i₁) (Real.sqrt_nonneg h) (Real.sq_sqrt hh0.le) hh1 hgap
    hL0.le (by linarith) hu0 hXu htrace hAX hE11 hE22 (hent i₁ i₂) hE21 (hηe 0 0) (hηe 0 1)
    (hηe 1 0) (hηe 1 1) hM00 hM01 hM10 hM11
  -- crude sizes
  have c00 : |R i₁ i₁| ≤ X := by
    have h1 := (abs_le_fro (Nmat P e l W) i₁ i₁).trans hNX
    rwa [hN00] at h1
  have c11 : |h * R i₂ i₂| ≤ X := by
    have h1 := (abs_le_fro (Nmat P e l W) i₂ i₂).trans hNX
    rwa [hN11] at h1
  have c01 : |r * R i₁ i₂| ≤ X := by
    have h1 := (abs_le_fro (Nmat P e l W) i₁ i₂).trans hNX
    rwa [hN01] at h1
  have c10 : |r * R i₂ i₁| ≤ X := by
    have h1 := (abs_le_fro (Nmat P e l W) i₂ i₁).trans hNX
    rwa [hN10] at h1
  obtain ⟨a1, a2⟩ := abs_le.1 c00
  obtain ⟨b1, b2⟩ := abs_le.1 c11
  obtain ⟨f1, f2⟩ := abs_le.1 c01
  obtain ⟨g1, g2⟩ := abs_le.1 c10
  obtain ⟨n1, n2⟩ := abs_le.1 (hηe 0 0)
  obtain ⟨n3, n4⟩ := abs_le.1 (hηe 0 1)
  obtain ⟨n5, n6⟩ := abs_le.1 (hηe 1 0)
  obtain ⟨n7, n8⟩ := abs_le.1 (hηe 1 1)
  have hah : a * (1 - h) ≤ 101 / 100 * (8 * X) :=
    mul_le_mul ha2 hgap (by linarith) (by norm_num)
  have hah0 : 0 ≤ a * (1 - h) := mul_nonneg (by linarith) (by linarith)
  have hah' : a * h = a - a * (1 - h) := by ring
  have htrM : 2 * (a - ε / 10) ≤ M 0 0 + M 1 1 := by
    rw [hM00, hM11, hah']
    linarith
  have hdiscsmall : √((M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0)) ≤ M 0 0 + M 1 1 - 2 * l := by
    have d1 : |M 0 0 - M 1 1| ≤ 12 * X := by
      rw [hM00, hM11, hah']
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have d2 : |M 0 1| ≤ 2 * X := by
      rw [hM01]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have d3 : |M 1 0| ≤ 2 * X := by
      rw [hM10]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have d4 : M 0 1 * M 1 0 ≤ 2 * X * (2 * X) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul d2 d3 (abs_nonneg _) (by linarith)
    have d5 : (M 0 0 - M 1 1) ^ 2 ≤ (12 * X) ^ 2 := by
      rw [← sq_abs (M 0 0 - M 1 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) d1 2
    have d6 : √((M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0)) ≤ 16 * X := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      have d7 : (16 * X) ^ 2 = (12 * X) ^ 2 + 4 * (2 * X * (2 * X)) + 96 * X ^ 2 := by ring
      rw [d7]
      linarith [sq_nonneg X]
    have d8 : l ≤ X := hle.trans hLX
    linarith
  -- the other roots
  have hwW := form_le_of_eigenvalues hW hnorm
  have hKW := fin_skew_bound hd hW (by norm_num : (0 : ℝ) ≤ 36) hnorm
  have hprod0 : ((∏ i, e i : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Finset.prod_pos fun i _ => he i).ne'
  have hlow0 : ((low W).det : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (isUnit_low_det hdiag0).ne_zero
  have hid : ∀ z : ℂ, z + (l : ℂ) ≠ 0 →
      ((low W).det : ℂ) * (z + l) ^ d * (pencilPoly W).eval ((z - l) / (z + l)) =
        ((∏ i, e i : ℝ) : ℂ) *
          (M.charpoly.map (algebraMap ℝ ℂ) * C'.charpoly.map (algebraMap ℝ ℂ)).eval z := by
    intro z hz
    rw [det_low_mul_eval_z hdiag0 l z hz, det_eq_Bmat hWs hP' hWP he hl0 z, hBchar,
      Polynomial.map_mul]
  have hother : ∀ z : ℂ, z + (l : ℂ) ≠ 0 → (C'.charpoly.map (algebraMap ℝ ℂ)).eval z = 0 →
      z.re < a - ε / 10 ∧ ∀ z₀ : ℂ, a - ε / 10 ≤ z₀.re →
        ‖(z - l) / (z + l)‖ < ‖(z₀ - l) / (z₀ + l)‖ := by
    intro z hz hz0
    have hre : z.re ≤ a * (1 - ε) + 51 / 50 * X := hC' z hz0
    have haε : 99 / 100 * ε ≤ a * ε := mul_le_mul_of_nonneg_right ha1 hε.le
    have hre' : z.re ≤ a - 97 / 100 * ε := by
      have h1 : a * (1 - ε) = a - a * ε := by ring
      rw [h1] at hre
      linarith
    refine ⟨by linarith, fun z₀ hz₀ => ?_⟩
    have hdet0 : (z • cx W - cx (Qmat W l)).det = 0 := by
      rw [det_eq_Bmat hWs hP' hWP he hl0 z, hBchar, Polynomial.map_mul, Polynomial.eval_mul,
        hz0, mul_zero, mul_zero]
    obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    obtain ⟨hzpos, hb, hbk, hlw⟩ := root_bounds hW hP' hWP he hl0 hξ
      (by norm_num : (0 : ℝ) < 1 / 2) hdiag (by norm_num : (0 : ℝ) < 36) hwW hKW hy hy0
    have hb0 := abs_nonneg z.im
    have hb2 : z.im ^ 2 ≤ X * |z.im| := by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right hb hb0
    have hlX : l ≤ X := hle.trans hLX
    have hz₀pos : 0 < z₀.re := by linarith
    rcases le_total (1 / 2) z.re with hhalf | hhalf
    · refine mobius_lt_of_bounds (c₁ := 2 * X ^ 2) (c₂ := 2 * X ^ 2) hl0 hzpos hz₀pos ?_ ?_ ?_
      · have h1 := mul_le_mul_of_nonneg_left hb hX0.le
        have h2 := mul_le_mul_of_nonneg_left hhalf (sq_nonneg X)
        linarith [sq X]
      · have h1 : l ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hl0.le hlX 2
        have h2 := mul_le_mul_of_nonneg_left hhalf (sq_nonneg X)
        linarith
      · have h1 : X ^ 2 ≤ X * (1 / 10000) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left hXs hX0.le
        linarith
    · refine mobius_lt_of_bounds (c₁ := 144 * ((1 + Real.log d) * X)) (c₂ := 72 * l)
        hl0 hzpos hz₀pos ?_ ?_ ?_
      · have h1 : X * |z.im| ≤ X * (4 * ((1 + Real.log d) * 36) * z.re) :=
          mul_le_mul_of_nonneg_left (by linarith) hX0.le
        have h2 : X * (4 * ((1 + Real.log d) * 36) * z.re) =
            144 * ((1 + Real.log d) * X) * z.re := by ring
        linarith
      · have h1 : l * l ≤ l * (72 * z.re) := mul_le_mul_of_nonneg_left (by linarith) hl0.le
        have h2 : l * (72 * z.re) = 72 * l * z.re := by ring
        rw [sq]
        linarith
      · linarith
  have hzex : ∀ lam : ℂ, (pencilPoly W).IsRoot lam →
      ∃ z : ℂ, z + (l : ℂ) ≠ 0 ∧ lam = (z - l) / (z + l) := fun lam hlam =>
    exists_z_of_pencil hW hl0 lam ((pencilPoly_isRoot hdiag0 lam).1 hlam)
  have hmain := dichotomy (d := d) hlow0 hprod0 hl0 hid hzex
    (by linarith : 0 < a - ε / 10) hother htrM (by linarith [hle.trans hLX] : l < a - ε / 10)
  constructor
  · intro hlt
    exact hmain.1 (hdisc.1 hlt)
  · intro hlt
    exact hmain.2 (hdisc.2 hlt) hdiscsmall

/-- The form asked for in the note: one absolute constant `C`, with `Ã`, `ẽ` functions of
`(Λ⁻, Q)`. -/
theorem lemma_six_b :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (W P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (i₁ i₂ : Fin d)
      (ε : ℝ) (hW : W.PosDef), 0 < d → Pᵀ * P = 1 → P * Pᵀ = 1 →
      W = P * Matrix.diagonal e * Pᵀ → (∀ i, 0 < e i) → i₁ ≠ i₂ → e i₁ ≤ e i₂ →
      0 < ε → ε < 1 / 4 → (∀ i, i ≠ i₁ → i ≠ i₂ → ε ≤ 1 - e i₂ / e i) →
      (∀ i, 1 / 2 ≤ W i i) → (∀ i, hW.isHermitian.eigenvalues i ≤ 36) →
      |W.trace / d - 1| ≤ 1 / 100 → X0 P e i₁ (e i₂) ≤ 1 / 10000 / (1 + Real.log d) →
      X0 P e i₁ (e i₂) ≤ ε / 100 → 1 - e i₁ / e i₂ ≤ 8 * X0 P e i₁ (e i₂) →
      ∀ E : ℝ, E = C * (|Spart P (deflated P e i₁ (e i₂)) i₁ i₁| +
          |Spart P (deflated P e i₁ (e i₂)) i₂ i₂| + |Spart P (deflated P e i₁ (e i₂)) i₁ i₂| +
          e i₂ + ((deflated P e i₁ (e i₂)).trace / d - 1) ^ 2 + X0 P e i₁ (e i₂) ^ 2 / ε) →
        (1 - e i₁ / e i₂ < 2 * Atilde P e i₁ i₂ (e i₂) - E → NonrealPoly (pencilPoly W)) ∧
        (2 * Atilde P e i₁ i₂ (e i₂) + E < 1 - e i₁ / e i₂ → GoodPoly (pencilPoly W)) := by
  refine ⟨20, by norm_num, ?_⟩
  intro d W P e i₁ i₂ ε hW hd hP hP' hWP he h12 hle hε hε4 hthird hdiag hnorm htr hX hXε hgap E hE
  rw [hE]
  exact two_cluster hd hW hP hP' hWP he h12 hle hε hε4 hthird hdiag hnorm htr hX hXε hgap

end B301Sharp

#check @B301Sharp.lemma_six_b
#print axioms B301Sharp.two_cluster
#print axioms B301Sharp.lemma_six_b
#print axioms B301Sharp.Atilde_update
#print axioms B301Sharp.etilde_update
