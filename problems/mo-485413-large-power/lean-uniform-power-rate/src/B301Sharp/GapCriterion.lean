/- PORT to Lean 4.34.1 of `B301Sharp/GapCriterion.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Lemma 6(a) of the sharp-rate note, deterministic: a relative gap larger than `8 X₀` forces a
simple dominant real eigenvalue. The diagonal enters only through `D - (tr W/d) I`, seen in the
eigenbasis of `W`, and not through `max |D_ii - 1|` as in `B301.criterion`. `X₀` does not depend on
the smallest eigenvalue. -/
import Mathlib

open Matrix Finset
open scoped BigOperators

namespace B301Sharp

variable {d : ℕ}

/-- Lower triangular part WITH the diagonal; `low W = D + L`. -/
def low (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if j ≤ i then W i j else 0

lemma det_low_apply (W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    low W i j = if j ≤ i then W i j else 0 := rfl

/-- `K = (L - Lᵀ)/2`. -/
noncomputable def skewK (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ)⁻¹ • (low W - (low W)ᵀ)

/-! ### The matrix `T(W) = D + 2K - (tr W/d) I` -/

/-- `T(W) = D + 2K - (tr W/d) I`. -/
noncomputable def Tmat (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i => W i i) + (2 : ℝ) • skewK W -
    (W.trace / d) • (1 : Matrix (Fin d) (Fin d) ℝ)

lemma Tmat_apply (W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Tmat W i j = if i = j then W i i - W.trace / d else if j < i then W i j else -W j i := by
  have hK : skewK W i j = (2 : ℝ)⁻¹ * (low W i j - low W j i) := rfl
  have h : Tmat W i j = Matrix.diagonal (fun i => W i i) i j + 2 * skewK W i j -
      W.trace / d * (1 : Matrix (Fin d) (Fin d) ℝ) i j := rfl
  rw [h, hK, det_low_apply, det_low_apply]
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [if_neg (not_le.2 hij), if_pos hij.le, Matrix.diagonal_apply_ne _ hij.ne,
      Matrix.one_apply_ne hij.ne, if_neg hij.ne, if_neg (not_lt.2 hij.le)]
    ring
  · subst hij
    rw [if_pos le_rfl, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, if_pos rfl]
    ring
  · rw [if_pos hij.le, if_neg (not_le.2 hij), Matrix.diagonal_apply_ne _ hij.ne',
      Matrix.one_apply_ne hij.ne', if_neg hij.ne', if_pos hij]
    ring

lemma Tmat_add (M N : Matrix (Fin d) (Fin d) ℝ) : Tmat (M + N) = Tmat M + Tmat N := by
  ext i j
  rw [Matrix.add_apply, Tmat_apply, Tmat_apply, Tmat_apply, Matrix.trace_add]
  simp only [Matrix.add_apply]
  split_ifs <;> ring

/-! ### Frobenius sums -/

/-- `T` does not increase the Frobenius norm of a symmetric matrix. -/
lemma sum_sq_Tmat_le (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = M) :
    ∑ i, ∑ j, Tmat M i j ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set t := M.trace / d with ht
  have hs : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun hM i) j
  have hpt : ∀ i j, Tmat M i j ^ 2 = M i j ^ 2 + if i = j then t ^ 2 - 2 * t * M i i else 0 := by
    intro i j
    rw [Tmat_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      ring
    · rw [if_neg hij, if_neg hij]
      split_ifs
      · ring
      · rw [hs i j]
        ring
  have hsum : ∑ i, ∑ j, Tmat M i j ^ 2 =
      ∑ i, ∑ j, M i j ^ 2 + (d * t ^ 2 - 2 * t * M.trace) := by
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hS : M.trace = d * t := by
    rw [ht]
    field_simp
  rw [hsum, hS]
  nlinarith [mul_nonneg hd'.le (sq_nonneg t)]

lemma sum_sq_eq_trace (M : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i, ∑ j, M i j ^ 2 = (M * Mᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Orthogonal invariance of the Frobenius norm. -/
lemma sum_sq_conj {P : Matrix (Fin d) (Fin d) ℝ} (hP' : P * Pᵀ = 1)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i, ∑ j, (Pᵀ * M * P) i j ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [sum_sq_eq_trace, sum_sq_eq_trace]
  have h1 : (Pᵀ * M * P) * (Pᵀ * M * P)ᵀ = Pᵀ * (M * Mᵀ * P) := by
    calc (Pᵀ * M * P) * (Pᵀ * M * P)ᵀ = Pᵀ * M * (P * Pᵀ) * Mᵀ * P := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [hP', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc, hP', Matrix.mul_one]

/-- The triangle inequality for the Euclidean norm of a finite family. -/
lemma sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    √(∑ i ∈ s, (a i + b i) ^ 2) ≤ √(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, b i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ i ∈ s, a i * b i ≤ √(∑ i ∈ s, a i ^ 2) * √(∑ i ∈ s, b i ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)
  have h3 : ∑ i ∈ s, (a i + b i) ^ 2 =
      ∑ i ∈ s, a i ^ 2 + 2 * ∑ i ∈ s, a i * b i + ∑ i ∈ s, b i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [h3, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  linarith

/-- `ξ²`, where `ξ` is the Frobenius norm of `√(l/e_i) (Pᵀ T(W) P)_ij √(l/e_j)`. -/
noncomputable def xiSq (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (l : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i, ∑ j, l / e i * (l / e j) * (Pᵀ * Tmat W * P) i j ^ 2

/-- `W̃`: the eigenvalue at `i₀` is replaced by `l'`. -/
noncomputable def deflated (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (i₀ : Fin d) (l' : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := P * Matrix.diagonal (Function.update e i₀ l') * Pᵀ

/-- `X₀ = ξ̃ + l'`. -/
noncomputable def X0 (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (i₀ : Fin d) (l' : ℝ) : ℝ :=
  √(xiSq P (Function.update e i₀ l') l' (deflated P e i₀ l')) + l'

/-- `X₀` does not depend on the eigenvalue at `i₀`. -/
theorem X0_update (P : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) (i₀ : Fin d) (l' a : ℝ) :
    X0 P (Function.update e i₀ a) i₀ l' = X0 P e i₀ l' := by
  simp only [X0, deflated, Function.update_idem]

/-- Inequality (1) of the note: `ξ ≤ X₀`. -/
theorem xi_le_X0 (hd : 0 < d) {P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} {i₀ : Fin d}
    {l' : ℝ} (hP : Pᵀ * P = 1) (hP' : P * Pᵀ = 1) (he : ∀ i, 0 < e i) (hl : e i₀ ≤ l')
    (hl' : ∀ i, i ≠ i₀ → l' ≤ e i) :
    √(xiSq P e (e i₀) (P * Matrix.diagonal e * Pᵀ)) ≤ X0 P e i₀ l' := by
  have hl0 : 0 < l' := (he i₀).trans_le hl
  set e' := Function.update e i₀ l' with he'
  have he'i : e' i₀ = l' := Function.update_self ..
  have he'n : ∀ i, i ≠ i₀ → e' i = e i := fun i hi => Function.update_of_ne hi ..
  have hle' : ∀ i, l' ≤ e' i := fun i => by
    by_cases hi : i = i₀
    · rw [hi, he'i]
    · rw [he'n i hi]; exact hl' i hi
  set F : Fin d → ℝ := fun i => l' / e' i with hF
  have hF0 : ∀ i, 0 ≤ F i := fun i => div_nonneg hl0.le (hl0.le.trans (hle' i))
  have hF1 : ∀ i, F i ≤ 1 := fun i => (div_le_one (hl0.trans_le (hle' i))).2 (hle' i)
  have hEF : ∀ i, e i₀ / e i ≤ F i := fun i => by
    by_cases hi : i = i₀
    · simp only [hF, hi, he'i, div_self (he i₀).ne', div_self hl0.ne', le_refl]
    · simp only [hF, he'n i hi]
      exact div_le_div_of_nonneg_right hl (he i).le
  have hE0 : ∀ i, 0 ≤ e i₀ / e i := fun i => div_nonneg (he i₀).le (he i).le
  set N : Matrix (Fin d) (Fin d) ℝ := P * Matrix.diagonal (fun i => e i - e' i) * Pᵀ with hN
  have hsplit : P * Matrix.diagonal e * Pᵀ = deflated P e i₀ l' + N := by
    rw [deflated, hN, ← he', ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    congr 3
    funext i
    ring
  have hNs : Nᵀ = N := by
    rw [hN, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  set R := Pᵀ * Tmat (deflated P e i₀ l') * P with hR
  set Δ := Pᵀ * Tmat N * P with hΔ
  have hRR : Pᵀ * Tmat (P * Matrix.diagonal e * Pᵀ) * P = R + Δ := by
    rw [hsplit, Tmat_add, Matrix.mul_add, Matrix.add_mul]
  -- the correction has Frobenius norm at most `l'`
  have hΔle : ∑ i, ∑ j, Δ i j ^ 2 ≤ l' ^ 2 := by
    have h1 : Pᵀ * N * P = Matrix.diagonal fun i => e i - e' i := by
      calc Pᵀ * N * P = (Pᵀ * P) * Matrix.diagonal (fun i => e i - e' i) * (Pᵀ * P) := by
            rw [hN]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hP, Matrix.one_mul, Matrix.mul_one]
    have h2 : ∑ i, ∑ j, N i j ^ 2 = (e i₀ - l') ^ 2 := by
      rw [← sum_sq_conj hP' N, h1, Finset.sum_eq_single i₀, Finset.sum_eq_single i₀,
        Matrix.diagonal_apply_eq, he'i]
      · intro j _ hj
        rw [Matrix.diagonal_apply_ne _ hj.symm]
        ring
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq, he'n i hi]
          ring
        · rw [Matrix.diagonal_apply_ne _ hij]
          ring
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hΔ, sum_sq_conj hP']
    refine (sum_sq_Tmat_le hd hNs).trans ?_
    rw [h2]
    nlinarith [he i₀]
  have hG0 : ∀ p : Fin d × Fin d, 0 ≤ F p.1 * F p.2 := fun p => mul_nonneg (hF0 _) (hF0 _)
  have hsq : ∀ (p : Fin d × Fin d) (r : ℝ), (√(F p.1 * F p.2) * r) ^ 2 = F p.1 * F p.2 * r ^ 2 :=
    fun p r => by rw [mul_pow, Real.sq_sqrt (hG0 p)]
  have hmink := sqrt_sum_add_sq_le (Finset.univ : Finset (Fin d × Fin d))
    (fun p => √(F p.1 * F p.2) * R p.1 p.2) (fun p => √(F p.1 * F p.2) * Δ p.1 p.2)
  simp only [← mul_add, hsq] at hmink
  have hfirst : xiSq P e (e i₀) (P * Matrix.diagonal e * Pᵀ) ≤
      ∑ p : Fin d × Fin d, F p.1 * F p.2 * (R p.1 p.2 + Δ p.1 p.2) ^ 2 := by
    unfold xiSq
    rw [hRR, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hEF i) (hEF j) (hE0 j) (hF0 i)) (sq_nonneg _)
  have hsecond : ∑ p : Fin d × Fin d, F p.1 * F p.2 * R p.1 p.2 ^ 2 =
      xiSq P e' l' (deflated P e i₀ l') := by
    unfold xiSq
    rw [Fintype.sum_prod_type]
  have hthird : √(∑ p : Fin d × Fin d, F p.1 * F p.2 * Δ p.1 p.2 ^ 2) ≤ l' := by
    refine Real.sqrt_le_iff.2 ⟨hl0.le, le_trans ?_ hΔle⟩
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_of_le_one_left (sq_nonneg _) (mul_le_one₀ (hF1 i) (hF0 j) (hF1 j))
  rw [hsecond] at hmink
  unfold X0
  rw [← he']
  linarith [Real.sqrt_le_sqrt hfirst]

end B301Sharp
