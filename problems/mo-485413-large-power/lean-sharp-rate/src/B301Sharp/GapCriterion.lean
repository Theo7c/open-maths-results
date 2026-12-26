/- Lemma 6(a) of the sharp-rate note, deterministic: a relative gap larger than `8 X₀` forces a
simple dominant real eigenvalue. The diagonal enters only through `D - (tr W/d) I`, seen in the
eigenbasis of `W`, and not through `max |D_ii - 1|` as in `B301.criterion`. `X₀` does not depend on
the smallest eigenvalue. -/
import B301.Final

open Matrix Finset B301
open scoped BigOperators

namespace B301Sharp

variable {d : ℕ}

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

/-- `Q = l T(W) + l (tr W/d)`. -/
lemma Qmat_eq_Tmat {W : Matrix (Fin d) (Fin d) ℝ} (hW : Wᵀ = W) (l : ℝ) :
    Qmat W l = l • Tmat W + (W.trace / d * l) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Qmat_eq W hW, Tmat, smul_sub, smul_smul, mul_comm l (W.trace / d), sub_add_cancel]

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

/-! ### The two eigenvalue statements -/

section Core

variable {W P : Matrix (Fin d) (Fin d) ℝ} {e : Fin d → ℝ} {i₀ : Fin d} {l δ ξ : ℝ}

/-- `ξ` bounds the form of `l T(W)` relative to `W`. -/
lemma form_bound (hP' : P * Pᵀ = 1) (hWP : W = P * Matrix.diagonal e * Pᵀ) (he : ∀ i, 0 < e i)
    (hl : 0 < l) (hξ : √(xiSq P e l W) ≤ ξ) (x y : Fin d → ℂ) {S : ℝ} (hS : 0 ≤ S)
    (hx : (sesq W x x).re = S) (hy : (sesq W y y).re = S) :
    ‖sesq (l • Tmat W) x y‖ ≤ ξ * S := by
  have hs : sesq (Tmat W) x y = sesq (Pᵀ * Tmat W * P) (detCo P x) (detCo P y) := by
    rw [← det_sesq_conj]
    congr 1
    calc Tmat W = (P * Pᵀ) * Tmat W * (P * Pᵀ) := by rw [hP', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hc := det_cauchy (Pᵀ * Tmat W * P) e (fun i => (e i)⁻¹) he (fun i => inv_pos.2 (he i))
    (fun i => inv_mul_cancel₀ (he i).ne') (detCo P x) (detCo P y)
  rw [det_sesq_W hWP, Complex.ofReal_re] at hx hy
  rw [← hs, hx, hy] at hc
  have hxi : xiSq P e l W = l ^ 2 * ∑ i, ∑ j, (e i)⁻¹ * (Pᵀ * Tmat W * P) i j * (e j)⁻¹ *
      (Pᵀ * Tmat W * P) i j := by
    unfold xiSq
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h1 : (l * ‖sesq (Tmat W) x y‖) ^ 2 ≤ xiSq P e l W * S ^ 2 := by
    rw [hxi, mul_pow, mul_assoc, sq S]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg l)
  have h0 : 0 ≤ xiSq P e l W := by
    unfold xiSq
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (div_nonneg hl.le (he i).le) (div_nonneg hl.le (he j).le)) (sq_nonneg _)
  rw [det_sesq_smul_mat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  calc l * ‖sesq (Tmat W) x y‖ ≤ √(xiSq P e l W * S ^ 2) := Real.le_sqrt_of_sq_le h1
    _ = √(xiSq P e l W) * S := by rw [Real.sqrt_mul h0, Real.sqrt_sq hS]
    _ ≤ ξ * S := mul_le_mul_of_nonneg_right hξ hS

/-- `det_segment` with the shift `c` in place of `l` and a general perturbation `F`. -/
lemma segment (hW : W.PosDef) (hP : Pᵀ * P = 1) (hP' : P * Pᵀ = 1)
    (hWP : W = P * Matrix.diagonal e * Pᵀ) {F : Matrix (Fin d) (Fin d) ℝ} {c τ : ℝ}
    (hF : ∀ (x y : Fin d → ℂ) (S : ℝ), 0 ≤ S → (sesq W x x).re = S → (sesq W y y).re = S →
      ‖sesq F x y‖ ≤ ξ * S) (hτ : ξ < τ) (x : ℝ) (ε : Fin d → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hx : ∀ i, τ * e i ≤ ε i * (x * e i - c)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin d → ℝ, y ≠ 0 →
      ((x • W - c • (1 : Matrix (Fin d) (Fin d) ℝ)) + t • F) *ᵥ y ≠ 0 := by
  intro t ht y hy hz
  let yc : Fin d → ℂ := fun i => (y i : ℂ)
  have hyc : yc ≠ 0 := det_ofReal_ne_zero hy
  let a : Fin d → ℂ := detCo P yc
  let y' : Fin d → ℂ := cx P *ᵥ fun i => (ε i : ℂ) * a i
  have hy' : detCo P y' = fun i => (ε i : ℂ) * a i := det_co_back hP _
  let S : ℝ := ∑ i, e i * ‖a i‖ ^ 2
  have hSy : (sesq W yc yc).re = S := by
    have h1 := congrArg Complex.re (det_sesq_W hWP yc)
    rw [Complex.ofReal_re] at h1
    exact h1
  have hSy' : (sesq W y' y').re = S := by
    rw [det_sesq_W hWP, Complex.ofReal_re, hy']
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ‖(ε i : ℂ) * a i‖ ^ 2 = ‖a i‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hε i, one_mul]
    exact congrArg (e i * ·) h1
  have hSpos : 0 < S := by
    obtain ⟨r, hr, hr'⟩ := det_posDef_sesq hW hyc
    rw [hr', Complex.ofReal_re] at hSy
    rw [← hSy]
    exact hr
  have hM : sesq (x • W - c • (1 : Matrix (Fin d) (Fin d) ℝ)) y' yc =
      ((∑ i, ε i * (x * e i - c) * ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    rw [det_shift_eq hP' hWP, det_sesq_conj, det_sesq_diagonal, hy', Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : star ((ε i : ℂ) * a i) * a i = (ε i : ℂ) * ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
      have h2 : star (ε i : ℂ) = (ε i : ℂ) := Complex.conj_ofReal _
      rw [star_mul', h2, mul_assoc, det_star_mul]
    have h3 : ((x * e i - c : ℝ) : ℂ) * (star ((ε i : ℂ) * a i) * a i) =
        ((ε i * (x * e i - c) * ‖a i‖ ^ 2 : ℝ) : ℂ) := by
      rw [h1, Complex.ofReal_mul (ε i * (x * e i - c)), Complex.ofReal_mul (ε i)]
      ring
    exact h3
  have hzc : cx ((x • W - c • (1 : Matrix (Fin d) (Fin d) ℝ)) + t • F) *ᵥ yc = 0 := by
    funext i
    have h1 := det_cx_mulVec_ofReal
      ((x • W - c • (1 : Matrix (Fin d) (Fin d) ℝ)) + t • F) y i
    rw [hz, Pi.zero_apply, Complex.ofReal_zero] at h1
    exact h1
  have h0 : sesq ((x • W - c • (1 : Matrix (Fin d) (Fin d) ℝ)) + t • F) y' yc = 0 := by
    unfold sesq
    rw [hzc, dotProduct_zero]
  rw [det_sesq_add_mat, det_sesq_smul_mat] at h0
  have hnorm : ‖sesq (x • W - c • (1 : Matrix (Fin d) (Fin d) ℝ)) y' yc‖ ≤ ξ * S := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hF y' yc S hSpos.le hSy' hSy)
  rw [hM, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hlow : τ * S ≤ ∑ i, ε i * (x * e i - c) * ‖a i‖ ^ 2 := by
    change τ * ∑ i, e i * ‖a i‖ ^ 2 ≤ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx i) (sq_nonneg _)
  have h5 := mul_lt_mul_of_pos_right hτ hSpos
  linarith [le_abs_self (∑ i, ε i * (x * e i - c) * ‖a i‖ ^ 2)]

/-- A real eigenvalue within `τ` of `μ = tr W/d`, for any `τ > ξ` with `2τ ≤ μδ`. -/
lemma real_root (hW : W.PosDef) (hP : Pᵀ * P = 1) (hP' : P * Pᵀ = 1)
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (he : ∀ i, 0 < e i) (hi : e i₀ = l)
    (hg : ∀ i, i ≠ i₀ → l ≤ (1 - δ) * e i) (hδ : 0 ≤ δ) (hμ : 0 ≤ W.trace / d)
    (hξ : √(xiSq P e l W) ≤ ξ) {τ : ℝ} (hτ0 : 0 < τ) (hτ : ξ < τ) (h2 : 2 * τ ≤ W.trace / d * δ) :
    ∃ z₁ : ℝ, |z₁ - W.trace / d| < τ ∧
      ∃ u : Fin d → ℝ, u ≠ 0 ∧ (z₁ • W - Qmat W l) *ᵥ u = 0 := by
  have hl : 0 < l := hi ▸ he i₀
  set μ := W.trace / d with hμd
  have hQ := Qmat_eq_Tmat (det_transpose_eq hW) l
  rw [← hμd] at hQ
  have hF : ∀ (x y : Fin d → ℂ) (S : ℝ), 0 ≤ S → (sesq W x x).re = S → (sesq W y y).re = S →
      ‖sesq ((μ * l) • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l) x y‖ ≤ ξ * S := by
    intro x y S hS hx hy
    have h1 : (μ * l) • (1 : Matrix (Fin d) (Fin d) ℝ) - Qmat W l =
        (-1 : ℝ) • (l • Tmat W) := by
      rw [hQ, neg_one_smul]
      abel
    rw [h1, det_sesq_smul_mat, norm_mul, Complex.norm_real, norm_neg, norm_one, one_mul]
    exact form_bound hP' hWP he hl hξ x y hS hx hy
  have hle : ∀ i, l ≤ e i := fun i => by
    by_cases hii : i = i₀
    · rw [hii, hi]
    · have h1 := hg i hii
      have h3 := mul_nonneg hδ (he i).le
      linarith
  have hup : 0 < ((μ + τ) • W - Qmat W l).det := by
    have hfac : ∀ i, τ * e i ≤ (μ + τ) * e i - μ * l := fun i => by
      have h1 := mul_le_mul_of_nonneg_left (hle i) hμ
      linarith
    have hprod := det_mul_det_pos _ _ (segment hW hP hP' hWP hF hτ (μ + τ) (fun _ => 1)
      (fun _ => one_pow 2) (fun i => by rw [one_mul]; exact hfac i))
    rw [sub_add_sub_cancel, det_shift_det hP' hWP] at hprod
    have hpos : 0 < ∏ i, ((μ + τ) * e i - μ * l) := Finset.prod_pos fun i _ =>
      lt_of_lt_of_le (mul_pos hτ0 (he i)) (hfac i)
    exact (mul_pos_iff_of_pos_left hpos).1 hprod
  have hdown : ((μ - τ) • W - Qmat W l).det < 0 := by
    have hfac : ∀ i, i ≠ i₀ → τ * e i ≤ (μ - τ) * e i - μ * l := fun i hii => by
      have h1 := mul_le_mul_of_nonneg_left (hg i hii) hμ
      have h3 := mul_le_mul_of_nonneg_right h2 (he i).le
      linarith
    have hfac0 : (μ - τ) * e i₀ - μ * l = -(τ * e i₀) := by
      rw [hi]
      ring
    have hprod := det_mul_det_pos _ _ (segment hW hP hP' hWP hF hτ (μ - τ)
      (fun i => if i = i₀ then -1 else 1)
      (fun i => by by_cases hii : i = i₀ <;> simp [hii])
      (fun i => by
        by_cases hii : i = i₀
        · rw [hii, if_pos rfl, hfac0]
          linarith
        · rw [if_neg hii, one_mul]
          exact hfac i hii))
    rw [sub_add_sub_cancel, det_shift_det hP' hWP] at hprod
    have hneg : ∏ i, ((μ - τ) * e i - μ * l) < 0 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (μ - τ) * e i - μ * l)
        (Finset.mem_univ i₀)]
      refine mul_neg_of_neg_of_pos ?_ (Finset.prod_pos fun i hiE => ?_)
      · change (μ - τ) * e i₀ - μ * l < 0
        rw [hfac0]
        linarith [mul_pos hτ0 (he i₀)]
      · exact lt_of_lt_of_le (mul_pos hτ0 (he i)) (hfac i (Finset.ne_of_mem_erase hiE))
    by_contra hcon
    have h1 := mul_nonpos_of_nonpos_of_nonneg hneg.le (not_lt.1 hcon)
    linarith
  have hcont : Continuous fun x : ℝ => (x • W - Qmat W l).det :=
    ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
  have hmem : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => (x • W - Qmat W l).det) (μ - τ))
      ((fun x : ℝ => (x • W - Qmat W l).det) (μ + τ)) := ⟨hdown, hup⟩
  obtain ⟨z₁, hz, hz0⟩ := intermediate_value_Ioo (by linarith : μ - τ ≤ μ + τ)
    hcont.continuousOn hmem
  have hz0' : (z₁ • W - Qmat W l).det = 0 := hz0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz0'
  exact ⟨z₁, abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩, u, hu, hu0⟩

/-- Every other eigenvalue `z`: position of its real part, size of its imaginary part. -/
lemma other_root (hW : W.PosDef) (hP' : P * Pᵀ = 1)
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (he : ∀ i, 0 < e i) (hi : e i₀ = l)
    (hg : ∀ i, i ≠ i₀ → l ≤ (1 - δ) * e i) (hδ : 0 ≤ δ) (hμ : 0 ≤ W.trace / d)
    (hξ : √(xiSq P e l W) ≤ ξ) {k w m : ℝ} (hm : 0 < m) (hmW : ∀ i, m ≤ W i i) (hw : 0 < w)
    (hwW : ∀ y, (sesq W y y).re ≤ w * nsq y)
    (hK : ∀ y, ‖sesq (skewK W) y y‖ ≤ k * nsq y)
    {z₁ : ℝ} {z : ℂ} (hne : z ≠ (z₁ : ℂ))
    {u : Fin d → ℝ} (hu : u ≠ 0) (hu0 : (z₁ • W - Qmat W l) *ᵥ u = 0)
    {y : Fin d → ℂ} (hy : y ≠ 0) (hy0 : (z • cx W - cx (Qmat W l)) *ᵥ y = 0) :
    0 < z.re ∧ z.re + z₁ ≤ W.trace / d * (2 - δ) + 2 * ξ ∧ |z.im| ≤ ξ ∧
      m * |z.im| ≤ 2 * k * z.re ∧ m * l ≤ w * z.re := by
  have hl : 0 < l := hi ▸ he i₀
  obtain ⟨u', y', hu1, hy1, huy, hQu, hQy⟩ :=
    exists_orthogonal_rayleigh hW (Qmat W l) z₁ z hne u hu hu0 y hy hy0
  have hsym := det_transpose_eq hW
  have hu1' : (sesq W u' u').re = 1 := by rw [hu1, Complex.one_re]
  have hy1' : (sesq W y' y').re = 1 := by rw [hy1, Complex.one_re]
  set μ := W.trace / d with hμd
  have hQ := Qmat_eq_Tmat hsym l
  rw [← hμd] at hQ
  have hval : ∀ v, sesq (Qmat W l) v v = sesq (l • Tmat W) v v + ((μ * l * nsq v : ℝ) : ℂ) := by
    intro v
    rw [hQ, det_sesq_add_mat, det_sesq_smul_mat (μ * l), det_sesq_one_self,
      Complex.ofReal_mul (μ * l)]
  have hfu := form_bound hP' hWP he hl hξ u' u' zero_le_one hu1' hu1'
  have hfy := form_bound hP' hWP he hl hξ y' y' zero_le_one hy1' hy1'
  rw [mul_one] at hfu hfy
  -- Bessel and the gap
  have hpair : l * (nsq u' + nsq y') ≤ 2 - δ := by
    have e1 : ∑ i, e i * ‖detCo P u' i‖ ^ 2 = 1 := by
      rw [det_sesq_W hWP, Complex.ofReal_re] at hu1'
      exact hu1'
    have e2 : ∑ i, e i * ‖detCo P y' i‖ ^ 2 = 1 := by
      rw [det_sesq_W hWP, Complex.ofReal_re] at hy1'
      exact hy1'
    have e12 : ∑ i, (e i : ℂ) * (star (detCo P u' i) * detCo P y' i) = 0 := by
      have h3 := det_sesq_conj P (Matrix.diagonal e) u' y'
      rw [← hWP, det_sesq_diagonal, huy] at h3
      exact h3.symm
    have hB := det_bessel e (fun i => (he i).le) _ _ e1 e2 e12 i₀
    have g1 := det_gap_sum hi hg (detCo P u')
    have g2 := det_gap_sum hi hg (detCo P y')
    rw [e1, det_nsq_co hP'] at g1
    rw [e2, det_nsq_co hP'] at g2
    have hB' := mul_le_mul_of_nonneg_left hB hδ
    linarith
  have hzre : z.re = l * ∑ i, W i i * ‖y' i‖ ^ 2 := by
    rw [← (det_Q_self W hsym l y').1, hQy]
  have hzim : z.im = 2 * l * (sesq (skewK W) y' y').im := by
    rw [← (det_Q_self W hsym l y').2, hQy]
  have hre : z.re = (sesq (l • Tmat W) y' y').re + μ * l * nsq y' := by
    rw [← hQy, hval, Complex.add_re, Complex.ofReal_re]
  have him : z.im = (sesq (l • Tmat W) y' y').im := by
    rw [← hQy, hval, Complex.add_im, Complex.ofReal_im, add_zero]
  have hz₁ : z₁ = (sesq (l • Tmat W) u' u').re + μ * l * nsq u' := by
    have h1 := congrArg Complex.re hQu
    rw [hval, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at h1
    exact h1.symm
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
  have hk : 0 ≤ k := by
    have h1 := (norm_nonneg _).trans (hK y')
    exact nonneg_of_mul_nonneg_left h1 hN
  refine ⟨lt_of_lt_of_le (mul_pos hl (mul_pos hm hN)) hlow, ?_, ?_, ?_, ?_⟩
  · have h1 := (Complex.re_le_norm _).trans hfu
    have h2 := (Complex.re_le_norm _).trans hfy
    have h3 := mul_le_mul_of_nonneg_left hpair hμ
    rw [hre, hz₁]
    linarith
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

/-- The criterion with general constants. The gap `δ` is compared with `4ξ` only; the bound `k` on
the skew part appears only in the second, constant-size condition. -/
theorem gap_criterion (hW : W.PosDef) (hP : Pᵀ * P = 1) (hP' : P * Pᵀ = 1)
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (he : ∀ i, 0 < e i) (hi : e i₀ = l)
    (hg : ∀ i, i ≠ i₀ → l ≤ (1 - δ) * e i) (hδ : 0 ≤ δ) (hμ : 0 ≤ W.trace / d)
    (hξ : √(xiSq P e l W) ≤ ξ) {k w m : ℝ} (hk : 0 ≤ k) (hm : 0 < m) (hmW : ∀ i, m ≤ W i i)
    (hmw : m ≤ w)
    (hwW : ∀ y, (sesq W y y).re ≤ w * nsq y)
    (hK : ∀ y, ‖sesq (skewK W) y y‖ ≤ k * nsq y)
    (h1 : 4 * ξ + 2 * ξ ^ 2 + 2 * l ^ 2 < W.trace / d * δ)
    (h2 : 1 / 2 + ξ + 2 * k * ξ / m + l * w / m < W.trace / d) : PencilDom W := by
  have hl : 0 < l := hi ▸ he i₀
  have hw : 0 < w := hm.trans_le hmw
  have hξ0 : 0 ≤ ξ := (Real.sqrt_nonneg _).trans hξ
  set μ := W.trace / d with hμd
  obtain ⟨τ, hτ, hτ2⟩ : ∃ τ, ξ < τ ∧ τ < min ((μ * δ - 2 * ξ - 2 * ξ ^ 2 - 2 * l ^ 2) / 2)
      (μ - 1 / 2 - 2 * k * ξ / m - l * w / m) :=
    exists_between (lt_min (by linarith) (by linarith))
  have ha1 := hτ2.trans_le (min_le_left _ _)
  have ha2 := hτ2.trans_le (min_le_right _ _)
  obtain ⟨z₁, hz₁, u, hu, hu0⟩ := real_root hW hP hP' hWP he hi hg hδ hμ hξ
    (hξ0.trans_lt hτ) hτ (by nlinarith [sq_nonneg ξ, sq_nonneg l])
  have hzlow : μ - τ < z₁ := by linarith [(abs_lt.1 hz₁).1]
  have hlw : l ≤ l * w / m := by
    rw [le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left hmw hl.le
  have hkm : 0 ≤ 2 * k * ξ / m := by positivity
  have hlz : l < z₁ := by linarith
  have hz0 : 0 < z₁ := hl.trans hlz
  have hq : 0 < z₁ + l := by linarith
  have hqC : (z₁ : ℂ) + (l : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨(z₁ - l) / (z₁ + l), div_pos (by linarith) hq, (div_lt_one hq).2 (by linarith), ?_, ?_⟩
  · push_cast
    refine (pencil_iff hl.ne' (z₁ : ℂ) hqC).2 ⟨fun i => (u i : ℂ), det_ofReal_ne_zero hu, ?_⟩
    exact det_eigen_cast (Qmat W l) z₁ u hu0
  · intro lam hlam hne
    obtain ⟨z, hz, rfl⟩ := exists_z_of_pencil hW hl lam hlam
    obtain ⟨y, hy, hy0⟩ := (pencil_iff hl.ne' z hz).1 hlam
    have hzz : z ≠ (z₁ : ℂ) := by
      rintro rfl
      exact hne (by push_cast; rfl)
    obtain ⟨ha, hsum, hb, hbk, hl2⟩ := other_root hW hP' hWP he hi hg hδ hμ hξ hm hmW hw hwW hK
      hzz hu hu0 hy hy0
    have hb2 : z.im ^ 2 ≤ ξ * |z.im| := by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    -- it is enough to find `c₁, c₂` with `b² ≤ c₁ a`, `l² ≤ c₂ a`, `a + c₁ + c₂ < z₁`
    have key : ∀ c₁ c₂ : ℝ, z.im ^ 2 ≤ c₁ * z.re → l ^ 2 ≤ c₂ * z.re → z.re + c₁ + c₂ < z₁ →
        ‖(z - l) / (z + l)‖ < (z₁ - l) / (z₁ + l) := by
      intro c₁ c₂ g1 g2 g3
      refine mobius_lt hl ha hlz ?_
      have g4 := mul_lt_mul_of_pos_left g3 ha
      have g5 : z.re ^ 2 + z.im ^ 2 + l ^ 2 < z.re * z₁ := by nlinarith
      have g6 := mul_lt_mul_of_pos_left g5 hz0
      nlinarith [mul_nonneg ha.le (sq_nonneg l)]
    rcases le_total (1 / 2) z.re with hhalf | hhalf
    · refine key (2 * ξ ^ 2) (2 * l ^ 2) ?_ ?_ (by linarith)
      · have g1 := mul_le_mul_of_nonneg_left hb hξ0
        have g2 := mul_le_mul_of_nonneg_left hhalf (sq_nonneg ξ)
        nlinarith
      · have g2 := mul_le_mul_of_nonneg_left hhalf (sq_nonneg l)
        linarith
    · refine key (2 * k * ξ / m) (l * w / m) ?_ ?_ (by linarith)
      · rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        have g1 := mul_le_mul_of_nonneg_left hbk hξ0
        have g2 := mul_le_mul_of_nonneg_right hb2 hm.le
        linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        have g1 := mul_le_mul_of_nonneg_left hl2 hl.le
        linarith

/-- Eigenvalue upper bound as a quadratic form bound. -/
lemma form_le_of_eigenvalues (hW : W.PosDef) {w : ℝ}
    (hw : ∀ i, hW.isHermitian.eigenvalues i ≤ w) (y : Fin d → ℂ) :
    (sesq W y y).re ≤ w * nsq y := by
  obtain ⟨P, -, hP', hWP⟩ := det_diagonalize hW.isHermitian
  rw [det_sesq_W hWP, Complex.ofReal_re, ← det_nsq_co hP' y]
  unfold nsq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)

/-- **Lemma 6(a) of the sharp-rate note** (with `36` for the norm bound `9`). `W` is positive
definite with orthonormal eigenvectors the columns of `P` and eigenvalues `e`; `e i₀` is the
smallest one, `l'` is at most all the others, and `e i₀ ≤ (1-δ) l'`. If `D ≥ 1/2`, `‖W‖ ≤ 36`,
`|tr W/d - 1| ≤ 1/100`, `X₀ ≤ 10⁻⁴/(1+log d)` and `8 X₀ < δ`, then the pencil has a simple real
eigenvalue in `(0,1)` that is strictly larger in modulus than all the others. -/
theorem pencilDom_of_gap (hd : 0 < d) (hW : W.PosDef) (hP : Pᵀ * P = 1) (hP' : P * Pᵀ = 1)
    (hWP : W = P * Matrix.diagonal e * Pᵀ) (he : ∀ i, 0 < e i) {l' : ℝ}
    (hgap : e i₀ ≤ (1 - δ) * l') (hl' : ∀ i, i ≠ i₀ → l' ≤ e i) (hl0 : 0 < l')
    (hdiag : ∀ i, 1 / 2 ≤ W i i) (hnorm : ∀ i, hW.isHermitian.eigenvalues i ≤ 36)
    (htr : |W.trace / d - 1| ≤ 1 / 100)
    (hX : X0 P e i₀ l' ≤ 1 / 10000 / (1 + Real.log d)) (hδ : 8 * X0 P e i₀ l' < δ) :
    PencilDom W := by
  set X := X0 P e i₀ l' with hXd
  have hlX : l' ≤ X := by
    rw [hXd, X0]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hX0 : 0 < X := hl0.trans_le hlX
  have hδ0 : 0 < δ := by linarith
  have hll : e i₀ ≤ l' := by nlinarith
  have hδ1 : δ < 1 := by
    by_contra h
    have h1 := mul_nonneg (by linarith : 0 ≤ δ - 1) hl0.le
    linarith [he i₀]
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hgX : (1 + Real.log d) * X ≤ 1 / 10000 := by
    rw [le_div_iff₀ (by linarith)] at hX
    linarith
  have hXs : X ≤ 1 / 10000 := by nlinarith [mul_nonneg hlog hX0.le]
  have hξ : √(xiSq P e (e i₀) W) ≤ X := by
    have h := xi_le_X0 hd hP hP' he hll hl'
    rwa [← hWP] at h
  obtain ⟨t1, t2⟩ := abs_le.1 htr
  have hX2 : X ^ 2 ≤ X * (1 / 10000) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hXs hX0.le
  have he2 : e i₀ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (he i₀).le (hll.trans hlX) 2
  have hμδ : 99 / 100 * δ ≤ W.trace / d * δ :=
    mul_le_mul_of_nonneg_right (by linarith) hδ0.le
  refine gap_criterion (l := e i₀) (δ := δ) (ξ := X) (k := (1 + Real.log d) * 36) (w := 36)
    (m := 1 / 2) hW hP hP' hWP he rfl (fun i hi => ?_) hδ0.le (by linarith) hξ
    (by positivity) (by norm_num) hdiag (by norm_num) (form_le_of_eigenvalues hW hnorm)
    (fin_skew_bound hd hW (by norm_num) hnorm) (by linarith) ?_
  · exact hgap.trans (mul_le_mul_of_nonneg_left (hl' i hi) (by linarith))
  · have h1 : 2 * ((1 + Real.log d) * 36) * X / (1 / 2) = 144 * ((1 + Real.log d) * X) := by ring
    have h2 : e i₀ * 36 / (1 / 2) = 72 * e i₀ := by ring
    rw [h1, h2]
    linarith

end Core

end B301Sharp

#check @B301Sharp.pencilDom_of_gap
#print axioms B301Sharp.pencilDom_of_gap
#print axioms B301Sharp.gap_criterion
#print axioms B301Sharp.X0_update
