/- Bridge C4 (replaces paper Lemma 5 (b)): `E S_ij² ≤ 27384 w² / d²` for fixed eigenvalues in
`[0, w]` and uniform eigenvectors (section 2 of C4-C5-PAPER-20261226.md). -/
import B301Sharp.HaarTwo
import B301Sharp.TwoCluster

open MeasureTheory ProbabilityTheory Finset Matrix B301
open scoped ENNReal BigOperators

namespace B301Sharp

variable {d : ℕ}

/-! ### Tools shared with C5 -/

/-- The mean over the rows outside `J`. -/
lemma exists_mean {I : Finset (Fin d)} (hI : I.Nonempty) {l : Fin d → ℝ} {w : ℝ}
    (h0 : ∀ k, 0 ≤ l k) (hw : ∀ k, l k ≤ w) :
    ∃ m : ℝ, ∑ k ∈ I, (l k - m) = 0 ∧ ∀ k, |l k - m| ≤ w := by
  have hn : (0 : ℝ) < I.card := Nat.cast_pos.2 hI.card_pos
  have hn' := hn.ne'
  set m : ℝ := (∑ k ∈ I, l k) / I.card with hm
  have hm1 : I.card * m = ∑ k ∈ I, l k := by
    rw [hm]
    field_simp
  have hm0 : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun k _ => h0 k) hn.le
  have hmw : m ≤ w := by
    rw [hm, div_le_iff₀ hn]
    refine (Finset.sum_le_sum fun k _ => hw k).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨m, ?_, fun k => abs_le.2 ⟨by linarith [h0 k], by linarith [hw k]⟩⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm1, sub_self]

/-- If `∑ x = 0`, a constant can be subtracted from the coefficients. -/
lemma split_mean (J : Finset (Fin d)) {x : Fin d → ℝ} (hx : ∑ k, x k = 0) (l : Fin d → ℝ)
    (m : ℝ) : ∑ k, l k * x k = ∑ k ∈ Jᶜ, (l k - m) * x k + ∑ k ∈ J, (l k - m) * x k := by
  rw [Finset.sum_compl_add_sum J]
  have h : ∀ k, l k * x k = (l k - m) * x k + m * x k := fun k => by ring
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_zero,
    add_zero]

lemma card_compl_ge {J : Finset (Fin d)} (hJ : J.card ≤ 2) : (d : ℝ) - 2 ≤ Jᶜ.card := by
  have h1 := Finset.card_add_card_compl J
  rw [Fintype.card_fin] at h1
  have h3 : d ≤ 2 + Jᶜ.card := by omega
  have h4 : (d : ℝ) ≤ 2 + (Jᶜ.card : ℝ) := by exact_mod_cast h3
  linarith

/-- The main part of a linear combination of the diagonal of `O Φ Oᵀ`. -/
lemma lin_two_le (hd : 4 ≤ d) {J : Finset (Fin d)} (hJc : J.card ≤ 2)
    {Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ} (hc : ∀ a b, Continuous fun O => Φ O a b)
    (hs : ∀ O, (Φ O)ᵀ = Φ O) (hJ : DepOn J Φ) {c : Fin d → ℝ} (h0 : ∑ k ∈ Jᶜ, c k = 0) {w : ℝ}
    (hw : ∀ k, |c k| ≤ w) :
    (d : ℝ) * ∫ O, (∑ k ∈ Jᶜ, c k * cj Φ O k k) ^ 2 ∂haarO d ≤
      4 * w ^ 2 * ∫ O, ∑ a, ∑ b, Φ O a b ^ 2 ∂haarO d := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hn := card_compl_ge hJc
  have hne : Jᶜ.Nonempty :=
    Finset.card_pos.1 (Nat.cast_pos.1 (by linarith : (0 : ℝ) < Jᶜ.card))
  have h1 := lin_two hc hs hJ hne h0
  have cc := continuous_cj hc
  have hβ : ∫ O, ∑ l ∈ Jᶜ, ∑ m ∈ Jᶜ, cj Φ O l m ^ 2 ∂haarO d ≤
      ∫ O, ∑ a, ∑ b, Φ O a b ^ 2 ∂haarO d :=
    integral_mono (int_cont (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun m _ =>
      (cc l m).pow 2)) (int_cont (continuous_finsetSum _ fun a _ => continuous_finsetSum _
        fun b _ => (hc a b).pow 2)) fun O => sum_sq_cj_le Φ O Jᶜ
  have hτ : 0 ≤ ∫ O, (∑ l ∈ Jᶜ, cj Φ O l l) ^ 2 ∂haarO d := integral_nonneg fun O => sq_nonneg _
  have hX : 0 ≤ ∫ O, (∑ k ∈ Jᶜ, c k * cj Φ O k k) ^ 2 ∂haarO d :=
    integral_nonneg fun O => sq_nonneg _
  have hβ0 : 0 ≤ ∫ O, ∑ a, ∑ b, Φ O a b ^ 2 ∂haarO d := integral_nonneg fun O =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : ∑ k ∈ Jᶜ, c k ^ 2 ≤ Jᶜ.card * w ^ 2 := by
    have h2 : ∀ k ∈ Jᶜ, c k ^ 2 ≤ w ^ 2 := fun k _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw k) 2
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hC0 : 0 ≤ ∑ k ∈ Jᶜ, c k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set n : ℝ := (Jᶜ.card : ℝ) with hnd
  set X := ∫ O, (∑ k ∈ Jᶜ, c k * cj Φ O k k) ^ 2 ∂haarO d with hXd
  set β := ∫ O, ∑ l ∈ Jᶜ, ∑ m ∈ Jᶜ, cj Φ O l m ^ 2 ∂haarO d with hβd
  set τ := ∫ O, (∑ l ∈ Jᶜ, cj Φ O l l) ^ 2 ∂haarO d with hτd
  set b := ∫ O, ∑ a, ∑ b, Φ O a b ^ 2 ∂haarO d with hbd
  set C := ∑ k ∈ Jᶜ, c k ^ 2 with hCd
  have hn2 : 2 ≤ n := by linarith
  have h2 : (n + 2) * (n - 1) * n * X ≤ n * w ^ 2 * (2 * n * b) := by
    rw [h1]
    have h3 : 2 * n * β - 2 * τ ≤ 2 * n * b := by
      have := mul_le_mul_of_nonneg_left hβ (by linarith : 0 ≤ 2 * n)
      linarith
    exact (mul_le_mul_of_nonneg_left h3 hC0).trans
      (mul_le_mul_of_nonneg_right hC (by positivity))
  have h4 : n * ((n + 2) * (n - 1) * X) ≤ n * (2 * n * (w ^ 2 * b)) := by
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_)) <;> ring
  have h5 := le_of_mul_le_mul_left h4 (by linarith : 0 < n)
  have hwb : 0 ≤ w ^ 2 * b := mul_nonneg (sq_nonneg w) hβ0
  have h6 : 2 * n * (w ^ 2 * b) ≤ 4 * (n - 1) * (w ^ 2 * b) :=
    mul_le_mul_of_nonneg_right (by linarith) hwb
  have h7 : (n - 1) * ((n + 2) * X) ≤ (n - 1) * (4 * w ^ 2 * b) := by
    refine le_trans (le_of_eq ?_) ((h5.trans h6).trans (le_of_eq ?_)) <;> ring
  have h8 := le_of_mul_le_mul_left h7 (by linarith : 0 < n - 1)
  exact (mul_le_mul_of_nonneg_right (by linarith : (d : ℝ) ≤ n + 2) hX).trans h8

lemma cj_diag (g : OGrp d → Fin d → ℝ) (O : OGrp d) (k m : Fin d) :
    cj (fun O => Matrix.diagonal (g O)) O k m = ∑ a, g O a *
      ((O : Matrix (Fin d) (Fin d) ℝ) k a * (O : Matrix (Fin d) (Fin d) ℝ) m a) := by
  unfold cj
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

lemma continuous_diag {g : OGrp d → Fin d → ℝ} (hg : ∀ a, Continuous fun O => g O a)
    (a b : Fin d) : Continuous fun O => (Matrix.diagonal (g O) : Matrix (Fin d) (Fin d) ℝ) a b := by
  by_cases h : a = b
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    exact hg a
  · simp only [Matrix.diagonal_apply_ne _ h]
    exact continuous_const

lemma sum_sq_diag (g : Fin d → ℝ) :
    ∑ a, ∑ b, (Matrix.diagonal g : Matrix (Fin d) (Fin d) ℝ) a b ^ 2 = ∑ a, g a ^ 2 := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [Matrix.diagonal_apply_eq]
  · intro b _ hb
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_pow two_ne_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- An entry of `W = Oᵀ Λ O`. -/
lemma W_apply (O : OGrp d) (l : Fin d → ℝ) (a b : Fin d) :
    ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal l *
      ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ) a b = ∑ k, l k *
        ((O : Matrix (Fin d) (Fin d) ℝ) k a * (O : Matrix (Fin d) (Fin d) ℝ) k b) := by
  rw [Matrix.transpose_transpose, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

lemma W_trace (O : OGrp d) (l : Fin d → ℝ) :
    ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal l *
      ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ).trace = ∑ k, l k := by
  rw [Matrix.transpose_transpose, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ogrp_right O,
    Matrix.one_mul, Matrix.trace_diagonal]

/-! ### Moments of one row -/

/-- `E (∑ q_a⁴)² ≤ 488 / d²`. -/
lemma four_sq (hd : 0 < d) (i : Fin d) : (d : ℝ) ^ 2 *
    ∫ O : OGrp d, (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4) ^ 2 ∂haarO d ≤ 488 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hi : ∀ a : Fin d, Integrable (fun O : OGrp d =>
      (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 8) (haarO d) := fun a =>
    int_cont ((continuous_entry i a).pow 8)
  have h1 : ∫ O : OGrp d, (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4) ^ 2 ∂haarO d ≤
      d * ∑ a, ∫ O : OGrp d, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 8 ∂haarO d := by
    rw [← integral_finsetSum _ fun a _ => hi a, ← integral_const_mul]
    refine integral_mono (int_cont ((continuous_finsetSum _ fun a _ =>
      (continuous_entry i a).pow 4).pow 2))
      ((integrable_finsetSum _ fun a _ => hi a).const_mul _) fun O => ?_
    have h4 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun a => (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4)
    rw [Finset.card_univ, Fintype.card_fin] at h4
    refine h4.trans (le_of_eq ?_)
    change (d : ℝ) * _ = (d : ℝ) * _
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : ∑ a, (d : ℝ) ^ 4 * ∫ O : OGrp d, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 8 ∂haarO d ≤
      d * 488 := by
    refine (Finset.sum_le_sum fun a _ => entry_eight i a).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum] at h2
  set X := ∑ a, ∫ O : OGrp d, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 8 ∂haarO d with hX
  have h3 : (d : ℝ) * ((d : ℝ) ^ 3 * X) ≤ d * 488 := by
    refine le_trans (le_of_eq ?_) h2
    ring
  have h4 := le_of_mul_le_mul_left h3 hd'
  have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (d : ℝ))
  refine h5.trans (le_trans (le_of_eq ?_) h4)
  ring

lemma continuous_four (i : Fin d) : Continuous fun O : OGrp d =>
    ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4 :=
  continuous_finsetSum _ fun a _ => (continuous_entry i a).pow 4

/-- `E ∑ q_a⁴ ≤ 245 / d`. -/
lemma four_one (hd : 0 < d) (i : Fin d) : (d : ℝ) *
    ∫ O : OGrp d, ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4 ∂haarO d ≤ 245 := by
  have c := continuous_four i
  have i2 : Integrable (fun O : OGrp d => (d : ℝ) ^ 2 / 2 *
      (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4) ^ 2) (haarO d) :=
    (int_cont (c.pow 2)).const_mul _
  have h1 := integral_mono ((int_cont c).const_mul (d : ℝ)) (i2.add (integrable_const (1 / 2 : ℝ)))
    fun O => (by
      change (d : ℝ) * _ ≤ (d : ℝ) ^ 2 / 2 * _ ^ 2 + 1 / 2
      nlinarith [sq_nonneg ((d : ℝ) * (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4) - 1)])
  have h2 : ∫ O : OGrp d, ((d : ℝ) ^ 2 / 2 *
      (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4) ^ 2 + 1 / 2) ∂haarO d = (d : ℝ) ^ 2 / 2 *
      ∫ O : OGrp d, (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4) ^ 2 ∂haarO d + 1 / 2 := by
    rw [integral_add i2 (integrable_const _), integral_const_mul]
    simp
  have h3 : (d : ℝ) * ∫ O : OGrp d, ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4 ∂haarO d ≤
      (d : ℝ) ^ 2 / 2 * ∫ O : OGrp d,
        (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4) ^ 2 ∂haarO d + 1 / 2 := by
    rw [← h2, ← integral_const_mul]
    exact h1
  have h4 := four_sq hd i
  linarith

/-! ### The matrix `S` -/

/-- The diagonal weights `q_i(a) q_j(a) - δ_ij / d`. -/
noncomputable def gS (i j : Fin d) (O : OGrp d) (a : Fin d) : ℝ :=
  (O : Matrix (Fin d) (Fin d) ℝ) i a * (O : Matrix (Fin d) (Fin d) ℝ) j a -
    (if i = j then 1 else 0) / d

noncomputable def phiS (i j : Fin d) (O : OGrp d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (gS i j O)

lemma continuous_gS (i j a : Fin d) : Continuous fun O => gS i j O a :=
  ((continuous_entry i a).mul (continuous_entry j a)).sub continuous_const

lemma continuous_phiS (i j a b : Fin d) : Continuous fun O => phiS i j O a b :=
  continuous_diag (continuous_gS i j) a b

lemma phiS_symm (i j : Fin d) (O : OGrp d) : (phiS i j O)ᵀ = phiS i j O :=
  Matrix.diagonal_transpose _

lemma phiS_dep (i j : Fin d) : DepOn ({i, j} : Finset (Fin d)) (phiS i j) := by
  intro O O' h
  unfold phiS
  congr 1
  funext a
  unfold gS
  rw [h i (by simp) a, h j (by simp) a]

/-- `S_ij = ∑_k ℓ_k x_k`. -/
theorem S_eq (hd : 0 < d) (O : OGrp d) (l : Fin d → ℝ) (i j : Fin d) :
    Spart (O : Matrix (Fin d) (Fin d) ℝ)ᵀ ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal l *
      ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ) i j = ∑ k, l k * cj (phiS i j) O k k := by
  set W := (O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal l *
      ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ with hW
  set δ : ℝ := if i = j then 1 else 0 with hδ
  have h1 : Matrix.diagonal (fun a => W a a) -
      (W.trace / d) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal fun a => W a a - W.trace / d := by
    ext a b
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : a = b
    · subst h
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h,
        mul_zero, sub_zero]
  have h2 : Spart (O : Matrix (Fin d) (Fin d) ℝ)ᵀ W i j = ∑ a, (W a a - W.trace / d) *
      ((O : Matrix (Fin d) (Fin d) ℝ) i a * (O : Matrix (Fin d) (Fin d) ℝ) j a) := by
    unfold Spart
    rw [h1, Matrix.transpose_transpose]
    exact cj_diag (fun _ a => W a a - W.trace / d) O i j
  have h3 : ∑ a, (W a a - W.trace / d) *
      ((O : Matrix (Fin d) (Fin d) ℝ) i a * (O : Matrix (Fin d) (Fin d) ℝ) j a) =
      ∑ a, W a a * ((O : Matrix (Fin d) (Fin d) ℝ) i a * (O : Matrix (Fin d) (Fin d) ℝ) j a) -
        (∑ k, l k) / d * δ := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, row_dot O i j, hW, W_trace]
    try rfl
  have h4 : ∀ k, cj (phiS i j) O k k = ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a *
      (O : Matrix (Fin d) (Fin d) ℝ) j a * ((O : Matrix (Fin d) (Fin d) ℝ) k a *
        (O : Matrix (Fin d) (Fin d) ℝ) k a) - δ / d := by
    intro k
    have h5 : cj (phiS i j) O k k = _ := cj_diag (gS i j) O k k
    rw [h5]
    simp only [gS, sub_mul, Finset.sum_sub_distrib]
    have h6 := row_dot O k k
    rw [if_pos rfl] at h6
    rw [← Finset.mul_sum, h6, mul_one]
    try rfl
  rw [h2, h3]
  simp only [h4, mul_sub, Finset.sum_sub_distrib]
  have h7 : ∑ a, W a a * ((O : Matrix (Fin d) (Fin d) ℝ) i a *
      (O : Matrix (Fin d) (Fin d) ℝ) j a) = ∑ k, l k * ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a *
      (O : Matrix (Fin d) (Fin d) ℝ) j a * ((O : Matrix (Fin d) (Fin d) ℝ) k a *
        (O : Matrix (Fin d) (Fin d) ℝ) k a) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hW, W_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h7, ← Finset.sum_mul]
  ring

lemma sum_phiS (hd : 0 < d) (O : OGrp d) (i j : Fin d) : ∑ k, cj (phiS i j) O k k = 0 := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [sum_cj]
  unfold phiS
  rw [Matrix.trace_diagonal]
  unfold gS
  rw [Finset.sum_sub_distrib, row_dot O i j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp <;> ring

/-- `d ‖Φ‖² ≤ 492` on average. -/
lemma phiS_norm (hd : 0 < d) (i j : Fin d) :
    (d : ℝ) * ∫ O, ∑ a, ∑ b, phiS i j O a b ^ 2 ∂haarO d ≤ 492 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hdn := hd'.ne'
  have ci : Integrable (fun O : OGrp d => ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4) (haarO d) :=
    int_cont (continuous_four i)
  have cj' : Integrable (fun O : OGrp d => ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4) (haarO d) :=
    int_cont (continuous_four j)
  have hp : ∀ O : OGrp d, ∑ a, ∑ b, phiS i j O a b ^ 2 ≤
      ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4 +
        ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4 + 2 / d := by
    intro O
    unfold phiS
    rw [sum_sq_diag]
    have h1 : ∀ a, gS i j O a ^ 2 ≤ (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4 +
        (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4 + 2 / (d : ℝ) ^ 2 := by
      intro a
      unfold gS
      set p := (O : Matrix (Fin d) (Fin d) ℝ) i a
      set q := (O : Matrix (Fin d) (Fin d) ℝ) j a
      have h2 : ((if i = j then (1 : ℝ) else 0) / d) ^ 2 ≤ 1 / (d : ℝ) ^ 2 := by
        rw [div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        split_ifs <;> norm_num
      have h3 : 2 / (d : ℝ) ^ 2 = 2 * (1 / (d : ℝ) ^ 2) := by ring
      rw [h3]
      nlinarith [sq_nonneg (p * q + (if i = j then (1 : ℝ) else 0) / d),
        sq_nonneg (p ^ 2 - q ^ 2)]
    refine (Finset.sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    field_simp
  have h1 : ∫ O : OGrp d, ∑ a, ∑ b, phiS i j O a b ^ 2 ∂haarO d ≤ _ :=
    integral_mono (int_cont (continuous_finsetSum _ fun a _ => continuous_finsetSum _
    fun b _ => (continuous_phiS i j a b).pow 2)) ((ci.add cj').add (integrable_const (2 / (d : ℝ))))
    hp
  have h2 : ∫ O : OGrp d, (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4 +
        ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4 + 2 / (d : ℝ)) ∂haarO d =
      ∫ O : OGrp d, ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4 ∂haarO d +
        ∫ O : OGrp d, ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4 ∂haarO d + 2 / d := by
    have i12 : Integrable (fun O : OGrp d => ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4 +
        ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4) (haarO d) := ci.add cj'
    rw [integral_add i12 (integrable_const _), integral_add ci cj']
    simp
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2.le) hd'.le
  have h4 := four_one hd i
  have h5 := four_one hd j
  have h6 : (d : ℝ) * (2 / d) = 2 := by field_simp
  rw [mul_add, mul_add, h6] at h3
  linarith

/-- The two exceptional rows. -/
lemma phiS_row (hd : 0 < d) {i j k : Fin d} (hk : k = i ∨ k = j) :
    (d : ℝ) ^ 2 * ∫ O, cj (phiS i j) O k k ^ 2 ∂haarO d ≤ 2931 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hdn := hd'.ne'
  have hp : ∀ O : OGrp d, cj (phiS i j) O k k ^ 2 ≤
      3 * (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4) ^ 2 +
        3 * (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4) ^ 2 + 3 / (d : ℝ) ^ 2 := by
    intro O
    have h5 : cj (phiS i j) O k k = _ := cj_diag (gS i j) O k k
    have h1 : ∀ a, |gS i j O a * ((O : Matrix (Fin d) (Fin d) ℝ) k a *
        (O : Matrix (Fin d) (Fin d) ℝ) k a)| ≤ (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4 +
        (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4 +
          1 / d * (O : Matrix (Fin d) (Fin d) ℝ) k a ^ 2 := by
      intro a
      unfold gS
      set p := (O : Matrix (Fin d) (Fin d) ℝ) i a with hp
      set q := (O : Matrix (Fin d) (Fin d) ℝ) j a with hq
      set r := (O : Matrix (Fin d) (Fin d) ℝ) k a with hr
      have hr2 : r ^ 2 = p ^ 2 ∨ r ^ 2 = q ^ 2 := by
        rcases hk with h | h
        · left; rw [hr, h]
        · right; rw [hr, h]
      have h2 : |(if i = j then (1 : ℝ) else 0) / d| ≤ 1 / d := by
        rw [abs_div, abs_of_pos hd']
        refine div_le_div_of_nonneg_right ?_ hd'.le
        split_ifs <;> simp
      have h3 : |p * q| ≤ (p ^ 2 + q ^ 2) / 2 :=
        abs_le.2 ⟨by nlinarith [sq_nonneg (p + q)], by nlinarith [sq_nonneg (p - q)]⟩
      have h4 : |p * q - (if i = j then (1 : ℝ) else 0) / d| ≤ (p ^ 2 + q ^ 2) / 2 + 1 / d :=
        abs_le.2 ⟨by linarith [(abs_le.1 h3).1, (abs_le.1 h2).2],
          by linarith [(abs_le.1 h3).2, (abs_le.1 h2).1]⟩
      have h6 : (p ^ 2 + q ^ 2) / 2 * r ^ 2 ≤ p ^ 4 + q ^ 4 := by
        rcases hr2 with h | h <;> rw [h] <;>
          nlinarith [sq_nonneg (p ^ 2 - q ^ 2), sq_nonneg (p ^ 2), sq_nonneg (q ^ 2)]
      have h7 : r * r = r ^ 2 := (sq r).symm
      rw [h7, abs_mul, abs_of_nonneg (sq_nonneg r)]
      refine (mul_le_mul_of_nonneg_right h4 (sq_nonneg r)).trans ?_
      rw [add_mul]
      linarith
    have h2 : |cj (phiS i j) O k k| ≤ ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4 +
        ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4 + 1 / d := by
      rw [h5]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => h1 a).trans
        (le_of_eq ?_))
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, row_unit O k, mul_one]
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h3
    refine h3.trans ?_
    have h4 : 3 / (d : ℝ) ^ 2 = 3 * (1 / (d : ℝ)) ^ 2 := by
      rw [div_pow, one_pow]
      ring
    rw [h4]
    set x := ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4
    set y := ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4
    set z := 1 / (d : ℝ)
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have i1 : ∀ s : Fin d, Integrable (fun O : OGrp d =>
      3 * (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) s a ^ 4) ^ 2) (haarO d) := fun s =>
    (int_cont ((continuous_four s).pow 2)).const_mul _
  have h1 : ∫ O : OGrp d, cj (phiS i j) O k k ^ 2 ∂haarO d ≤ _ :=
    integral_mono (int_cont ((continuous_cj (continuous_phiS i j) k k).pow 2))
    (((i1 i).add (i1 j)).add (integrable_const (3 / (d : ℝ) ^ 2))) hp
  have h2 : ∫ O : OGrp d, (3 * (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4) ^ 2 +
        3 * (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4) ^ 2 + 3 / (d : ℝ) ^ 2) ∂haarO d =
      3 * ∫ O : OGrp d, (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4) ^ 2 ∂haarO d +
        3 * ∫ O : OGrp d, (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4) ^ 2 ∂haarO d +
          3 / (d : ℝ) ^ 2 := by
    have i12 : Integrable (fun O : OGrp d => 3 * (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4) ^ 2 +
        3 * (∑ a, (O : Matrix (Fin d) (Fin d) ℝ) j a ^ 4) ^ 2) (haarO d) := (i1 i).add (i1 j)
    rw [integral_add i12 (integrable_const _), integral_add (i1 i) (i1 j),
      integral_const_mul, integral_const_mul]
    simp
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2.le) (sq_nonneg (d : ℝ))
  have h4 := four_sq hd i
  have h5 := four_sq hd j
  have h6 : (d : ℝ) ^ 2 * (3 / (d : ℝ) ^ 2) = 3 := by field_simp
  rw [mul_add, mul_add, h6] at h3
  linarith

/-- **Bridge C4.** `E S_ij² ≤ 27384 w² / d²`. -/
theorem S_two (hd : 4 ≤ d) {l : Fin d → ℝ} {w : ℝ} (h0 : ∀ k, 0 ≤ l k) (hw : ∀ k, l k ≤ w)
    (i j : Fin d) :
    ∫ O : OGrp d, Spart (O : Matrix (Fin d) (Fin d) ℝ)ᵀ ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ *
      Matrix.diagonal l * ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ) i j ^ 2 ∂haarO d ≤
      27384 * w ^ 2 / (d : ℝ) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0 : ℝ) < d := by linarith
  set J : Finset (Fin d) := {i, j} with hJ
  have hJc : J.card ≤ 2 := Finset.card_le_two
  have hne : Jᶜ.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1
    (by linarith [card_compl_ge hJc] : (0 : ℝ) < Jᶜ.card))
  obtain ⟨m, hm0, hmw⟩ := exists_mean hne h0 hw
  have cx := continuous_cj (continuous_phiS i j)
  let F : OGrp d → ℝ := fun O => ∑ k ∈ Jᶜ, (l k - m) * cj (phiS i j) O k k
  have cF : Continuous F := continuous_finsetSum _ fun k _ => continuous_const.mul (cx k k)
  have hF : (d : ℝ) * ∫ O, F O ^ 2 ∂haarO d ≤
      4 * w ^ 2 * ∫ O, ∑ a, ∑ b, phiS i j O a b ^ 2 ∂haarO d :=
    lin_two_le hd hJc (continuous_phiS i j) (phiS_symm i j) (phiS_dep i j) hm0 hmw
  have hp : ∀ O : OGrp d, Spart (O : Matrix (Fin d) (Fin d) ℝ)ᵀ
      ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal l *
        ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ) i j ^ 2 ≤
      2 * F O ^ 2 + 4 * w ^ 2 * (cj (phiS i j) O i i ^ 2 + cj (phiS i j) O j j ^ 2) := by
    intro O
    rw [S_eq hd0, split_mean J (sum_phiS hd0 O i j) l m]
    have hz : ∀ k, ((l k - m) * cj (phiS i j) O k k) ^ 2 ≤ w ^ 2 * cj (phiS i j) O k k ^ 2 := by
      intro k
      rw [mul_pow, ← sq_abs (l k - m)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hmw k) 2) (sq_nonneg _)
    have hG : (∑ k ∈ J, (l k - m) * cj (phiS i j) O k k) ^ 2 ≤
        2 * (w ^ 2 * (cj (phiS i j) O i i ^ 2 + cj (phiS i j) O j j ^ 2)) := by
      have hi := hz i
      have hj := hz j
      by_cases hij : i = j
      · have hJ1 : J = {i} := by simp [hJ, hij]
        rw [hJ1, Finset.sum_singleton]
        have h1 : 0 ≤ w ^ 2 * cj (phiS i j) O i i ^ 2 := by positivity
        have h2 : 0 ≤ w ^ 2 * cj (phiS i j) O j j ^ 2 := by positivity
        linarith
      · rw [hJ, Finset.sum_pair hij]
        set x := (l i - m) * cj (phiS i j) O i i
        set y := (l j - m) * cj (phiS i j) O j j
        nlinarith [sq_nonneg (x - y)]
    change (F O + _) ^ 2 ≤ _
    set G := ∑ k ∈ J, (l k - m) * cj (phiS i j) O k k
    nlinarith [sq_nonneg (F O - G)]
  have cS : Continuous fun O : OGrp d => Spart (O : Matrix (Fin d) (Fin d) ℝ)ᵀ
      ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal l *
        ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ) i j := by
    simp only [S_eq hd0]
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (cx k k)
  have i1 : Integrable (fun O => 2 * F O ^ 2) (haarO d) := (int_cont (cF.pow 2)).const_mul _
  have ii : Integrable (fun O => cj (phiS i j) O i i ^ 2) (haarO d) := int_cont ((cx i i).pow 2)
  have ij : Integrable (fun O => cj (phiS i j) O j j ^ 2) (haarO d) := int_cont ((cx j j).pow 2)
  have i2 : Integrable (fun O => 4 * w ^ 2 *
      (cj (phiS i j) O i i ^ 2 + cj (phiS i j) O j j ^ 2)) (haarO d) := (ii.add ij).const_mul _
  have h1 := integral_mono (int_cont (cS.pow 2)) (i1.add i2) hp
  have h2 : ∫ O, (2 * F O ^ 2 + 4 * w ^ 2 *
      (cj (phiS i j) O i i ^ 2 + cj (phiS i j) O j j ^ 2)) ∂haarO d =
      2 * ∫ O, F O ^ 2 ∂haarO d + 4 * w ^ 2 * (∫ O, cj (phiS i j) O i i ^ 2 ∂haarO d +
        ∫ O, cj (phiS i j) O j j ^ 2 ∂haarO d) := by
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_add ii ij]
  have h3 := h1.trans h2.le
  have hw2 : 0 ≤ 4 * w ^ 2 := by positivity
  have h4 : (d : ℝ) ^ 2 * ∫ O, F O ^ 2 ∂haarO d ≤ 4 * w ^ 2 * 492 := by
    have h5 := mul_le_mul_of_nonneg_left hF hd'.le
    have h6 := mul_le_mul_of_nonneg_left (phiS_norm hd0 i j) hw2
    calc (d : ℝ) ^ 2 * ∫ O, F O ^ 2 ∂haarO d = d * (d * ∫ O, F O ^ 2 ∂haarO d) := by ring
      _ ≤ _ := h5
      _ = 4 * w ^ 2 * (d * ∫ O, ∑ a, ∑ b, phiS i j O a b ^ 2 ∂haarO d) := by ring
      _ ≤ _ := h6
  have h7 := mul_le_mul_of_nonneg_left (phiS_row hd0 (Or.inl rfl) : (d : ℝ) ^ 2 *
    ∫ O, cj (phiS i j) O i i ^ 2 ∂haarO d ≤ 2931) hw2
  have h8 := mul_le_mul_of_nonneg_left (phiS_row hd0 (Or.inr rfl) : (d : ℝ) ^ 2 *
    ∫ O, cj (phiS i j) O j j ^ 2 ∂haarO d ≤ 2931) hw2
  have h9 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (d : ℝ))
  rw [le_div_iff₀ (by positivity)]
  refine h9.trans ?_
  linarith

end B301Sharp

#print axioms B301Sharp.S_two
