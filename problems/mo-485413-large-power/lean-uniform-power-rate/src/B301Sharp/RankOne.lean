/- PORT to Lean 4.34.1 of `B301Sharp/RankOne.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridge A4: characteristic polynomial of a diagonal matrix plus a rank-one matrix, with and
without a kernel block, and its link to the secular map. -/
import B301Sharp.DixonAnderson

open Set Finset Matrix
open scoped BigOperators

namespace B301Sharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Away from the old eigenvalues. -/
lemma eval_charpoly_rank_one (a g : ι → ℝ) {t : ℝ} (ht : ∀ i, t - a i ≠ 0) :
    (diagonal a + vecMulVec g g).charpoly.eval t =
      (∏ i, (t - a i)) * (1 - ∑ i, g i ^ 2 / (t - a i)) := by
  have h1 : Matrix.scalar ι t - (diagonal a + vecMulVec g g) =
      diagonal (fun i => t - a i) *
        (1 + replicateCol Unit (fun i => -((t - a i)⁻¹ * g i)) * replicateRow Unit g) := by
    ext i j
    have h2 := ht i
    rw [Matrix.diagonal_mul]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.scalar_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.vecMulVec_apply,
      Finset.univ_unique, Finset.sum_singleton]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      field_simp
      ring
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      field_simp
      ring
  rw [Matrix.eval_charpoly, h1, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_add_mul_comm,
    Matrix.det_unique]
  congr 1
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv]
  ring

/-- The two forms of the secular polynomial. -/
lemma secular_div (a y : ι → ℝ) {t : ℝ} (ht : ∀ i, t - a i ≠ 0) :
    ∏ i, (t - a i) - ∑ i, y i * ∏ j ∈ univ.erase i, (t - a j) =
      (∏ i, (t - a i)) * (1 - ∑ i, y i / (t - a i)) := by
  rw [mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase univ (fun j => t - a j) (Finset.mem_univ i)]
  have := ht i
  field_simp

/-- Two polynomials agreeing off a finite set are equal. -/
lemma poly_eq_of_eval {p q : Polynomial ℝ} {s : Set ℝ} (hs : s.Finite)
    (h : ∀ t, t ∉ s → p.eval t = q.eval t) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q (hs.infinite_compl.mono fun t ht => h t ht)

/-- **Rank-one update, simple spectrum.** If the squared coordinates of `g` are the secular weights
of `x`, then the eigenvalues of `diag(a) + g gᵀ` are the `x_j`. -/
theorem charpoly_rank_one {n : ℕ} {a : Fin n → ℝ} (ha : Function.Injective a) (g x : Fin n → ℝ)
    (hx : ∀ i, secMap (secC a) a x i = g i ^ 2) :
    (diagonal a + vecMulVec g g).charpoly = ∏ j, (Polynomial.X - Polynomial.C (x j)) := by
  refine poly_eq_of_eval (Set.finite_range a) fun t ht => ?_
  have h0 : ∀ i, t - a i ≠ 0 := fun i h => ht ⟨i, (sub_eq_zero.1 h).symm⟩
  rw [eval_charpoly_rank_one a g h0, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [secular_identity ha x t]
  simp only [hx]
  exact (secular_div a (fun i => g i ^ 2) h0).symm

/-- **Rank-one update with a kernel.** The old matrix has the eigenvalues `a` and a kernel of
dimension `m + 1`; the weight of `0` is the squared length of the kernel part of `g`. -/
theorem charpoly_rank_one_kernel {k m : ℕ} {a : Fin k → ℝ}
    (ha : Function.Injective (Fin.cons 0 a : Fin (k + 1) → ℝ)) (g : Fin k ⊕ Fin (m + 1) → ℝ)
    (x : Fin (k + 1) → ℝ)
    (h0 : secMap (secC (Fin.cons 0 a)) (Fin.cons 0 a) x 0 = ∑ l, g (Sum.inr l) ^ 2)
    (hx : ∀ i : Fin k, secMap (secC (Fin.cons 0 a)) (Fin.cons 0 a) x i.succ = g (Sum.inl i) ^ 2) :
    (Matrix.diagonal (Sum.elim a fun _ : Fin (m + 1) => (0 : ℝ)) + vecMulVec g g).charpoly =
      Polynomial.X ^ m * ∏ j, (Polynomial.X - Polynomial.C (x j)) := by
  refine poly_eq_of_eval (Set.finite_range (Fin.cons 0 a : Fin (k + 1) → ℝ)) fun t ht => ?_
  have h1 : ∀ i, t - (Fin.cons 0 a : Fin (k + 1) → ℝ) i ≠ 0 :=
    fun i h => ht ⟨i, (sub_eq_zero.1 h).symm⟩
  have ht0 : t ≠ 0 := by simpa using h1 0
  have h2 : ∀ i, t - (Sum.elim a fun _ => 0 : Fin k ⊕ Fin (m + 1) → ℝ) i ≠ 0 := by
    rintro (i | l)
    · simpa using h1 i.succ
    · simpa using ht0
  rw [eval_charpoly_rank_one _ g h2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [secular_identity ha x t, secular_div _ _ h1, Fin.prod_univ_succ, Fin.sum_univ_succ,
    Fintype.prod_sum_type, Fintype.sum_sum_type]
  simp only [h0, hx, Fin.cons_zero, Fin.cons_succ, Sum.elim_inl, Sum.elim_inr, sub_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_div, pow_succ]
  ring

end B301Sharp

#print axioms B301Sharp.charpoly_rank_one
#print axioms B301Sharp.charpoly_rank_one_kernel
