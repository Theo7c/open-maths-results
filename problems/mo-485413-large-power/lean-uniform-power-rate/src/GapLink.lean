/-
Step M3, deterministic part: from the public package's coordinates (`W = P diag(e) Pᵀ`, `X₀`, `ξ`)
to the quantities of `../lean-blocks` (`gEig`, `zPert`). This is link (8) of the note's section 6,
`g₁ ‖Z - D‖_F ≤ ξ + |m| ∑ g₁/g_k`, `m = tr W / d - 1`.
-/
import SectionSix
import B301Sharp.GapCriterion

set_option autoImplicit false

namespace B301

open Matrix
open B301Sharp (Tmat Tmat_apply xiSq X0 sqrt_sum_add_sq_le)

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- Two increasing lists with the same entries are equal. -/
lemma mono_ext {n : ℕ} {f g : Fin n → ℝ} (hf : Monotone f) (hg : Monotone g)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
  exact List.ofFn_injective (h.eq_of_sortedLE hf.sortedLE_ofFn hg.sortedLE_ofFn)

/-- If `W = BᵀB = P diag(e) Pᵀ` with `e` increasing, then `gEig B = e`. -/
lemma gEig_of_diag (B P : Mat) {e : Fin d → ℝ} (hP : Pᵀ * P = 1)
    (hW : gram B = P * diagonal e * Pᵀ) (he : Monotone e) : gEig B = e := by
  refine mono_ext (gEig_mono B) he ?_
  rw [← gEig_charpoly, hW, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, hP,
    Matrix.mul_one, charpoly_diagonal]
  exact Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map e) ▸ by
    rw [Multiset.map_map]; rfl

/-- `T = Δ - 1 + S = T(W) + m` with `m = tr W/d - 1`. -/
lemma tmat_eq (B : Mat) :
    delta B - 1 + skew B = Tmat (gram B) + ((gram B).trace / d - 1) • (1 : Mat) := by
  have hs : ∀ i j, gram B j i = gram B i j := fun i j => by
    simp only [gram, mul_apply, transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.sub_apply, Tmat_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [skew, ell, delta, Matrix.sub_apply, transpose_apply, of_apply]
  rcases lt_trichotomy i j with h | h | h
  · rw [diagonal_apply_ne _ h.ne, one_apply_ne h.ne, if_neg (not_le.2 h), if_pos h.le,
      if_neg h.ne, if_neg (not_lt.2 h.le)]
    ring
  · subst h
    rw [diagonal_apply_eq, one_apply_eq, if_pos rfl]
    ring
  · rw [diagonal_apply_ne _ h.ne', one_apply_ne h.ne', if_pos h.le, if_neg (not_le.2 h),
      if_neg h.ne', if_pos h]
    ring

/-- **Link (8).** `g₁ ‖Z - D‖_F ≤ ξ + |m| ∑ g₁/g_k`. -/
theorem fro_zPert_le (B P : Mat) {e : Fin d → ℝ} (hP : Pᵀ * P = 1)
    (hW : gram B = P * diagonal e * Pᵀ) (he : ∀ i, 0 < e i) (i₀ : Fin d) :
    e i₀ * fro (zPert B) ≤ √(xiSq P e (e i₀) (P * diagonal e * Pᵀ)) +
      |(gram B).trace / d - 1| * ∑ k, e i₀ / e k := by
  set μ : ℝ := (gram B).trace / d - 1 with hμ
  set a : Fin d → ℝ := fun i => e i₀ / e i with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => (div_pos (he i₀) (he i)).le
  set R : Mat := Pᵀ * Tmat (gram B) * P with hR
  have h1 : Pᵀ * (delta B - 1 + skew B) * P = R + μ • (1 : Mat) := by
    rw [tmat_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hP]
  have h2 : e i₀ * fro (zPert B) =
      √(∑ p : Fin d × Fin d, (√(a p.1 * a p.2) * R p.1 p.2 +
        √(a p.1 * a p.2) * (μ • (1 : Mat)) p.1 p.2) ^ 2) := by
    have h0 : ∀ x : ℝ, e i₀ * √x = √(e i₀ ^ 2 * x) := fun x => by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (he i₀).le]
    rw [fro, h0, frobSq_zPert B P e hP hW he, h1, Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add, mul_pow, Real.sq_sqrt (mul_nonneg (ha0 i) (ha0 j)), Matrix.add_apply]
    have := (he i).ne'; have := (he j).ne'
    simp only [ha]
    field_simp
  rw [h2]
  refine (sqrt_sum_add_sq_le _ _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · congr 1
    rw [xiSq, ← hW, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (ha0 i) (ha0 j))]
  · have h3 : ∑ p : Fin d × Fin d, (√(a p.1 * a p.2) * (μ • (1 : Mat)) p.1 p.2) ^ 2 =
        ∑ i, (|μ| * a i) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Matrix.smul_apply, one_apply_eq, Real.sqrt_mul_self (ha0 i), smul_eq_mul, mul_one, mul_pow,
          mul_pow, sq_abs]
        ring
      · intro j _ hj
        rw [Matrix.smul_apply, one_apply_ne hj.symm]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h3]
    have h4 : 0 ≤ |μ| * ∑ k, a k :=
      mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ => ha0 k)
    refine Real.sqrt_le_iff.2 ⟨h4, ?_⟩
    rw [sq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (ha0 i))
    exact Finset.single_le_sum (f := fun k => |μ| * a k)
      (fun k _ => mul_nonneg (abs_nonneg _) (ha0 k)) hi

end B301
