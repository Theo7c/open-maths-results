/- PORT to Lean 4.34.1 of `B301Sharp/RFour.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridge C3, part 3: the fourth moment of the entries of `R = O T(Oᵀ Λ O) Oᵀ` for a uniform
orthogonal matrix `O` and fixed eigenvalues in `[0, w]`: `E R_ij⁴ ≤ 451251 w⁴ / d²`
(Proposition in C3-PAPER-20261226.md), and the consequences for `ξ` and `X₀`. -/
import B301Sharp.HaarFour

open MeasureTheory ProbabilityTheory Finset Matrix B301
open scoped ENNReal BigOperators

namespace B301Sharp

variable {d : ℕ}

/-! ### The trilinear form -/

/-- The sign pattern of `T`: `1` on and below the diagonal, `-1` above. -/
def sgT (a b : Fin d) : ℝ := if b ≤ a then 1 else -1

lemma abs_sgT (a b : Fin d) : |sgT a b| = 1 := by
  unfold sgT
  split_ifs <;> simp

lemma sgT_sq (a b : Fin d) : sgT a b ^ 2 = 1 := by
  unfold sgT
  split_ifs <;> norm_num

lemma sgT_self (a : Fin d) : sgT a a = 1 := by simp [sgT]

lemma sgT_add (a b : Fin d) : sgT a b + sgT b a = if a = b then 2 else 0 := by
  unfold sgT
  rcases lt_trichotomy a b with h | h | h
  · rw [if_neg (not_le.2 h), if_pos h.le, if_neg h.ne]
    norm_num
  · subst h
    norm_num
  · rw [if_pos h.le, if_neg (not_le.2 h), if_neg h.ne']
    norm_num

/-- `∑_{a,b} r_a c_ab p_a q_b r_b`. -/
def tri (p q r : Fin d → ℝ) : ℝ := ∑ a, ∑ b, r a * (sgT a b * (p a * q b)) * r b

/-- The symmetric matrix of the quadratic form `r ↦ tri p q r`. -/
noncomputable def symM (p q : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => (sgT a b * (p a * q b) + sgT b a * (p b * q a)) / 2

lemma symM_apply (p q : Fin d → ℝ) (a b : Fin d) :
    symM p q a b = (sgT a b * (p a * q b) + sgT b a * (p b * q a)) / 2 := rfl

lemma symM_transpose (p q : Fin d → ℝ) : (symM p q)ᵀ = symM p q := by
  ext a b
  rw [Matrix.transpose_apply, symM_apply, symM_apply]
  ring

lemma conj_row (O M : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    (O * M * Oᵀ) k k = ∑ a, ∑ b, O k a * M a b * O k b := conj_diag O M k

lemma tri_eq_symM (O : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d → ℝ) (k : Fin d) :
    (O * symM p q * Oᵀ) k k = tri p q (O k) := by
  rw [conj_row]
  have h1 : ∑ a, ∑ b, O k a * symM p q a b * O k b =
      (tri p q (O k) + ∑ a, ∑ b, O k b * (sgT b a * (p b * q a)) * O k a) / 2 := by
    unfold tri
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [symM_apply]
    ring
  have h2 : ∑ a, ∑ b, O k b * (sgT b a * (p b * q a)) * O k a = tri p q (O k) := by
    rw [Finset.sum_comm]
    rfl
  rw [h1, h2]
  ring

lemma sum_sq_symM (p q : Fin d → ℝ) (hp : ∑ a, p a ^ 2 = 1) (hq : ∑ a, q a ^ 2 = 1) :
    ∑ a, ∑ b, symM p q a b ^ 2 ≤ 1 := by
  have h1 : ∑ a, ∑ b, p a ^ 2 * q b ^ 2 = 1 := by
    simp only [← Finset.mul_sum, hq, mul_one, hp]
  have h2 : ∑ a, ∑ b, p b ^ 2 * q a ^ 2 = 1 := by
    rw [Finset.sum_comm]
    exact h1
  have h3 : ∑ a, ∑ b, symM p q a b ^ 2 ≤
      ∑ a, ∑ b, (1 / 2 * (p a ^ 2 * q b ^ 2) + 1 / 2 * (p b ^ 2 * q a ^ 2)) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    rw [symM_apply]
    have e1 : (sgT a b * (p a * q b)) ^ 2 = p a ^ 2 * q b ^ 2 := by
      rw [mul_pow, sgT_sq]
      ring
    have e2 : (sgT b a * (p b * q a)) ^ 2 = p b ^ 2 * q a ^ 2 := by
      rw [mul_pow, sgT_sq]
      ring
    rw [← e1, ← e2]
    nlinarith [sq_nonneg (sgT a b * (p a * q b) - sgT b a * (p b * q a))]
  refine h3.trans (le_of_eq ?_)
  have h4 : ∑ a, ∑ b, (1 / 2 * (p a ^ 2 * q b ^ 2) + 1 / 2 * (p b ^ 2 * q a ^ 2)) =
      1 / 2 * ∑ a, ∑ b, p a ^ 2 * q b ^ 2 + 1 / 2 * ∑ a, ∑ b, p b ^ 2 * q a ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [h4, h1, h2]
  norm_num

lemma sum_abs_mul_le (p r : Fin d → ℝ) (hp : ∑ a, p a ^ 2 = 1) (hr : ∑ a, r a ^ 2 = 1) :
    ∑ a, |r a * p a| ≤ 1 := by
  have h1 : ∑ a, |r a * p a| ≤ ∑ a, (1 / 2 * r a ^ 2 + 1 / 2 * p a ^ 2) := by
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul, ← sq_abs (r a), ← sq_abs (p a)]
    nlinarith [sq_nonneg (|r a| - |p a|)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp, hr] at h1
  linarith

lemma abs_tri_le (p q r : Fin d → ℝ) (hp : ∑ a, p a ^ 2 = 1) (hq : ∑ a, q a ^ 2 = 1)
    (hr : ∑ a, r a ^ 2 = 1) : |tri p q r| ≤ 1 := by
  have h1 : |tri p q r| ≤ ∑ a, ∑ b, |r a * p a| * |r b * q b| := by
    unfold tri
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    have e : r a * (sgT a b * (p a * q b)) * r b = sgT a b * ((r a * p a) * (r b * q b)) := by ring
    rw [e, abs_mul, abs_sgT, one_mul, abs_mul]
  refine h1.trans ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_one₀ (sum_abs_mul_le p r hp hr) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (sum_abs_mul_le q r hq hr)

/-- `tri p p p = ∑ p_a⁴`: the part above the diagonal cancels the part below. -/
lemma tri_self (p : Fin d → ℝ) : tri p p p = ∑ a, p a ^ 4 := by
  have h1 : tri p p p = ∑ a, ∑ b, sgT a b * (p a ^ 2 * p b ^ 2) := by
    unfold tri
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : tri p p p = ∑ a, ∑ b, sgT b a * (p a ^ 2 * p b ^ 2) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h3 : tri p p p + tri p p p = 2 * ∑ a, p a ^ 4 := by
    nth_rewrite 1 [h1]
    rw [h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    have h4 : ∀ b, sgT a b * (p a ^ 2 * p b ^ 2) + sgT b a * (p a ^ 2 * p b ^ 2) =
        if a = b then 2 * (p a ^ 2 * p b ^ 2) else 0 := by
      intro b
      rw [← add_mul, sgT_add]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun b _ => h4 b, Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]
    ring
  linarith

/-! ### Rows of an orthogonal matrix -/

section rows

variable (O : OGrp d)

lemma row_dot (i j : Fin d) : ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a *
    (O : Matrix (Fin d) (Fin d) ℝ) j a = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (ogrp_right O) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

lemma row_unit (i : Fin d) : ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 2 = 1 := by
  have h := row_dot O i i
  rw [if_pos rfl] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => sq _

lemma col_dot (a b : Fin d) : ∑ k, (O : Matrix (Fin d) (Fin d) ℝ) k a *
    (O : Matrix (Fin d) (Fin d) ℝ) k b = if a = b then 1 else 0 := by
  have h := congrFun (congrFun (ogrp_left O) a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-- `y_k = ∑ c_ab q_i(a) q_k(a) q_j(b) q_k(b)`. -/
def yy (i j k : Fin d) : ℝ := tri ((O : Matrix (Fin d) (Fin d) ℝ) i)
  ((O : Matrix (Fin d) (Fin d) ℝ) j) ((O : Matrix (Fin d) (Fin d) ℝ) k)

lemma sum_yy (i j : Fin d) : ∑ k, yy O i j k = if i = j then 1 else 0 := by
  unfold yy tri
  rw [Finset.sum_comm, ← row_dot O i j]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have h1 : ∀ b, ∑ k, (O : Matrix (Fin d) (Fin d) ℝ) k a * (sgT a b *
      ((O : Matrix (Fin d) (Fin d) ℝ) i a * (O : Matrix (Fin d) (Fin d) ℝ) j b)) *
      (O : Matrix (Fin d) (Fin d) ℝ) k b = if a = b then sgT a b *
      ((O : Matrix (Fin d) (Fin d) ℝ) i a * (O : Matrix (Fin d) (Fin d) ℝ) j b) else 0 := by
    intro b
    have h2 : ∑ k, (O : Matrix (Fin d) (Fin d) ℝ) k a * (sgT a b *
        ((O : Matrix (Fin d) (Fin d) ℝ) i a * (O : Matrix (Fin d) (Fin d) ℝ) j b)) *
        (O : Matrix (Fin d) (Fin d) ℝ) k b = (sgT a b *
        ((O : Matrix (Fin d) (Fin d) ℝ) i a * (O : Matrix (Fin d) (Fin d) ℝ) j b)) *
        ∑ k, (O : Matrix (Fin d) (Fin d) ℝ) k a * (O : Matrix (Fin d) (Fin d) ℝ) k b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2, col_dot O a b]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_ite_eq, if_pos (Finset.mem_univ a),
    sgT_self, one_mul]

lemma abs_yy_le (i j k : Fin d) : |yy O i j k| ≤ 1 :=
  abs_tri_le _ _ _ (row_unit O i) (row_unit O j) (row_unit O k)

/-- **Formula (1)**: the entries of `O T(Oᵀ Λ O) Oᵀ`. -/
theorem R_eq (hd : 0 < d) (e : Fin d → ℝ) (i j : Fin d) :
    ((O : Matrix (Fin d) (Fin d) ℝ) * Tmat ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ *
      Matrix.diagonal e * (O : Matrix (Fin d) (Fin d) ℝ)) * (O : Matrix (Fin d) (Fin d) ℝ)ᵀ) i j =
      ∑ k, e k * (yy O i j k - (if i = j then 1 else 0) / d) := by
  set Q : Matrix (Fin d) (Fin d) ℝ := (O : Matrix (Fin d) (Fin d) ℝ) with hQ
  set W : Matrix (Fin d) (Fin d) ℝ := Qᵀ * Matrix.diagonal e * Q with hW
  have hWa : ∀ a b, W a b = ∑ k, e k * (Q k a * Q k b) := by
    intro a b
    rw [hW, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hrow : ∀ r s : Fin d, ∑ a, Q r a * Q s a = if r = s then 1 else 0 := row_dot O
  have hWs : ∀ a b, W a b = W b a := by
    intro a b
    rw [hWa, hWa]
    exact Finset.sum_congr rfl fun k _ => by ring
  have htr : W.trace = ∑ k, e k := by
    have h1 : W.trace = ∑ a, ∑ k, e k * (Q k a * Q k a) := by
      unfold Matrix.trace
      exact Finset.sum_congr rfl fun a _ => by rw [Matrix.diag_apply, hWa]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, hrow k k, if_pos rfl, mul_one]
  have hT : ∀ a b, Tmat W a b = sgT a b * W a b - if a = b then W.trace / d else 0 := by
    intro a b
    rw [Tmat_apply]
    unfold sgT
    rcases lt_trichotomy a b with h | h | h
    · rw [if_neg h.ne, if_neg (not_lt.2 h.le), if_neg (not_le.2 h), if_neg h.ne, hWs b a]
      ring
    · subst h
      rw [if_pos rfl, if_pos le_rfl, if_pos rfl]
      ring
    · rw [if_neg h.ne', if_pos h, if_pos h.le, if_neg h.ne']
      ring
  have h1 : (Q * Tmat W * Qᵀ) i j = ∑ a, ∑ b, Q i a * Tmat W a b * Q j b := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have h2 : ∀ a b, Q i a * Tmat W a b * Q j b =
      (∑ k, e k * (Q k a * (sgT a b * (Q i a * Q j b)) * Q k b)) -
        if a = b then W.trace / d * (Q i a * Q j b) else 0 := by
    intro a b
    have h3 : ∑ k, e k * (Q k a * (sgT a b * (Q i a * Q j b)) * Q k b) =
        sgT a b * (Q i a * Q j b) * W a b := by
      rw [hWa, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h3, hT]
    split_ifs <;> ring
  have h4 : ∑ a, ∑ b, ∑ k, e k * (Q k a * (sgT a b * (Q i a * Q j b)) * Q k b) =
      ∑ k, e k * yy O i j k := by
    have h5 : ∀ k, e k * yy O i j k =
        ∑ a, ∑ b, e k * (Q k a * (sgT a b * (Q i a * Q j b)) * Q k b) := by
      intro k
      unfold yy tri
      simp only [Finset.mul_sum, ← hQ]
    rw [Finset.sum_congr rfl fun k _ => h5 k, Finset.sum_comm (s := Finset.univ (α := Fin d))
      (f := fun k a => ∑ b, e k * (Q k a * (sgT a b * (Q i a * Q j b)) * Q k b))]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h1, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h2 a b]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h4, ← Finset.mul_sum, hrow i j, htr]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

end rows

lemma continuous_yy (i j k : Fin d) : Continuous fun O : OGrp d => yy O i j k := by
  unfold yy tri
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    ((continuous_entry k a).mul (continuous_const.mul
      ((continuous_entry i a).mul (continuous_entry j b)))).mul (continuous_entry k b)

/-! ### The three uses of Lemma A -/

lemma card_compl_pos {J : Finset (Fin d)} {k : Fin d} (hk : k ∉ J) : (1 : ℝ) ≤ Jᶜ.card := by
  have h : 0 < Jᶜ.card := Finset.card_pos.2 ⟨k, Finset.mem_compl.2 hk⟩
  exact_mod_cast h

/-- Rows `k` different from `i` and `j`. -/
lemma yy_four {i j k : Fin d} (hk : k ∉ ({i, j} : Finset (Fin d))) :
    ((({i, j} : Finset (Fin d))ᶜ).card : ℝ) ^ 4 * ∫ O, yy O i j k ^ 4 ∂haarO d ≤ 608 := by
  set J : Finset (Fin d) := {i, j} with hJ
  have hi : i ∈ J := by simp [hJ]
  have hj : j ∈ J := by simp [hJ]
  have h := haar_quad J hk (t := 2)
    (Φ := fun O => symM ((O : Matrix (Fin d) (Fin d) ℝ) i) ((O : Matrix (Fin d) (Fin d) ℝ) j))
    (fun a b => by
      simp only [symM_apply]
      exact ((continuous_const.mul ((continuous_entry i a).mul (continuous_entry j b))).add
        (continuous_const.mul ((continuous_entry i b).mul (continuous_entry j a)))).div_const 2)
    (fun O => symM_transpose _ _)
    (fun O O' h => by
      have e1 : (O : Matrix (Fin d) (Fin d) ℝ) i = (O' : Matrix (Fin d) (Fin d) ℝ) i :=
        funext (h i hi)
      have e2 : (O : Matrix (Fin d) (Fin d) ℝ) j = (O' : Matrix (Fin d) (Fin d) ℝ) j :=
        funext (h j hj)
      simp only [e1, e2])
    (fun O => sum_sq_symM _ _ (row_unit O i) (row_unit O j))
    (fun O => by
      simp only [tri_eq_symM]
      change |∑ l ∈ Jᶜ, yy O i j l| ≤ 2
      have h1 : ∑ l ∈ Jᶜ, yy O i j l + ∑ l ∈ J, yy O i j l = if i = j then 1 else 0 := by
        rw [← sum_yy O i j]
        exact Finset.sum_compl_add_sum J _
      by_cases hij : i = j
      · have h2 : J = {i} := by simp [hJ, hij]
        rw [if_pos hij, h2, Finset.sum_singleton] at h1
        rw [h2]
        have h3 := abs_le.1 (abs_yy_le O i j i)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [if_neg hij, hJ, Finset.sum_pair hij] at h1
        rw [hJ]
        have h3 := abs_le.1 (abs_yy_le O i j i)
        have h4 := abs_le.1 (abs_yy_le O i j j)
        exact abs_le.2 ⟨by linarith, by linarith⟩)
  simp only [tri_eq_symM] at h
  refine le_trans h ?_
  norm_num

/-- A linear form in row `j` whose coefficients `v` depend on row `i ≠ j` only. -/
lemma linear_four {i j : Fin d} (hij : i ≠ j) {v : (Fin d → ℝ) → Fin d → ℝ}
    (hc : ∀ b, Continuous fun O : OGrp d => v ((O : Matrix (Fin d) (Fin d) ℝ) i) b)
    (hv : ∀ p : Fin d → ℝ, ∑ a, p a ^ 2 = 1 → ∑ b, v p b ^ 2 ≤ 1) :
    ((d : ℝ) - 1) ^ 2 * ∫ O : OGrp d, (∑ b, v ((O : Matrix (Fin d) (Fin d) ℝ) i) b *
      (O : Matrix (Fin d) (Fin d) ℝ) j b) ^ 4 ∂haarO d ≤ 489 / 2 := by
  let x : OGrp d → Fin d → ℝ := fun O l => ∑ b, v ((O : Matrix (Fin d) (Fin d) ℝ) i) b *
      (O : Matrix (Fin d) (Fin d) ℝ) l b
  have cx : Continuous fun O => x O j :=
    continuous_finsetSum _ fun b _ => (hc b).mul (continuous_entry j b)
  have hent : ∀ (O : OGrp d) (l : Fin d), ((O : Matrix (Fin d) (Fin d) ℝ) *
      vecMulVec (v ((O : Matrix (Fin d) (Fin d) ℝ) i)) (v ((O : Matrix (Fin d) (Fin d) ℝ) i)) *
      (O : Matrix (Fin d) (Fin d) ℝ)ᵀ) l l = x O l ^ 2 := by
    intro O l
    rw [conj_row, sq]
    simp only [x]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.vecMulVec_apply]
    ring
  have hnorm : ∀ O : OGrp d, ∑ l, x O l ^ 2 ≤ 1 := by
    intro O
    have h1 := sum_sq_mulVec (ogrp_left O) (v ((O : Matrix (Fin d) (Fin d) ℝ) i))
    have h2 : ∀ l, ((O : Matrix (Fin d) (Fin d) ℝ) *ᵥ v ((O : Matrix (Fin d) (Fin d) ℝ) i)) l =
        x O l := by
      intro l
      simp only [Matrix.mulVec, dotProduct, x]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    simp only [h2] at h1
    rw [h1]
    exact hv _ (row_unit O i)
  have h := haar_quad ({i} : Finset (Fin d)) (k := j) (t := 1)
    (fun h => hij (Finset.mem_singleton.1 h).symm)
    (Φ := fun O => vecMulVec (v ((O : Matrix (Fin d) (Fin d) ℝ) i))
      (v ((O : Matrix (Fin d) (Fin d) ℝ) i)))
    (fun a b => by
      simp only [Matrix.vecMulVec_apply]
      exact (hc a).mul (hc b))
    (fun O => by
      ext a b
      rw [Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, mul_comm])
    (fun O O' h => by
      have e1 : (O : Matrix (Fin d) (Fin d) ℝ) i = (O' : Matrix (Fin d) (Fin d) ℝ) i :=
        funext (h i (Finset.mem_singleton_self i))
      simp only [e1])
    (fun O => by
      have h1 := hv _ (row_unit O i)
      have h0 : 0 ≤ ∑ b, v ((O : Matrix (Fin d) (Fin d) ℝ) i) b ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      exact mul_le_one₀ h1 h0 h1)
    (fun O => by
      simp only [hent]
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => sq_nonneg _).trans (hnorm O))
  simp only [hent] at h
  have hcard : ((({i} : Finset (Fin d))ᶜ).card : ℝ) = (d : ℝ) - 1 := by
    have h1 := Finset.card_add_card_compl ({i} : Finset (Fin d))
    rw [Finset.card_singleton, Fintype.card_fin] at h1
    have h2 : (1 : ℝ) + ((({i} : Finset (Fin d))ᶜ).card : ℝ) = d := by exact_mod_cast h1
    linarith
  rw [hcard] at h
  set N : ℝ := (d : ℝ) - 1 with hN
  have hp : ∀ O, N ^ 2 * x O j ^ 4 ≤ 1 / 2 * (N ^ 4 * (x O j ^ 2) ^ 4) + 1 / 2 := by
    intro O
    nlinarith [sq_nonneg (N ^ 2 * x O j ^ 4 - 1)]
  have i1 : Integrable (fun O => N ^ 2 * x O j ^ 4) (haarO d) :=
    (int_cont (cx.pow 4)).const_mul _
  have i2 : Integrable (fun O => 1 / 2 * (N ^ 4 * (x O j ^ 2) ^ 4)) (haarO d) :=
    ((int_cont ((cx.pow 2).pow 4)).const_mul _).const_mul _
  have h1 := integral_mono i1 (i2.add (integrable_const (1 / 2 : ℝ))) hp
  have h2 : ∫ O, (1 / 2 * (N ^ 4 * (x O j ^ 2) ^ 4) + 1 / 2) ∂haarO d =
      1 / 2 * (N ^ 4 * ∫ O, (x O j ^ 2) ^ 4 ∂haarO d) + 1 / 2 := by
    rw [integral_add i2 (integrable_const _), integral_const_mul, integral_const_mul]
    simp
  have h3 : N ^ 2 * ∫ O, x O j ^ 4 ∂haarO d ≤
      1 / 2 * (N ^ 4 * ∫ O, (x O j ^ 2) ^ 4 ∂haarO d) + 1 / 2 := by
    rw [← h2, ← integral_const_mul]
    exact h1
  change N ^ 2 * ∫ O, x O j ^ 4 ∂haarO d ≤ 489 / 2
  linarith

/-- `|∑_a ± p_a²| ≤ 1` for a unit vector. -/
lemma abs_signed_le (s : Fin d → ℝ) (hs : ∀ a, |s a| = 1) (p : Fin d → ℝ)
    (hp : ∑ a, p a ^ 2 = 1) : |∑ a, s a * p a ^ 2| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  rw [← hp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [abs_mul, hs, one_mul, abs_of_nonneg (sq_nonneg _)]

lemma sum_sq_signed_le (s : Fin d → Fin d → ℝ) (hs : ∀ a b, |s a b| = 1) (p : Fin d → ℝ)
    (hp : ∑ a, p a ^ 2 = 1) : ∑ b, (p b * ∑ a, s a b * p a ^ 2) ^ 2 ≤ 1 := by
  rw [← hp]
  refine Finset.sum_le_sum fun b _ => ?_
  have h1 := abs_signed_le (fun a => s a b) (fun a => hs a b) p hp
  have h2 : (∑ a, s a b * p a ^ 2) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h1
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) h2

/-- Row `k = i ≠ j`. -/
lemma yy_left_four {i j : Fin d} (hij : i ≠ j) :
    ((d : ℝ) - 1) ^ 2 * ∫ O, yy O i j i ^ 4 ∂haarO d ≤ 489 / 2 := by
  have h := linear_four hij (v := fun p b => p b * ∑ a, sgT a b * p a ^ 2)
    (fun b => (continuous_entry i b).mul (continuous_finsetSum _ fun a _ =>
      continuous_const.mul ((continuous_entry i a).pow 2)))
    (fun p hp => sum_sq_signed_le sgT abs_sgT p hp)
  have e : ∀ O : OGrp d, yy O i j i = ∑ b, ((O : Matrix (Fin d) (Fin d) ℝ) i b *
      ∑ a, sgT a b * (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 2) *
      (O : Matrix (Fin d) (Fin d) ℝ) j b := by
    intro O
    unfold yy tri
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [e]
  exact h

/-- Row `k = j ≠ i`. -/
lemma yy_right_four {i j : Fin d} (hij : i ≠ j) :
    ((d : ℝ) - 1) ^ 2 * ∫ O, yy O i j j ^ 4 ∂haarO d ≤ 489 / 2 := by
  have h := linear_four hij.symm (v := fun p a => p a * ∑ b, sgT a b * p b ^ 2)
    (fun a => (continuous_entry j a).mul (continuous_finsetSum _ fun b _ =>
      continuous_const.mul ((continuous_entry j b).pow 2)))
    (fun p hp => sum_sq_signed_le (fun b a => sgT a b) (fun b a => abs_sgT a b) p hp)
  have e : ∀ O : OGrp d, yy O i j j = ∑ a, ((O : Matrix (Fin d) (Fin d) ℝ) j a *
      ∑ b, sgT a b * (O : Matrix (Fin d) (Fin d) ℝ) j b ^ 2) *
      (O : Matrix (Fin d) (Fin d) ℝ) i a := by
    intro O
    unfold yy tri
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [e]
  exact h

/-- Eighth moment of one entry. -/
lemma entry_eight (i a : Fin d) :
    (d : ℝ) ^ 4 * ∫ O : OGrp d, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 8 ∂haarO d ≤ 488 := by
  let u : Fin d → ℝ := fun b => if b = a then 1 else 0
  have hu : ∑ b, u b ^ 2 = 1 := by simp [u]
  have hent : ∀ (O : OGrp d) (l : Fin d), ((O : Matrix (Fin d) (Fin d) ℝ) * vecMulVec u u *
      (O : Matrix (Fin d) (Fin d) ℝ)ᵀ) l l = (O : Matrix (Fin d) (Fin d) ℝ) l a ^ 2 := by
    intro O l
    have h1 : ∑ b, (O : Matrix (Fin d) (Fin d) ℝ) l b * u b =
        (O : Matrix (Fin d) (Fin d) ℝ) l a := by simp [u]
    rw [conj_row, ← h1, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.vecMulVec_apply]
    ring
  have h := haar_quad (∅ : Finset (Fin d)) (k := i) (t := 1) (Finset.notMem_empty i)
    (Φ := fun _ => vecMulVec u u) (fun _ _ => continuous_const)
    (fun O => by
      ext b c
      rw [Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, mul_comm])
    (fun _ _ _ => rfl)
    (fun O => by
      simp only [Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hu]
      norm_num)
    (fun O => by
      simp only [hent, Finset.compl_empty]
      have h1 := col_dot O a a
      rw [if_pos rfl] at h1
      have h2 : ∑ l, (O : Matrix (Fin d) (Fin d) ℝ) l a ^ 2 = 1 := by
        rw [← h1]
        exact Finset.sum_congr rfl fun l _ => sq _
      rw [h2, abs_one])
  have e8 : ∀ x : ℝ, (x ^ 2) ^ 4 = x ^ 8 := fun x => by ring
  simp only [hent, e8, Finset.compl_empty, Finset.card_univ, Fintype.card_fin] at h
  refine h.trans ?_
  norm_num

/-- Row `k = i = j`, centred. -/
lemma yy_diag_four (hd : 0 < d) (i : Fin d) :
    (d : ℝ) ^ 2 * ∫ O, (yy O i i i - 1 / d) ^ 4 ∂haarO d ≤ 488 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hp : ∀ O : OGrp d, (yy O i i i - 1 / d) ^ 4 ≤
      d * ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 8 := by
    intro O
    have h1 : yy O i i i = ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4 := tri_self _
    have h2 : yy O i i i ≤ 1 := (abs_le.1 (abs_yy_le O i i i)).2
    have h3 : 1 / (d : ℝ) ≤ yy O i i i := by
      have h4 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
        (f := fun a => (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 2)
      rw [row_unit O i, Finset.card_univ, Fintype.card_fin] at h4
      have h5 : ∑ a, ((O : Matrix (Fin d) (Fin d) ℝ) i a ^ 2) ^ 2 = yy O i i i := by
        rw [h1]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [h5] at h4
      rw [div_le_iff₀ hd']
      linarith
    have h6 : yy O i i i ^ 2 ≤ d * ∑ a, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 8 := by
      have h4 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
        (f := fun a => (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 4)
      rw [Finset.card_univ, Fintype.card_fin, ← h1] at h4
      refine h4.trans (le_of_eq ?_)
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    have h7 : 0 ≤ yy O i i i - 1 / d := by linarith
    have h8 : 0 < 1 / (d : ℝ) := by positivity
    have h9 : yy O i i i - 1 / d ≤ yy O i i i := by linarith
    have h10 : (yy O i i i - 1 / d) ^ 4 ≤ (yy O i i i - 1 / d) ^ 2 :=
      pow_le_pow_of_le_one h7 (h9.trans h2) (by norm_num)
    exact h10.trans ((pow_le_pow_left₀ h7 h9 2).trans h6)
  have hi : ∀ a : Fin d, Integrable (fun O : OGrp d =>
      (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 8) (haarO d) := fun a =>
    int_cont ((continuous_entry i a).pow 8)
  have h1 : ∫ O, (yy O i i i - 1 / d) ^ 4 ∂haarO d ≤
      d * ∑ a, ∫ O : OGrp d, (O : Matrix (Fin d) (Fin d) ℝ) i a ^ 8 ∂haarO d := by
    rw [← integral_finsetSum _ fun a _ => hi a, ← integral_const_mul]
    exact integral_mono (int_cont (((continuous_yy i i i).sub continuous_const).pow 4))
      ((integrable_finsetSum _ fun a _ => hi a).const_mul _) hp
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

/-! ### The proposition -/

/-- Step 2: the part over the rows different from `i` and `j`. -/
lemma main_part {i j : Fin d} (hne : (({i, j} : Finset (Fin d))ᶜ).Nonempty) {l : Fin d → ℝ}
    {w m : ℝ} (hw : ∀ a b, |l a - l b| ≤ w)
    (hm : ∑ k ∈ ({i, j} : Finset (Fin d))ᶜ, l k = (({i, j} : Finset (Fin d))ᶜ).card * m) :
    ((({i, j} : Finset (Fin d))ᶜ).card : ℝ) ^ 2 *
      ∫ O, (∑ k ∈ ({i, j} : Finset (Fin d))ᶜ, (l k - m) * yy O i j k) ^ 4 ∂haarO d ≤
      1368 * w ^ 4 := by
  set J : Finset (Fin d) := {i, j} with hJ
  have hi : ∀ a ∈ Jᶜ, i ≠ a := fun a ha h => Finset.mem_compl.1 ha (by simp [hJ, h])
  have hj : ∀ a ∈ Jᶜ, j ≠ a := fun a ha h => Finset.mem_compl.1 ha (by simp [hJ, h])
  have hn : (0 : ℝ) < Jᶜ.card := Nat.cast_pos.2 hne.card_pos
  have h1 := swap_four Jᶜ hne (y := fun O k => yy O i j k) (l := l) (w := w) (m := m)
    (fun k => continuous_yy i j k)
    (fun a ha b hb O O' h k => by
      have e : ∀ r, (O' : Matrix (Fin d) (Fin d) ℝ) r =
          (O : Matrix (Fin d) (Fin d) ℝ) (Equiv.swap a b r) := fun r => funext (h r)
      change yy O' i j k = yy O i j (Equiv.swap a b k)
      unfold yy
      rw [e i, e j, e k, Equiv.swap_apply_of_ne_of_ne (hi a ha) (hi b hb),
        Equiv.swap_apply_of_ne_of_ne (hj a ha) (hj b hb)])
    (fun a _ b _ => hw a b) hm
  have i4 : ∀ k, Integrable (fun O => yy O i j k ^ 4) (haarO d) := fun k =>
    int_cont ((continuous_yy i j k).pow 4)
  have h2 : ∫ O, (∑ k ∈ Jᶜ, yy O i j k ^ 2) ^ 2 ∂haarO d ≤
      Jᶜ.card * ∑ k ∈ Jᶜ, ∫ O, yy O i j k ^ 4 ∂haarO d := by
    rw [← integral_finsetSum _ fun k _ => i4 k, ← integral_const_mul]
    refine integral_mono (int_cont ((continuous_finsetSum _ fun k _ =>
      (continuous_yy i j k).pow 2).pow 2))
      ((integrable_finsetSum _ fun k _ => i4 k).const_mul _) fun O => ?_
    have h3 := sq_sum_le_card_mul_sum_sq (s := Jᶜ) (f := fun k => yy O i j k ^ 2)
    refine h3.trans (le_of_eq ?_)
    change (Jᶜ.card : ℝ) * _ = (Jᶜ.card : ℝ) * _
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have h4 : ∑ k ∈ Jᶜ, (Jᶜ.card : ℝ) ^ 4 * ∫ O, yy O i j k ^ 4 ∂haarO d ≤ Jᶜ.card * 608 := by
    refine (Finset.sum_le_sum fun k hk => yy_four (Finset.mem_compl.1 hk)).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum] at h4
  set n : ℝ := (Jᶜ.card : ℝ) with hnd
  set X := ∑ k ∈ Jᶜ, ∫ O, yy O i j k ^ 4 ∂haarO d with hX
  have h5 : n * (n ^ 3 * X) ≤ n * 608 := by
    refine le_trans (le_of_eq ?_) h4
    ring
  have h6 := le_of_mul_le_mul_left h5 hn
  have hw4 : 0 ≤ 9 / 4 * w ^ 4 := by positivity
  have h7 := h1.trans (mul_le_mul_of_nonneg_left h2 hw4)
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg n)
  refine h8.trans ?_
  have h9 := mul_le_mul_of_nonneg_left h6 hw4
  calc n ^ 2 * (9 / 4 * w ^ 4 * (n * X)) = 9 / 4 * w ^ 4 * (n ^ 3 * X) := by ring
    _ ≤ 9 / 4 * w ^ 4 * 608 := h9
    _ = 1368 * w ^ 4 := by ring

lemma add_three_pow_four_le (x y z : ℝ) :
    (x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  have h1 : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have h2 : ((x + y + z) ^ 2) ^ 2 ≤ (3 * (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (x ^ 2 - z ^ 2)]

/-- A term `c z` with `|c| ≤ w`, in the form used below. -/
lemma small_term {z : OGrp d → ℝ} (hz : Continuous z) {c w n N K : ℝ} (hc : |c| ≤ w) (hn : 0 ≤ n)
    (hnN : n ≤ N) (h : N ^ 2 * ∫ O, z O ^ 4 ∂haarO d ≤ K) :
    n ^ 2 * ∫ O, (c * z O) ^ 4 ∂haarO d ≤ K * w ^ 4 := by
  have h1 : ∫ O, (c * z O) ^ 4 ∂haarO d = c ^ 4 * ∫ O, z O ^ 4 ∂haarO d := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun O => mul_pow c (z O) 4)
  have h0 : 0 ≤ ∫ O, z O ^ 4 ∂haarO d := integral_nonneg fun O => by positivity
  have hc4 : c ^ 4 ≤ w ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hc 4
    rwa [Even.pow_abs (by decide)] at h
  have h2 : n ^ 2 * ∫ O, z O ^ 4 ∂haarO d ≤ K :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hnN 2) h0).trans h
  have h3 : 0 ≤ n ^ 2 * ∫ O, z O ^ 4 ∂haarO d := by positivity
  rw [h1]
  calc n ^ 2 * (c ^ 4 * ∫ O, z O ^ 4 ∂haarO d) = c ^ 4 * (n ^ 2 * ∫ O, z O ^ 4 ∂haarO d) := by ring
    _ ≤ w ^ 4 * (n ^ 2 * ∫ O, z O ^ 4 ∂haarO d) := mul_le_mul_of_nonneg_right hc4 h3
    _ ≤ w ^ 4 * K := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = K * w ^ 4 := by ring

/-- The linear combination in formula (1). -/
theorem lin_four (hd : 3 ≤ d) {l : Fin d → ℝ} {w : ℝ} (h0 : ∀ k, 0 ≤ l k) (hw : ∀ k, l k ≤ w)
    (i j : Fin d) : ((d : ℝ) - 2) ^ 2 *
      ∫ O, (∑ k, l k * (yy O i j k - (if i = j then 1 else 0) / d)) ^ 4 ∂haarO d ≤
      50139 * w ^ 4 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  set J : Finset (Fin d) := {i, j} with hJ
  have hcard : (d : ℝ) - 2 ≤ Jᶜ.card := by
    have h1 := Finset.card_add_card_compl J
    rw [Fintype.card_fin] at h1
    have h2 : J.card ≤ 2 := Finset.card_le_two
    have h3 : d ≤ 2 + Jᶜ.card := by omega
    have h4 : (d : ℝ) ≤ 2 + (Jᶜ.card : ℝ) := by exact_mod_cast h3
    linarith
  have hn : (0 : ℝ) < Jᶜ.card := by linarith
  have hne : Jᶜ.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 hn)
  set m : ℝ := (∑ k ∈ Jᶜ, l k) / Jᶜ.card with hm
  have hm1 : ∑ k ∈ Jᶜ, l k = Jᶜ.card * m := by
    rw [hm]
    field_simp
  have hm0 : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun k _ => h0 k) hn.le
  have hmw : m ≤ w := by
    rw [hm, div_le_iff₀ hn]
    refine (Finset.sum_le_sum fun k _ => hw k).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdiff : ∀ a b, |l a - l b| ≤ w := fun a b =>
    abs_le.2 ⟨by linarith [h0 a, hw b], by linarith [h0 b, hw a]⟩
  have hdm : ∀ a, |l a - m| ≤ w := fun a =>
    abs_le.2 ⟨by linarith [h0 a], by linarith [hw a]⟩
  let F : OGrp d → ℝ := fun O => ∑ k ∈ Jᶜ, (l k - m) * yy O i j k
  have cF : Continuous F :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_yy i j k)
  have hF : ((d : ℝ) - 2) ^ 2 * ∫ O, F O ^ 4 ∂haarO d ≤ 1368 * w ^ 4 := by
    have h1 := main_part (i := i) (j := j) hne hdiff hm1
    have h2 : 0 ≤ ∫ O, F O ^ 4 ∂haarO d := integral_nonneg fun O => by positivity
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hcard 2) h2).trans h1
  -- the exact decomposition
  have hdec : ∀ O, ∑ k, l k * (yy O i j k - (if i = j then 1 else 0) / d) =
      F O + ∑ k ∈ J, (l k - m) * (yy O i j k - (if i = j then 1 else 0) / d) := by
    intro O
    set δ : ℝ := (if i = j then 1 else 0) with hδ
    have e1 : ∑ k, (yy O i j k - δ / d) = 0 := by
      have e0 : (d : ℝ) * (δ / d) = δ := by field_simp
      rw [Finset.sum_sub_distrib, sum_yy O i j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, e0]
      exact sub_self _
    have e2 : ∑ k, l k * (yy O i j k - δ / d) = ∑ k, (l k - m) * (yy O i j k - δ / d) := by
      have e3 : ∀ k, l k * (yy O i j k - δ / d) =
          (l k - m) * (yy O i j k - δ / d) + m * (yy O i j k - δ / d) := fun k => by ring
      rw [Finset.sum_congr rfl fun k _ => e3 k, Finset.sum_add_distrib, ← Finset.mul_sum, e1,
        mul_zero, add_zero]
    have e4 : ∑ k ∈ Jᶜ, (l k - m) * (yy O i j k - δ / d) = F O := by
      have e5 : ∑ k ∈ Jᶜ, (l k - m) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm1, sub_self]
      have e6 : ∀ k, (l k - m) * (yy O i j k - δ / d) =
          (l k - m) * yy O i j k - (l k - m) * (δ / d) := fun k => by ring
      rw [Finset.sum_congr rfl fun k _ => e6 k, Finset.sum_sub_distrib, ← Finset.sum_mul, e5,
        zero_mul, sub_zero]
    rw [e2, ← Finset.sum_compl_add_sum J, e4]
  have hw4 : 0 ≤ w ^ 4 := by positivity
  have hd2 : 0 ≤ ((d : ℝ) - 2) ^ 2 := sq_nonneg _
  by_cases hij : i = j
  · -- `i = j`
    have hJ1 : J = {i} := by simp [hJ, hij]
    let Z : OGrp d → ℝ := fun O => (l i - m) * (yy O i i i - 1 / d)
    have cZ : Continuous Z := continuous_const.mul ((continuous_yy i i i).sub continuous_const)
    have hZ : ((d : ℝ) - 2) ^ 2 * ∫ O, Z O ^ 4 ∂haarO d ≤ 488 * w ^ 4 :=
      small_term (z := fun O => yy O i i i - 1 / d) ((continuous_yy i i i).sub continuous_const)
        (hdm i) (by linarith) (by linarith) (yy_diag_four (by omega) i)
    have hle : ∫ O, (∑ k, l k * (yy O i j k - (if i = j then 1 else 0) / d)) ^ 4 ∂haarO d ≤
        ∫ O, 8 * (F O ^ 4 + Z O ^ 4) ∂haarO d := by
      refine integral_mono (int_cont ?_) (((int_cont (cF.pow 4)).add
        (int_cont (cZ.pow 4))).const_mul _) fun O => ?_
      · exact (continuous_finsetSum _ fun k _ => continuous_const.mul
          ((continuous_yy i j k).sub continuous_const)).pow 4
      · have e : ∑ k, l k * (yy O i j k - (if i = j then 1 else 0) / d) = F O + Z O := by
          have e1 : yy O i j i = yy O i i i := by rw [← hij]
          have e2 : ∑ k ∈ J, (l k - m) * (yy O i j k - (if i = j then 1 else 0) / d) =
              (l i - m) * (yy O i i i - 1 / d) := by
            rw [hJ1, Finset.sum_singleton, if_pos hij, e1]
          exact (hdec O).trans (congrArg (F O + ·) e2)
        change (∑ k, l k * (yy O i j k - (if i = j then 1 else 0) / d)) ^ 4 ≤
          8 * (F O ^ 4 + Z O ^ 4)
        rw [e]
        exact add_pow_four_le _ _
    have j1 : Integrable (fun O => F O ^ 4) (haarO d) := int_cont (cF.pow 4)
    have j2 : Integrable (fun O => Z O ^ 4) (haarO d) := int_cont (cZ.pow 4)
    rw [integral_const_mul, integral_add j1 j2] at hle
    have h1 := mul_le_mul_of_nonneg_left hle hd2
    linarith
  · -- `i ≠ j`
    let Y : OGrp d → ℝ := fun O => (l i - m) * yy O i j i
    let Z : OGrp d → ℝ := fun O => (l j - m) * yy O i j j
    have cY : Continuous Y := continuous_const.mul (continuous_yy i j i)
    have cZ : Continuous Z := continuous_const.mul (continuous_yy i j j)
    have hY : ((d : ℝ) - 2) ^ 2 * ∫ O, Y O ^ 4 ∂haarO d ≤ 489 / 2 * w ^ 4 :=
      small_term (continuous_yy i j i) (hdm i) (by linarith) (by linarith) (yy_left_four hij)
    have hZ : ((d : ℝ) - 2) ^ 2 * ∫ O, Z O ^ 4 ∂haarO d ≤ 489 / 2 * w ^ 4 :=
      small_term (continuous_yy i j j) (hdm j) (by linarith) (by linarith) (yy_right_four hij)
    have hle : ∫ O, (∑ k, l k * (yy O i j k - (if i = j then 1 else 0) / d)) ^ 4 ∂haarO d ≤
        ∫ O, 27 * (F O ^ 4 + Y O ^ 4 + Z O ^ 4) ∂haarO d := by
      refine integral_mono (int_cont ?_) ((((int_cont (cF.pow 4)).add
        (int_cont (cY.pow 4))).add (int_cont (cZ.pow 4))).const_mul _) fun O => ?_
      · exact (continuous_finsetSum _ fun k _ => continuous_const.mul
          ((continuous_yy i j k).sub continuous_const)).pow 4
      · have e : ∑ k, l k * (yy O i j k - (if i = j then 1 else 0) / d) = F O + Y O + Z O := by
          have e2 : ∑ k ∈ J, (l k - m) * (yy O i j k - (if i = j then 1 else 0) / d) =
              (l i - m) * yy O i j i + (l j - m) * yy O i j j := by
            rw [hJ, Finset.sum_pair hij, if_neg hij, zero_div, sub_zero, sub_zero]
          rw [hdec O, e2]
          exact (add_assoc _ _ _).symm
        change (∑ k, l k * (yy O i j k - (if i = j then 1 else 0) / d)) ^ 4 ≤
          27 * (F O ^ 4 + Y O ^ 4 + Z O ^ 4)
        rw [e]
        exact add_three_pow_four_le _ _ _
    have hs : ∫ O, (F O ^ 4 + Y O ^ 4 + Z O ^ 4) ∂haarO d = ∫ O, F O ^ 4 ∂haarO d +
        ∫ O, Y O ^ 4 ∂haarO d + ∫ O, Z O ^ 4 ∂haarO d := by
      have j1 : Integrable (fun O => F O ^ 4) (haarO d) := int_cont (cF.pow 4)
      have j2 : Integrable (fun O => Y O ^ 4) (haarO d) := int_cont (cY.pow 4)
      have j3 : Integrable (fun O => Z O ^ 4) (haarO d) := int_cont (cZ.pow 4)
      have j4 : Integrable (fun O => F O ^ 4 + Y O ^ 4) (haarO d) := j1.add j2
      rw [integral_add j4 j3, integral_add j1 j2]
    rw [integral_const_mul, hs] at hle
    have h1 := mul_le_mul_of_nonneg_left hle hd2
    linarith

/-- The matrix `R = O T(Oᵀ Λ O) Oᵀ`: `T(W)` in the eigenbasis of `W = Oᵀ Λ O`. -/
noncomputable def Rmat (O : OGrp d) (l : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (O : Matrix (Fin d) (Fin d) ℝ) * Tmat ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ *
    Matrix.diagonal l * (O : Matrix (Fin d) (Fin d) ℝ)) * (O : Matrix (Fin d) (Fin d) ℝ)ᵀ

lemma continuous_Rmat (hd : 0 < d) (l : Fin d → ℝ) (i j : Fin d) :
    Continuous fun O : OGrp d => Rmat O l i j := by
  have h : (fun O : OGrp d => Rmat O l i j) = fun O =>
      ∑ k, l k * (yy O i j k - (if i = j then 1 else 0) / d) := funext fun O => R_eq O hd l i j
  rw [h]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    ((continuous_yy i j k).sub continuous_const)

/-- **Bridge C3.** For eigenvalues in `[0, w]` and a uniform orthogonal `O`,
`E R_ij⁴ ≤ 451251 w⁴ / d²` for all `i`, `j`. -/
theorem R_four (hd : 3 ≤ d) {l : Fin d → ℝ} {w : ℝ} (h0 : ∀ k, 0 ≤ l k) (hw : ∀ k, l k ≤ w)
    (i j : Fin d) : ∫ O, Rmat O l i j ^ 4 ∂haarO d ≤ 451251 * w ^ 4 / (d : ℝ) ^ 2 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := lin_four hd h0 hw i j
  have h2 : ∫ O, Rmat O l i j ^ 4 ∂haarO d =
      ∫ O, (∑ k, l k * (yy O i j k - (if i = j then 1 else 0) / d)) ^ 4 ∂haarO d := by
    refine integral_congr_ae (ae_of_all _ fun O => ?_)
    exact congrArg (· ^ 4) (R_eq O (by omega) l i j)
  rw [← h2] at h1
  have h3 : 0 ≤ ∫ O, Rmat O l i j ^ 4 ∂haarO d := integral_nonneg fun O => by positivity
  have h4 : (d : ℝ) ^ 2 ≤ 9 * ((d : ℝ) - 2) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d - 3) (by linarith : (0 : ℝ) ≤ 2 * d - 3)]
  rw [le_div_iff₀ (by positivity)]
  have h5 := mul_le_mul_of_nonneg_right h4 h3
  linarith

/-! ### Consequences for `ξ` and `X₀` -/

/-- `E (∑_{i,j} h_i h_j R_ij²)² ≤ 451251 (∑ h_i)⁴ w⁴ / d²` for weights `h ≥ 0`. -/
theorem weighted_four (hd : 3 ≤ d) {l : Fin d → ℝ} {w : ℝ} (h0 : ∀ k, 0 ≤ l k)
    (hw : ∀ k, l k ≤ w) {h : Fin d → ℝ} (hh : ∀ i, 0 ≤ h i) :
    ∫ O, (∑ i, ∑ j, h i * h j * Rmat O l i j ^ 2) ^ 2 ∂haarO d ≤
      451251 * (∑ i, h i) ^ 4 * w ^ 4 / (d : ℝ) ^ 2 := by
  have hd0 : 0 < d := by omega
  have cR : ∀ i j, Continuous fun O : OGrp d => Rmat O l i j := continuous_Rmat hd0 l
  set s := ∑ i, h i with hs
  have hss : ∑ i, ∑ j, h i * h j = s ^ 2 := by
    rw [sq, hs, Finset.sum_mul_sum]
  have hp : ∀ O : OGrp d, (∑ i, ∑ j, h i * h j * Rmat O l i j ^ 2) ^ 2 ≤
      s ^ 2 * ∑ i, ∑ j, h i * h j * Rmat O l i j ^ 4 := by
    intro O
    have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
      (Finset.univ ×ˢ Finset.univ : Finset (Fin d × Fin d))
      (r := fun p => h p.1 * h p.2 * Rmat O l p.1 p.2 ^ 2) (f := fun p => h p.1 * h p.2)
      (g := fun p => h p.1 * h p.2 * Rmat O l p.1 p.2 ^ 4)
      (fun p _ => mul_nonneg (hh _) (hh _))
      (fun p _ => mul_nonneg (mul_nonneg (hh _) (hh _)) (by positivity))
      (fun p _ => by ring)
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at h1
    rw [← hss]
    exact h1
  have i4 : ∀ i j, Integrable (fun O => h i * h j * Rmat O l i j ^ 4) (haarO d) := fun i j =>
    (int_cont ((cR i j).pow 4)).const_mul _
  have h2 : ∫ O, (∑ i, ∑ j, h i * h j * Rmat O l i j ^ 2) ^ 2 ∂haarO d ≤
      s ^ 2 * ∑ i, ∑ j, h i * h j * ∫ O, Rmat O l i j ^ 4 ∂haarO d := by
    have e : ∑ i, ∑ j, h i * h j * ∫ O, Rmat O l i j ^ 4 ∂haarO d =
        ∫ O, ∑ i, ∑ j, h i * h j * Rmat O l i j ^ 4 ∂haarO d := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i4 i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => i4 i j]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    rw [e, ← integral_const_mul]
    refine integral_mono (int_cont ?_) ((integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => i4 i j).const_mul _) hp
    exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((cR i j).pow 2)).pow 2
  set K := 451251 * w ^ 4 / (d : ℝ) ^ 2 with hK
  have h3 : ∑ i, ∑ j, h i * h j * ∫ O, Rmat O l i j ^ 4 ∂haarO d ≤ s ^ 2 * K := by
    rw [← hss]
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (R_four hd h0 hw i j) (mul_nonneg (hh i) (hh j))
  refine h2.trans ((mul_le_mul_of_nonneg_left h3 (sq_nonneg s)).trans (le_of_eq ?_))
  rw [hK]
  ring

/-- `xiSq` in terms of `R`, with the eigenvectors in the columns of `Oᵀ`. -/
lemma xiSq_eq (O : OGrp d) (e : Fin d → ℝ) (t : ℝ) :
    xiSq (O : Matrix (Fin d) (Fin d) ℝ)ᵀ e t ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ *
      Matrix.diagonal e * ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ) =
      ∑ i, ∑ j, t / e i * (t / e j) * Rmat O e i j ^ 2 := by
  unfold xiSq Rmat
  simp only [Matrix.transpose_transpose]

/-- **Fourth moment of `X₀`** over the eigenvectors, for fixed eigenvalues: `e' = e` with the
smallest eigenvalue replaced by `l'`, all `e'_k ∈ (0, w]`. -/
theorem X0_four (hd : 3 ≤ d) (e : Fin d → ℝ) (i₀ : Fin d) {l' w : ℝ} (hl : 0 < l')
    (he : ∀ k, 0 < Function.update e i₀ l' k) (hw : ∀ k, Function.update e i₀ l' k ≤ w) :
    ∫ O : OGrp d, X0 (O : Matrix (Fin d) (Fin d) ℝ)ᵀ e i₀ l' ^ 4 ∂haarO d ≤
      8 * (451251 * (∑ k, l' / Function.update e i₀ l' k) ^ 4 * w ^ 4 / (d : ℝ) ^ 2 + l' ^ 4) := by
  set e' := Function.update e i₀ l' with he'
  have hd0 : 0 < d := by omega
  have hh : ∀ k, 0 ≤ l' / e' k := fun k => div_nonneg hl.le (he k).le
  let S : OGrp d → ℝ := fun O => ∑ i, ∑ j, l' / e' i * (l' / e' j) * Rmat O e' i j ^ 2
  have cS : Continuous S := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_Rmat hd0 e' i j).pow 2)
  have hS0 : ∀ O, 0 ≤ S O := fun O => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hh i) (hh j)) (sq_nonneg _)
  have hX : ∀ O : OGrp d, X0 (O : Matrix (Fin d) (Fin d) ℝ)ᵀ e i₀ l' = √(S O) + l' := by
    intro O
    exact congrArg (fun z => √z + l') (xiSq_eq O e' l')
  have hp : ∀ O : OGrp d, X0 (O : Matrix (Fin d) (Fin d) ℝ)ᵀ e i₀ l' ^ 4 ≤
      8 * (S O ^ 2 + l' ^ 4) := by
    intro O
    rw [hX O]
    have h1 := add_pow_four_le (√(S O)) l'
    have h2 : √(S O) ^ 4 = S O ^ 2 := by
      have h3 : √(S O) ^ 4 = (√(S O) ^ 2) ^ 2 := by ring
      rw [h3, Real.sq_sqrt (hS0 O)]
    rwa [h2] at h1
  have cX : Continuous fun O : OGrp d => X0 (O : Matrix (Fin d) (Fin d) ℝ)ᵀ e i₀ l' := by
    simp only [hX]
    exact (Real.continuous_sqrt.comp cS).add continuous_const
  have hi : Integrable (fun O => S O ^ 2) (haarO d) := int_cont (cS.pow 2)
  refine (integral_mono (int_cont (cX.pow 4)) ((hi.add (integrable_const _)).const_mul _)
    hp).trans ?_
  have h1 : ∫ O, 8 * (S O ^ 2 + l' ^ 4) ∂haarO d = 8 * (∫ O, S O ^ 2 ∂haarO d + l' ^ 4) := by
    rw [integral_const_mul, integral_add hi (integrable_const _)]
    simp
  have h2 := weighted_four hd (l := e') (w := w) (fun k => (he k).le) hw hh
  refine (le_of_eq h1).trans ?_
  have h3 : ∫ O, S O ^ 2 ∂haarO d ≤
      451251 * (∑ k, l' / e' k) ^ 4 * w ^ 4 / (d : ℝ) ^ 2 := h2
  linarith

end B301Sharp

#print axioms B301Sharp.R_four
#print axioms B301Sharp.X0_four
