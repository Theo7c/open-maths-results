/- Bridge D3, part 1: a real matrix `diagonal + Q` on `Fin 2 ⊕ n`, with `Q` small in the Frobenius
norm and the first two diagonal entries separated from the others, is similar to a block triangular
matrix. The 2 x 2 block is the original one up to `2 X² / ε`. This is the invariant subspace
`{(x, Y x)}` in the proof of Lemma 6(b). -/
import B301Sharp.GapCriterion

open Matrix Finset B301
open scoped BigOperators NNReal

namespace B301Sharp

/-! ### The Frobenius norm as a plain real number -/

section Fro

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- The Frobenius norm. -/
noncomputable def fro (A : Matrix m n ℝ) : ℝ := √(∑ i, ∑ j, A i j ^ 2)

lemma fro_nonneg (A : Matrix m n ℝ) : 0 ≤ fro A := Real.sqrt_nonneg _

lemma fro_sum_nonneg (A : Matrix m n ℝ) : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)

lemma fro_sq (A : Matrix m n ℝ) : fro A ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
  Real.sq_sqrt (fro_sum_nonneg A)

lemma fro_le_of_abs_le {A B : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, |A i j| ≤ c * |B i j|) : fro A ≤ c * fro B := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hc (fro_nonneg B), ?_⟩
  rw [mul_pow, fro_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : |A i j| ^ 2 ≤ (c * |B i j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  rw [mul_pow, sq_abs, sq_abs] at h1
  exact h1

lemma abs_le_fro (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ fro A := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  have h1 : A i j ^ 2 ≤ ∑ j', A i j' ^ 2 :=
    Finset.single_le_sum (f := fun j' => A i j' ^ 2) (fun j' _ => sq_nonneg (A i j'))
      (Finset.mem_univ j)
  have h2 : ∑ j', A i j' ^ 2 ≤ ∑ i', ∑ j', A i' j' ^ 2 :=
    Finset.single_le_sum (f := fun i' => ∑ j', A i' j' ^ 2)
      (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg (A i' j')) (Finset.mem_univ i)
  exact h1.trans h2

lemma fro_add_le (A B : Matrix m n ℝ) : fro (A + B) ≤ fro A + fro B := by
  have h := sqrt_sum_add_sq_le (Finset.univ : Finset (m × n))
    (fun q => A q.1 q.2) (fun q => B q.1 q.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

lemma fro_neg (A : Matrix m n ℝ) : fro (-A) = fro A := by
  unfold fro
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.neg_apply, neg_sq]

lemma fro_sub_le (A B : Matrix m n ℝ) : fro (A - B) ≤ fro A + fro B := by
  have h := fro_add_le A (-B)
  rwa [fro_neg, ← sub_eq_add_neg] at h

lemma fro_mul_le (A : Matrix m n ℝ) (B : Matrix n p ℝ) : fro (A * B) ≤ fro A * fro B := by
  have hc : ∑ j, ∑ k, B j k ^ 2 = ∑ k, ∑ j, B j k ^ 2 := Finset.sum_comm
  have h1 : ∑ i, ∑ k, (A * B) i k ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ∑ j, ∑ k, B j k ^ 2 := by
    rw [hc, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => B j k)
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (fro_nonneg A) (fro_nonneg B), ?_⟩
  rw [mul_pow, fro_sq, fro_sq]
  exact h1

/-- Banach's fixed point theorem on a ball of matrices, with constant `1/2`. -/
lemma exists_fixed_matrix (f : Matrix m n ℝ → Matrix m n ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h1 : ∀ Y, fro Y ≤ r → fro (f Y) ≤ r)
    (h2 : ∀ Y Z, fro Y ≤ r → fro Z ≤ r → fro (f Y - f Z) ≤ 1 / 2 * fro (Y - Z)) :
    ∃ Y, fro Y ≤ r ∧ f Y = Y := by
  let T : Matrix m n ℝ → EuclideanSpace ℝ (m × n) := fun A => WithLp.toLp 2 fun q => A q.1 q.2
  let U : EuclideanSpace ℝ (m × n) → Matrix m n ℝ := fun x => Matrix.of fun i j => x (i, j)
  have hT : ∀ A, ‖T A‖ = fro A := by
    intro A
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    unfold fro
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ‖A i j‖ ^ 2 = A i j ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  have hTU : ∀ x, T (U x) = x := by
    intro x
    ext q
    rfl
  have hU : ∀ x, fro (U x) = ‖x‖ := fun x => by rw [← hT, hTU]
  have hTsub : ∀ A B, T A - T B = T (A - B) := by
    intro A B
    ext q
    rfl
  have hUsub : ∀ x y, U x - U y = U (x - y) := by
    intro x y
    ext i j
    rfl
  let g : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n) := fun x => T (f (U x))
  let s : Set (EuclideanSpace ℝ (m × n)) := Metric.closedBall 0 r
  have hs : ∀ x, x ∈ s ↔ ‖x‖ ≤ r := fun x => mem_closedBall_zero_iff
  have hmaps : Set.MapsTo g s s := by
    intro x hx
    rw [hs] at hx ⊢
    change ‖T (f (U x))‖ ≤ r
    rw [hT]
    exact h1 _ (by rw [hU]; exact hx)
  let K : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hK : K < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    change (1 / 2 : ℝ) < 1
    norm_num
  have hcon : ContractingWith K (hmaps.restrict g s s) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (T (f (U x.1))) (T (f (U y.1))) ≤ (1 / 2 : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm, hTsub, hT, ← hU (x.1 - y.1), ← hUsub]
    exact h2 _ _ (by rw [hU]; exact (hs x.1).1 x.2) (by rw [hU]; exact (hs y.1).1 y.2)
  have h0 : (0 : EuclideanSpace ℝ (m × n)) ∈ s := by
    rw [hs, norm_zero]
    exact hr
  obtain ⟨y, hy, hfix, -⟩ := ContractingWith.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete) hmaps hcon h0 (edist_ne_top _ _)
  refine ⟨U y, by rw [hU]; exact (hs y).1 hy, ?_⟩
  have hfix' : T (f (U y)) = y := hfix
  ext i j
  exact congrArg (fun x : EuclideanSpace ℝ (m × n) => x (i, j)) hfix'

end Fro

/-! ### Roots of a small perturbation of a diagonal matrix -/

/-- Every complex root of the characteristic polynomial of `diagonal c + M` has real part at most
`max c + ‖M‖`. -/
lemma root_re_le {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} {c : n → ℝ}
    {τ μ : ℝ} (hc : ∀ i, c i ≤ τ) (hM : fro M ≤ μ) {z : ℂ}
    (hz : (((Matrix.diagonal c + M).charpoly).map (algebraMap ℝ ℂ)).IsRoot z) :
    z.re ≤ τ + μ := by
  by_contra hcon
  have hlt : τ + μ < z.re := not_le.1 hcon
  rw [← Matrix.charpoly_map, Polynomial.IsRoot.def, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨y, hy, hy0⟩ := hz
  have hmap : (Matrix.diagonal c + M).map (algebraMap ℝ ℂ) =
      Matrix.diagonal (fun i => (c i : ℂ)) + Matrix.of fun i j => (M i j : ℂ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hrow : ∀ i, (z - (c i : ℂ)) * y i = ∑ j, (M i j : ℂ) * y j := by
    intro i
    have h1 := congrFun hy0 i
    rw [hmap, Matrix.sub_mulVec, Matrix.add_mulVec, Pi.sub_apply, Pi.add_apply,
      Matrix.scalar_apply, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, Pi.zero_apply] at h1
    have h2 : ((Matrix.of fun i j => (M i j : ℂ)) *ᵥ y) i = ∑ j, (M i j : ℂ) * y j := rfl
    rw [h2] at h1
    linear_combination h1
  have hμ : 0 ≤ μ := (fro_nonneg M).trans hM
  set D : ℝ := z.re - τ with hD
  have hDμ : μ < D := by linarith
  have hD0 : 0 < D := hμ.trans_lt hDμ
  have hpt : ∀ i, D ^ 2 * ‖y i‖ ^ 2 ≤ (∑ j, M i j ^ 2) * ∑ j, ‖y j‖ ^ 2 := by
    intro i
    have h1 : D ≤ ‖z - (c i : ℂ)‖ := by
      have h2 := Complex.re_le_norm (z - (c i : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at h2
      linarith [hc i]
    have h3 : D * ‖y i‖ ≤ ∑ j, |M i j| * ‖y j‖ := by
      calc D * ‖y i‖ ≤ ‖z - (c i : ℂ)‖ * ‖y i‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖∑ j, (M i j : ℂ) * y j‖ := by rw [← norm_mul, hrow i]
        _ ≤ ∑ j, ‖(M i j : ℂ) * y j‖ := norm_sum_le _ _
        _ = ∑ j, |M i j| * ‖y j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4 : (D * ‖y i‖) ^ 2 ≤ (∑ j, |M i j| * ‖y j‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hD0.le (norm_nonneg _)) h3 2
    have h5 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |M i j|) (fun j => ‖y j‖)
    have h6 : ∑ j, |M i j| ^ 2 = ∑ j, M i j ^ 2 :=
      Finset.sum_congr rfl fun j _ => sq_abs (M i j)
    rw [h6] at h5
    rw [← mul_pow]
    exact h4.trans h5
  have hsum : D ^ 2 * ∑ i, ‖y i‖ ^ 2 ≤ fro M ^ 2 * ∑ i, ‖y i‖ ^ 2 := by
    rw [fro_sq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hpt i
  have hN : 0 < ∑ i, ‖y i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    have hi' : 0 < ‖y i‖ := norm_pos_iff.2 hi
    exact Finset.sum_pos' (fun j _ => sq_nonneg ‖y j‖) ⟨i, Finset.mem_univ i, pow_pos hi' 2⟩
  have h7 : D ^ 2 ≤ fro M ^ 2 := le_of_mul_le_mul_right hsum hN
  have h8 : fro M ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (fro_nonneg M) hM 2
  have h9 : μ ^ 2 < D ^ 2 := pow_lt_pow_left₀ hDμ hμ two_ne_zero
  linarith

/-! ### The invariant subspace -/

/-- If `Y` solves the Riccati equation, the characteristic polynomial factorises. -/
lemma charpoly_of_riccati {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 2) n ℝ) (S : Matrix n (Fin 2) ℝ)
    (C₀ : Matrix n n ℝ) (Y : Matrix n (Fin 2) ℝ) (h : S + C₀ * Y - Y * (E + R * Y) = 0) :
    (Matrix.fromBlocks E R S C₀).charpoly = (E + R * Y).charpoly * (C₀ - Y * R).charpoly := by
  let T : Matrix (Fin 2 ⊕ n) (Fin 2 ⊕ n) ℝ := Matrix.fromBlocks 1 0 Y 1
  let T' : Matrix (Fin 2 ⊕ n) (Fin 2 ⊕ n) ℝ := Matrix.fromBlocks 1 0 (-Y) 1
  have hTT : T * T' = 1 := by
    change Matrix.fromBlocks 1 0 Y 1 * Matrix.fromBlocks 1 0 (-Y) 1 = _
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> simp
  have hprod : T' * (Matrix.fromBlocks E R S C₀ * T) =
      Matrix.fromBlocks (E + R * Y) R 0 (C₀ - Y * R) := by
    change Matrix.fromBlocks 1 0 (-Y) 1 *
      (Matrix.fromBlocks E R S C₀ * Matrix.fromBlocks 1 0 Y 1) = _
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.neg_mul]
    congr 1
    · rw [← h]
      abel
    · abel
  calc (Matrix.fromBlocks E R S C₀).charpoly
      = (Matrix.fromBlocks E R S C₀ * (T * T')).charpoly := by rw [hTT, Matrix.mul_one]
    _ = ((Matrix.fromBlocks E R S C₀ * T) * T').charpoly := by rw [Matrix.mul_assoc]
    _ = (T' * (Matrix.fromBlocks E R S C₀ * T)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (Matrix.fromBlocks (E + R * Y) R 0 (C₀ - Y * R)).charpoly := by rw [hprod]
    _ = _ := Matrix.charpoly_fromBlocks_zero₂₁ _ _ _

lemma fro_toBlocks {n : Type*} [Fintype n] (Q : Matrix (Fin 2 ⊕ n) (Fin 2 ⊕ n) ℝ) :
    fro Q.toBlocks₁₁ ≤ fro Q ∧ fro Q.toBlocks₁₂ ≤ fro Q ∧ fro Q.toBlocks₂₁ ≤ fro Q ∧
      fro Q.toBlocks₂₂ ≤ fro Q := by
  have hsplit : ∑ i, ∑ j, Q i j ^ 2 =
      (∑ i, ∑ j, Q.toBlocks₁₁ i j ^ 2 + ∑ i, ∑ j, Q.toBlocks₁₂ i j ^ 2) +
      (∑ i, ∑ j, Q.toBlocks₂₁ i j ^ 2 + ∑ i, ∑ j, Q.toBlocks₂₂ i j ^ 2) := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    rfl
  have h1 := fro_sum_nonneg Q.toBlocks₁₁
  have h2 := fro_sum_nonneg Q.toBlocks₁₂
  have h3 := fro_sum_nonneg Q.toBlocks₂₁
  have h4 := fro_sum_nonneg Q.toBlocks₂₂
  refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_,
    Real.sqrt_le_sqrt ?_⟩ <;> rw [hsplit] <;> linarith

/-- **The 2 x 2 reduction of Lemma 6(b).** -/
theorem block_reduction {n : Type*} [Fintype n] [DecidableEq n] {a h₂ ε X : ℝ} {k : n → ℝ}
    {Q : Matrix (Fin 2 ⊕ n) (Fin 2 ⊕ n) ℝ} (hQ : fro Q ≤ X) (ha : 99 / 100 ≤ a)
    (ha' : a ≤ 101 / 100) (hε : 0 < ε) (hX0 : 0 ≤ X) (hX : X ≤ ε / 100)
    (hh : 1 - 8 * X ≤ h₂) (hh1 : h₂ ≤ 1) (hk : ∀ i, k i ≤ 1 - ε) :
    ∃ (η : Matrix (Fin 2) (Fin 2) ℝ) (C' : Matrix n n ℝ), fro η ≤ 2 * (X ^ 2 / ε) ∧
      (Matrix.diagonal (Sum.elim ![a, a * h₂] fun i => a * k i) + Q).charpoly =
        (Matrix.diagonal ![a, a * h₂] + Q.toBlocks₁₁ + η).charpoly * C'.charpoly ∧
      ∀ z : ℂ, (C'.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
        z.re ≤ a * (1 - ε) + 51 / 50 * X := by
  obtain ⟨q11, q12, q21, q22⟩ := fro_toBlocks Q
  set Q₁ := Q.toBlocks₁₁ with hQ₁
  set R := Q.toBlocks₁₂ with hR
  set S := Q.toBlocks₂₁ with hS
  set Q₂ := Q.toBlocks₂₂ with hQ₂
  have p11 : fro Q₁ ≤ X := q11.trans hQ
  have p12 : fro R ≤ X := q12.trans hQ
  have p21 : fro S ≤ X := q21.trans hQ
  have p22 : fro Q₂ ≤ X := q22.trans hQ
  -- `E = a + A`, with `A` small
  let t : ℝ := a * h₂ - a
  let A : Matrix (Fin 2) (Fin 2) ℝ := Q₁ + Matrix.diagonal ![0, t]
  have ht : |t| ≤ 101 / 100 * (8 * X) := by
    have h1 : |t| = a * (1 - h₂) := by
      have h2 : t = -(a * (1 - h₂)) := by
        change a * h₂ - a = _
        ring
      rw [h2, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    rw [h1]
    exact mul_le_mul ha' (by linarith) (by linarith) (by norm_num)
  have hdiagt : fro (Matrix.diagonal ![0, t]) = |t| := by
    unfold fro
    have h1 : ∑ i : Fin 2, ∑ j : Fin 2, (Matrix.diagonal ![0, t]) i j ^ 2 = t ^ 2 := by
      simp [Fin.sum_univ_two, Matrix.diagonal_apply]
    rw [h1, Real.sqrt_sq_eq_abs]
  have hA : fro A ≤ 10 * X := by
    have h1 : fro A ≤ fro Q₁ + fro (Matrix.diagonal ![0, t]) := fro_add_le _ _
    rw [hdiagt] at h1
    linarith
  -- the fixed point map
  let D : n → ℝ := fun i => a * (1 - k i)
  have hD : ∀ i, 99 / 100 * ε ≤ D i := by
    intro i
    change 99 / 100 * ε ≤ a * (1 - k i)
    exact mul_le_mul ha (by linarith [hk i]) hε.le (by linarith)
  have hc0 : 0 < 99 / 100 * ε := by linarith
  have hDpos : ∀ i, 0 < D i := fun i => hc0.trans_le (hD i)
  let Φ : Matrix n (Fin 2) ℝ → Matrix n (Fin 2) ℝ :=
    fun Y => S + Q₂ * Y - Y * (R * Y) - Y * A
  let f : Matrix n (Fin 2) ℝ → Matrix n (Fin 2) ℝ :=
    fun Y => Matrix.of fun i j => (D i)⁻¹ * Φ Y i j
  have hdiv : ∀ Z Z' : Matrix n (Fin 2) ℝ, (∀ i j, Z i j = (D i)⁻¹ * Z' i j) →
      fro Z ≤ (99 / 100 * ε)⁻¹ * fro Z' := by
    intro Z Z' hZ
    refine fro_le_of_abs_le (inv_nonneg.2 hc0.le) fun i j => ?_
    rw [hZ i j, abs_mul, abs_of_pos (inv_pos.2 (hDpos i))]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc0 (hD i)) (abs_nonneg _)
  let r : ℝ := 2 * X / ε
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hε.le
  have hrε : r * ε = 2 * X := div_mul_cancel₀ (2 * X) hε.ne'
  have hr1 : r ≤ 1 / 50 := (div_le_iff₀ hε).2 (by linarith)
  have hXr : X * r ≤ X * (1 / 50) := mul_le_mul_of_nonneg_left hr1 hX0
  have hself : ∀ Y, fro Y ≤ r → fro (f Y) ≤ r := by
    intro Y hY
    have hY0 := fro_nonneg Y
    have g0 : fro (f Y) ≤ (99 / 100 * ε)⁻¹ * fro (Φ Y) := hdiv _ _ fun i j => rfl
    have g1 : fro (Φ Y) ≤ fro (S + Q₂ * Y - Y * (R * Y)) + fro (Y * A) := fro_sub_le _ _
    have g2 : fro (S + Q₂ * Y - Y * (R * Y)) ≤ fro (S + Q₂ * Y) + fro (Y * (R * Y)) :=
      fro_sub_le _ _
    have g3 : fro (S + Q₂ * Y) ≤ fro S + fro (Q₂ * Y) := fro_add_le _ _
    have g4 : fro (Q₂ * Y) ≤ X * r :=
      (fro_mul_le _ _).trans (mul_le_mul p22 hY hY0 hX0)
    have g5 : fro (R * Y) ≤ X * r :=
      (fro_mul_le _ _).trans (mul_le_mul p12 hY hY0 hX0)
    have g6 : fro (Y * (R * Y)) ≤ 1 / 50 * (X * r) :=
      (fro_mul_le _ _).trans (mul_le_mul (hY.trans hr1) g5 (fro_nonneg _) (by norm_num))
    have g7 : fro (Y * A) ≤ 1 / 50 * (10 * X) :=
      (fro_mul_le _ _).trans (mul_le_mul (hY.trans hr1) hA (fro_nonneg _) (by norm_num))
    have g8 : fro (Φ Y) ≤ 99 / 100 * ε * r := by
      have g9 : 99 / 100 * ε * r = 99 / 100 * (2 * X) := by rw [← hrε]; ring
      rw [g9]
      linarith
    exact g0.trans ((inv_mul_le_iff₀ hc0).2 g8)
  have hcontr : ∀ Y Z, fro Y ≤ r → fro Z ≤ r → fro (f Y - f Z) ≤ 1 / 2 * fro (Y - Z) := by
    intro Y Z hY hZ
    set V := Y - Z with hV
    have hV0 : 0 ≤ fro V := fro_nonneg V
    have hY0 := fro_nonneg Y
    have g0 : fro (f Y - f Z) ≤ (99 / 100 * ε)⁻¹ * fro (Φ Y - Φ Z) := by
      refine hdiv _ _ fun i j => ?_
      change (D i)⁻¹ * Φ Y i j - (D i)⁻¹ * Φ Z i j = (D i)⁻¹ * (Φ Y i j - Φ Z i j)
      ring
    have hΦ : Φ Y - Φ Z = Q₂ * V - V * (R * Y) - Z * (R * V) - V * A := by
      change (S + Q₂ * Y - Y * (R * Y) - Y * A) - (S + Q₂ * Z - Z * (R * Z) - Z * A) = _
      rw [hV]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    have g1 : fro (Q₂ * V - V * (R * Y) - Z * (R * V) - V * A) ≤
        fro (Q₂ * V - V * (R * Y) - Z * (R * V)) + fro (V * A) := fro_sub_le _ _
    have g2 : fro (Q₂ * V - V * (R * Y) - Z * (R * V)) ≤
        fro (Q₂ * V - V * (R * Y)) + fro (Z * (R * V)) := fro_sub_le _ _
    have g3 : fro (Q₂ * V - V * (R * Y)) ≤ fro (Q₂ * V) + fro (V * (R * Y)) := fro_sub_le _ _
    have g4 : fro (Q₂ * V) ≤ X * fro V :=
      (fro_mul_le _ _).trans (mul_le_mul_of_nonneg_right p22 hV0)
    have g5 : fro (R * Y) ≤ X := by
      have g : fro (R * Y) ≤ X * r := (fro_mul_le _ _).trans (mul_le_mul p12 hY hY0 hX0)
      linarith
    have g6 : fro (V * (R * Y)) ≤ fro V * X :=
      (fro_mul_le _ _).trans (mul_le_mul_of_nonneg_left g5 hV0)
    have g7 : fro (R * V) ≤ X * fro V :=
      (fro_mul_le _ _).trans (mul_le_mul_of_nonneg_right p12 hV0)
    have g8 : fro (Z * (R * V)) ≤ 1 * (X * fro V) :=
      (fro_mul_le _ _).trans (mul_le_mul (hZ.trans (hr1.trans (by norm_num))) g7
        (fro_nonneg _) (by norm_num))
    have g9 : fro (V * A) ≤ fro V * (10 * X) :=
      (fro_mul_le _ _).trans (mul_le_mul_of_nonneg_left hA hV0)
    have g10 : fro (Φ Y - Φ Z) ≤ 99 / 100 * ε * (1 / 2 * fro V) := by
      have g11 := mul_le_mul_of_nonneg_right hX hV0
      rw [hΦ]
      linarith [mul_nonneg hε.le hV0]
    exact g0.trans ((inv_mul_le_iff₀ hc0).2 g10)
  obtain ⟨Y, hYr, hYf⟩ := exists_fixed_matrix f hr0 hself hcontr
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, a * h₂] + Q₁
  let C₀ : Matrix n n ℝ := Matrix.diagonal (fun i => a * k i) + Q₂
  have hEA : E = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A := by
    ext i j
    change (Matrix.diagonal ![a, a * h₂] + Q₁) i j =
      (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Q₁ + Matrix.diagonal ![0, a * h₂ - a])) i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hric : S + C₀ * Y - Y * (E + R * Y) = 0 := by
    ext i j
    have h1 : (D i)⁻¹ * Φ Y i j = Y i j := congrFun (congrFun hYf i) j
    have h2 : Φ Y i j = D i * Y i j := by
      rw [← h1, mul_inv_cancel_left₀ (hDpos i).ne']
    have h3 : Φ Y i j = S i j + (Q₂ * Y) i j - (Y * (R * Y)) i j - (Y * A) i j := rfl
    have h4 : (C₀ * Y) i j = a * k i * Y i j + (Q₂ * Y) i j := by
      change ((Matrix.diagonal (fun i => a * k i) + Q₂) * Y) i j = _
      rw [Matrix.add_mul, Matrix.add_apply, Matrix.diagonal_mul]
    have h5 : (Y * (E + R * Y)) i j = a * Y i j + (Y * A) i j + (Y * (R * Y)) i j := by
      rw [hEA, Matrix.mul_add, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    have h6 : D i = a * (1 - k i) := rfl
    rw [Matrix.sub_apply, Matrix.add_apply, h4, h5, Matrix.zero_apply]
    rw [h3, h6] at h2
    linear_combination h2
  have hB : Matrix.diagonal (Sum.elim ![a, a * h₂] fun i => a * k i) + Q =
      Matrix.fromBlocks E R S C₀ := by
    have h1 : Q = Matrix.fromBlocks Q₁ R S Q₂ := (Matrix.fromBlocks_toBlocks Q).symm
    calc Matrix.diagonal (Sum.elim ![a, a * h₂] fun i => a * k i) + Q
        = Matrix.fromBlocks (Matrix.diagonal ![a, a * h₂]) 0 0
            (Matrix.diagonal fun i => a * k i) + Matrix.fromBlocks Q₁ R S Q₂ := by
          rw [Matrix.fromBlocks_diagonal, ← h1]
      _ = Matrix.fromBlocks E R S C₀ := by
          rw [Matrix.fromBlocks_add, zero_add, zero_add]
  have hRY : fro (R * Y) ≤ X * r :=
    (fro_mul_le _ _).trans (mul_le_mul p12 hYr (fro_nonneg _) hX0)
  have hYR : fro (Y * R) ≤ 1 / 50 * X :=
    (fro_mul_le _ _).trans (mul_le_mul (hYr.trans hr1) p12 (fro_nonneg _) (by norm_num))
  refine ⟨R * Y, C₀ - Y * R, ?_, ?_, ?_⟩
  · refine hRY.trans (le_of_eq ?_)
    change X * (2 * X / ε) = 2 * (X ^ 2 / ε)
    ring
  · rw [hB]
    exact charpoly_of_riccati E R S C₀ Y hric
  · intro z hz
    have h1 : C₀ - Y * R = Matrix.diagonal (fun i => a * k i) + (Q₂ - Y * R) := by
      change Matrix.diagonal (fun i => a * k i) + Q₂ - Y * R = _
      rw [add_sub_assoc]
    rw [h1] at hz
    refine root_re_le (τ := a * (1 - ε)) (μ := 51 / 50 * X) (fun i => ?_) ?_ hz
    · exact mul_le_mul_of_nonneg_left (hk i) (by linarith)
    · have h2 : fro (Q₂ - Y * R) ≤ fro Q₂ + fro (Y * R) := fro_sub_le _ _
      linarith

end B301Sharp

#check @B301Sharp.block_reduction
#print axioms B301Sharp.block_reduction
