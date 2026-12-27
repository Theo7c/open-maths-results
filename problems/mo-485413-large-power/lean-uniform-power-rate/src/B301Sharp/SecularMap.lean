/- PORT to Lean 4.34.1 of `B301Sharp/SecularMap.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- The change of variables behind the eigenvalue density.
For fixed distinct `a_i`, the map `x ↦ (c_i ∏_j (x_j - a_i))_i` is injective on increasing `x` and
has Jacobian `|∏ c_i| |Δ(a)| |Δ(x)|`, `Δ` the Vandermonde determinant. Mathlib only. -/
import Mathlib

open MeasureTheory Set Finset Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {n : ℕ}

/-! ### The determinant -/

/-- `M_ij = ∏_{l ≠ j} (x_l - a_i)`. -/
def lagNum (x a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∏ l ∈ univ.erase j, (x l - a i)

lemma exists_coeffs (x : Fin n → ℝ) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ, ∀ a, lagNum x a = vandermonde a * C := by
  let p : Fin n → Polynomial ℝ := fun j =>
    ∏ l ∈ univ.erase j, (Polynomial.C (x l) - Polynomial.X)
  have hp : ∀ j, (p j).natDegree < n := by
    intro j
    have hn : 0 < n := j.pos
    have h1 : (p j).natDegree ≤ ∑ l ∈ univ.erase j, 1 := by
      refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    have h2 : ∑ l ∈ (univ : Finset (Fin n)).erase j, 1 = n - 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  refine ⟨Matrix.of fun k j => (p j).coeff k, fun a => ?_⟩
  ext i j
  have h1 : (p j).eval (a i) = lagNum x a i j := by
    simp only [p, lagNum, Matrix.of_apply, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [← h1, Polynomial.eval_eq_sum_range' (hp j), Finset.sum_range, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vandermonde_apply, Matrix.of_apply, mul_comm]

lemma lagNum_self (x : Fin n → ℝ) :
    lagNum x x = Matrix.diagonal fun j => ∏ l ∈ univ.erase j, (x l - x j) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, lagNum, Matrix.of_apply]
  · rw [Matrix.diagonal_apply_ne _ hij, lagNum, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩) (sub_self _)

lemma prod_off_diag (x : Fin n → ℝ) :
    ∏ j, ∏ l ∈ univ.erase j, |x l - x j| = |(vandermonde x).det| ^ 2 := by
  have hsplit : ∀ j : Fin n, ∏ l ∈ univ.erase j, |x l - x j| =
      (∏ l ∈ Finset.Ioi j, |x l - x j|) * ∏ l ∈ Finset.Iio j, |x l - x j| := by
    intro j
    rw [← Finset.prod_union]
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext l
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      exact ne_iff_gt_or_lt
    · refine Finset.disjoint_left.2 fun l h1 h2 => ?_
      exact lt_asymm (Finset.mem_Ioi.1 h1) (Finset.mem_Iio.1 h2)
  have hV : |(vandermonde x).det| = ∏ j, ∏ l ∈ Finset.Ioi j, |x l - x j| := by
    rw [det_vandermonde, Finset.abs_prod]
    exact Finset.prod_congr rfl fun j _ => Finset.abs_prod _ _
  have hswap : ∏ j, ∏ l ∈ Finset.Iio j, |x l - x j| = ∏ j, ∏ l ∈ Finset.Ioi j, |x l - x j| := by
    rw [Finset.prod_comm' (t' := univ) (s' := fun l => Finset.Ioi l) (by simp)]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun l _ => abs_sub_comm _ _
  simp only [hsplit, Finset.prod_mul_distrib]
  rw [hswap, ← hV, sq]

/-- `|det (∏_{l ≠ j} (x_l - a_i))| = |Δ(a)| |Δ(x)|`. -/
theorem abs_det_lagNum {x : Fin n → ℝ} (hx : Function.Injective x) (a : Fin n → ℝ) :
    |(lagNum x a).det| = |(vandermonde a).det| * |(vandermonde x).det| := by
  obtain ⟨C, hC⟩ := exists_coeffs x
  have h1 : |(vandermonde x).det| * |C.det| = |(vandermonde x).det| ^ 2 := by
    rw [← abs_mul, ← Matrix.det_mul, ← hC x, lagNum_self, Matrix.det_diagonal, ← prod_off_diag,
      Finset.abs_prod]
    exact Finset.prod_congr rfl fun j _ => Finset.abs_prod _ _
  have h2 : |(vandermonde x).det| ≠ 0 := abs_ne_zero.2 (det_vandermonde_ne_zero_iff.2 hx)
  have h3 : |C.det| = |(vandermonde x).det| := by
    rw [sq] at h1
    exact mul_left_cancel₀ h2 h1
  rw [hC a, Matrix.det_mul, abs_mul, h3]

/-! ### The map -/

/-- `x ↦ (c_i ∏_j (x_j - a_i))_i`. -/
def secMap (c a x : Fin n → ℝ) : Fin n → ℝ := fun i => c i * ∏ j, (x j - a i)

lemma hasFDerivAt_secMap (c a x : Fin n → ℝ) :
    HasFDerivAt (secMap c a)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.diagonal c * lagNum x a))) x := by
  rw [hasFDerivAt_pi']
  intro i
  have h1 : ∀ j ∈ (univ : Finset (Fin n)), HasFDerivAt (fun y : Fin n → ℝ => y j - a i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
    fun j _ => (hasFDerivAt_apply j x).sub_const (a i)
  have h2 := (HasFDerivAt.finsetProd h1).const_mul (c i)
  refine h2.congr_fderiv ?_
  ext v
  simp [Matrix.mulVec, dotProduct, lagNum, Matrix.diagonal_mul, Finset.mul_sum, mul_assoc]

lemma injOn_secMap {c a : Fin n → ℝ} (hc : ∀ i, c i ≠ 0) (ha : Function.Injective a) :
    InjOn (secMap c a) {x | StrictMono x} := by
  intro x hx x' hx' h
  have hpr : ∀ i, ∏ j, (x j - a i) = ∏ j, (x' j - a i) := fun i =>
    mul_left_cancel₀ (hc i) (congrFun h i)
  let P : (Fin n → ℝ) → Polynomial ℝ := fun y => ∏ j, (Polynomial.X - Polynomial.C (y j))
  have hmon : ∀ y, (P y).Monic := fun y => Polynomial.monic_prod_X_sub_C _ _
  have hdeg : ∀ y, (P y).degree = n := fun y => by
    simp only [P, Polynomial.degree_prod, Polynomial.degree_X_sub_C, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have heval : ∀ y t, (P y).eval t = (-1) ^ n * ∏ j, (y j - t) := fun y t => by
    have h1 : ∏ j, (t - y j) = ∏ j, -(y j - t) :=
      Finset.prod_congr rfl fun j _ => (neg_sub _ _).symm
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [h1, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hPP : P x = P x' := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := univ) (v := a) ha.injOn ?_ ?_
    · have h1 := Polynomial.degree_sub_lt_left ((hdeg x).trans (hdeg x').symm) (hmon x).ne_zero
        ((hmon x).leadingCoeff.trans (hmon x').leadingCoeff.symm)
      rwa [hdeg, ← Fintype.card_fin n, ← Finset.card_univ] at h1
    · intro i _
      rw [heval, heval, hpr i]
  have hsub : ∀ y y', P y = P y' → range y ⊆ range y' := by
    rintro y y' hyy _ ⟨j, rfl⟩
    have h1 : (P y).eval (y j) = 0 := by
      rw [heval, Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero]
    rw [hyy] at h1
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_eq_zero_iff] at h1
    obtain ⟨k, -, hk⟩ := h1
    exact ⟨k, (sub_eq_zero.1 hk).symm⟩
  exact (StrictMono.range_inj hx hx').1 ((hsub _ _ hPP).antisymm (hsub _ _ hPP.symm))

/-- **Change of variables.** -/
theorem lintegral_image_secMap {c a : Fin n → ℝ} (hc : ∀ i, c i ≠ 0) (ha : Function.Injective a)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) (hsm : ∀ x ∈ s, StrictMono x)
    (g : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ y in secMap c a '' s, g y = ∫⁻ x in s, ENNReal.ofReal (|∏ i, c i| *
      (|(vandermonde a).det| * |(vandermonde x).det|)) * g (secMap c a x) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x _ => (hasFDerivAt_secMap c a x).hasFDerivWithinAt)
    ((injOn_secMap hc ha).mono hsm)]
  refine setLIntegral_congr_fun hs fun x hx => ?_
  have h1 : |(LinearMap.toContinuousLinearMap
      (Matrix.toLin' (Matrix.diagonal c * lagNum x a))).det| =
      |∏ i, c i| * (|(vandermonde a).det| * |(vandermonde x).det|) := by
    rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', Matrix.det_mul,
      Matrix.det_diagonal, abs_mul, abs_det_lagNum (hsm x hx).injective]
  simp only [h1]

/-! ### The image of the interlacing region -/

/-- `a_0 < x_0 < a_1 < x_1 < ⋯ < a_{n-1} < x_{n-1}`. -/
def interlace (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, a i < x i) ∧ ∀ i j, i < j → x i < a j}

lemma strictMono_of_interlace {a x : Fin n → ℝ} (hx : x ∈ interlace a) : StrictMono x :=
  fun i j hij => (hx.2 i j hij).trans (hx.1 j)

lemma measurableSet_interlace (a : Fin n → ℝ) : MeasurableSet (interlace a) := by
  have h : interlace a = (⋂ i, {x | a i < x i}) ∩ ⋂ i, ⋂ j, ⋂ (_ : i < j), {x | x i < a j} := by
    ext x
    simp [interlace]
  rw [h]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_)
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
  · exact measurableSet_lt measurable_const (measurable_pi_apply i)
  · exact measurableSet_lt (measurable_pi_apply i) measurable_const

/-- `c_i = 1/∏_{j ≠ i} (a_j - a_i)`. -/
noncomputable def secC (a : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (∏ j ∈ univ.erase i, (a j - a i))⁻¹

lemma secC_ne_zero {a : Fin n → ℝ} (ha : Function.Injective a) (i : Fin n) : secC a i ≠ 0 :=
  inv_ne_zero (Finset.prod_ne_zero_iff.2 fun _ hj =>
    sub_ne_zero.2 (ha.ne (Finset.ne_of_mem_erase hj)))

lemma secMap_pos {a x : Fin n → ℝ} (ha : StrictMono a) (hx : x ∈ interlace a) (i : Fin n) :
    0 < secMap (secC a) a x i := by
  have h1 : secMap (secC a) a x i =
      (x i - a i) * ∏ j ∈ univ.erase i, ((x j - a i) / (a j - a i)) := by
    rw [secMap, secC, Finset.prod_div_distrib, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
    ring
  rw [h1]
  refine mul_pos (sub_pos.2 (hx.1 i)) (Finset.prod_pos fun j hj => ?_)
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.2 (hx.2 j i h)) (sub_neg.2 (ha h))
  · exact div_pos (sub_pos.2 ((ha h).trans (hx.1 j))) (sub_pos.2 (ha h))

lemma exists_zero_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {u v : ℝ} (huv : u < v)
    (h : f u * f v < 0) : ∃ t, u < t ∧ t < v ∧ f t = 0 := by
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo' huv.le hf.continuousOn ⟨h2, h1⟩
    exact ⟨t, ht.1, ht.2, h0⟩
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo huv.le hf.continuousOn ⟨h1, h2⟩
    exact ⟨t, ht.1, ht.2, h0⟩

/-- Consecutive `∏_{j ≠ i} (a_i - a_j)` have opposite signs. -/
lemma sign_step {a : Fin n → ℝ} (ha : StrictMono a) {i i' : Fin n} (hii : (i' : ℕ) = i + 1) :
    (∏ j ∈ univ.erase i, (a i - a j)) * (∏ j ∈ univ.erase i', (a i' - a j)) < 0 := by
  have hlt : i < i' := by rw [Fin.lt_def]; omega
  have h1 : i' ∈ univ.erase i := Finset.mem_erase.2 ⟨hlt.ne', Finset.mem_univ _⟩
  have h2 : i ∈ univ.erase i' := Finset.mem_erase.2 ⟨hlt.ne, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ h1, ← Finset.mul_prod_erase _ _ h2,
    Finset.erase_right_comm (a := i') (b := i)]
  have h3 : 0 < (∏ j ∈ (univ.erase i).erase i', (a i - a j)) *
      ∏ j ∈ (univ.erase i).erase i', (a i' - a j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun j hj => ?_
    have hj1 : j ≠ i' := Finset.ne_of_mem_erase hj
    have hj2 : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    rcases lt_or_gt_of_ne hj2 with h | h
    · exact mul_pos (sub_pos.2 (ha h)) (sub_pos.2 (ha (h.trans hlt)))
    · have h' : i' < j := by
        have h4 : (j : ℕ) ≠ i' := fun h5 => hj1 (Fin.ext h5)
        rw [Fin.lt_def] at h ⊢
        omega
      exact mul_pos_of_neg_of_neg (sub_neg.2 (ha h)) (sub_neg.2 (ha h'))
  have h4 := mul_pos (sub_pos.2 (ha hlt)) (sub_pos.2 (ha hlt))
  nlinarith [mul_pos h4 h3]

/-- Every positive `y` comes from an interlacing `x`: the roots of the secular polynomial. -/
lemma exists_interlace {a : Fin n → ℝ} (ha : StrictMono a) {y : Fin n → ℝ} (hy : ∀ i, 0 < y i) :
    ∃ x ∈ interlace a, secMap (secC a) a x = y := by
  let A : Polynomial ℝ := ∏ j, (Polynomial.X - Polynomial.C (a j))
  let B : Polynomial ℝ := ∑ i, Polynomial.C (y i) *
    ∏ j ∈ univ.erase i, (Polynomial.X - Polynomial.C (a j))
  let s : Fin n → ℝ := fun i => ∏ j ∈ univ.erase i, (a i - a j)
  have hAm : A.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hAd : A.degree = n := by
    simp only [A, Polynomial.degree_prod, Polynomial.degree_X_sub_C, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hBd : B.degree < A.degree := by
    rw [hAd]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i _ => ?_)
    have hn : 0 < n := i.pos
    refine (Polynomial.degree_C_mul (hy i).ne').trans_lt ?_
    simp only [Polynomial.degree_prod, Polynomial.degree_X_sub_C, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    first
      | exact WithBot.coe_lt_coe.2 (Nat.sub_lt hn one_pos)
      | exact Nat.cast_lt.2 (Nat.sub_lt hn one_pos)
  have hPm : (A - B).Monic := hAm.sub_of_left hBd
  have hPd : (A - B).degree = n := (Polynomial.degree_sub_eq_left_of_degree_lt hBd).trans hAd
  have hcont : Continuous fun t => (A - B).eval t := (A - B).continuous
  have hval : ∀ i, (A - B).eval (a i) = -(y i * s i) := by
    intro i
    have h1 : A.eval (a i) = 0 := by
      simp only [A, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have h2 : B.eval (a i) = y i * s i := by
      simp only [B, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ _) h)
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ i⟩) (sub_self _),
        mul_zero]
    rw [Polynomial.eval_sub, h1, h2, zero_sub]
  have hroot : ∀ i, ∃ t, a i < t ∧ (∀ j, i < j → t < a j) ∧ (A - B).eval t = 0 := by
    intro i
    by_cases hi : (i : ℕ) + 1 < n
    · let i' : Fin n := ⟨i + 1, hi⟩
      have hlt : i < i' := by rw [Fin.lt_def]; exact Nat.lt_succ_self _
      have hneg : (A - B).eval (a i) * (A - B).eval (a i') < 0 := by
        rw [hval, hval]
        have h1 : s i * s i' < 0 := sign_step ha rfl
        nlinarith [mul_pos (hy i) (hy i')]
      obtain ⟨t, h1, h2, h3⟩ := exists_zero_of_mul_neg hcont (ha hlt) hneg
      refine ⟨t, h1, fun j hj => h2.trans_le (ha.monotone ?_), h3⟩
      rw [Fin.le_def]
      exact Nat.succ_le_of_lt hj
    · have hs : 0 < s i := Finset.prod_pos fun j hj => sub_pos.2 (ha (by
        have h1 : (j : ℕ) ≠ i := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        have h2 := j.isLt
        rw [Fin.lt_def]
        omega))
      have hlim := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (A - B)
        (by rw [hPd]; exact_mod_cast i.pos) (by rw [hPm.leadingCoeff]; exact zero_le_one)
      obtain ⟨T, hT, hT'⟩ := ((hlim.eventually_gt_atTop 0).and
        (Filter.eventually_gt_atTop (a i))).exists
      have hneg : (A - B).eval (a i) * (A - B).eval T < 0 := by
        rw [hval]
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (hy i) hs)) hT
      obtain ⟨t, h1, -, h3⟩ := exists_zero_of_mul_neg hcont hT' hneg
      refine ⟨t, h1, fun j hj => ?_, h3⟩
      have h4 := j.isLt
      rw [Fin.lt_def] at hj
      omega
  choose x hx1 hx2 hx3 using hroot
  have hxi : x ∈ interlace a := ⟨hx1, hx2⟩
  refine ⟨x, hxi, ?_⟩
  let X' : Polynomial ℝ := ∏ j, (Polynomial.X - Polynomial.C (x j))
  have hXm : X'.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hXd : X'.degree = n := by
    simp only [X', Polynomial.degree_prod, Polynomial.degree_X_sub_C, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hEq : A - B = X' := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := univ) (v := x)
      (strictMono_of_interlace hxi).injective.injOn ?_ ?_
    · have h1 := Polynomial.degree_sub_lt_left (hPd.trans hXd.symm) hPm.ne_zero
        (hPm.leadingCoeff.trans hXm.leadingCoeff.symm)
      rwa [hPd, ← Fintype.card_fin n, ← Finset.card_univ] at h1
    · intro i _
      rw [hx3 i]
      simp only [X', Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)).symm
  funext i
  have h1 : ∏ j, (a i - x j) = -(y i * s i) := by
    rw [← hval i, hEq]
    simp only [X', Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
  have h2 : ∏ j, (x j - a i) = (-1) ^ n * ∏ j, (a i - x j) := by
    rw [Finset.prod_congr rfl fun j _ => (neg_sub (a i) (x j)).symm, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin]
  have h3 : ∏ j ∈ univ.erase i, (a j - a i) = (-1) ^ (n - 1) * s i := by
    rw [Finset.prod_congr rfl fun j _ => (neg_sub (a i) (a j)).symm, Finset.prod_neg,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have h4 : ((-1 : ℝ)) ^ n = (-1) ^ (n - 1) * (-1) := by
    rw [← pow_succ, Nat.sub_add_cancel i.pos]
  have h5 : ∏ j ∈ univ.erase i, (a j - a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 (ha.injective.ne (Finset.ne_of_mem_erase hj))
  have h6 : ∏ j, (x j - a i) = y i * ∏ j ∈ univ.erase i, (a j - a i) := by
    rw [h2, h1, h3, h4]
    ring
  rw [secMap, secC, h6, mul_comm (y i), inv_mul_cancel_left₀ h5]

lemma image_interlace {a : Fin n → ℝ} (ha : StrictMono a) :
    secMap (secC a) a '' interlace a = {y | ∀ i, 0 < y i} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    exact secMap_pos ha hx i
  · intro hy
    obtain ⟨x, hx, h⟩ := exists_interlace ha hy
    exact ⟨x, hx, h⟩

/-- **The secular change of variables.** For fixed increasing `a`, integrating over all positive
weights `y` is integrating over all `x` interlacing with `a`, with Jacobian `Δ(x)/Δ(a)`. -/
theorem lintegral_orthant_eq_interlace {a : Fin n → ℝ} (ha : StrictMono a)
    (g : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ y in {y | ∀ i, 0 < y i}, g y = ∫⁻ x in interlace a,
      ENNReal.ofReal (|(vandermonde x).det| / |(vandermonde a).det|) *
        g (secMap (secC a) a x) := by
  rw [← image_interlace ha, lintegral_image_secMap (secC_ne_zero ha.injective) ha.injective
    (measurableSet_interlace a) (fun _ h => strictMono_of_interlace h)]
  have hV : |(vandermonde a).det| ≠ 0 :=
    abs_ne_zero.2 (det_vandermonde_ne_zero_iff.2 ha.injective)
  have hc : |∏ i, secC a i| = (|(vandermonde a).det| ^ 2)⁻¹ := by
    simp only [secC, Finset.prod_inv_distrib, abs_inv, Finset.abs_prod]
    rw [prod_off_diag]
  have h1 : ∀ x : Fin n → ℝ, |∏ i, secC a i| *
      (|(vandermonde a).det| * |(vandermonde x).det|) =
      |(vandermonde x).det| / |(vandermonde a).det| := by
    intro x
    rw [hc]
    field_simp
  simp only [h1]

end B301Sharp

#print axioms B301Sharp.abs_det_lagNum
#print axioms B301Sharp.lintegral_image_secMap
#print axioms B301Sharp.lintegral_orthant_eq_interlace
