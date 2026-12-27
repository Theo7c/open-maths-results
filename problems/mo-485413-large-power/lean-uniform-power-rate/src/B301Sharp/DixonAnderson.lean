/- PORT to Lean 4.34.1 of `B301Sharp/DixonAnderson.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- The Dixon-Anderson integral with all exponents 1/2: integrating out the old eigenvalues.
The last point is sent to infinity by `u = 1/(x_k - a)`; then `lintegral_orthant_eq_interlace`
applies. -/
import B301Sharp.SecularMap

open MeasureTheory Set Finset Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {n k : ℕ}

/-- `∏_j (t - x_j) = ∏_j (t - a_j) - Σ_i y_i ∏_{j ≠ i} (t - a_j)` with `y = secMap (secC a) a x`. -/
theorem secular_identity {a : Fin n → ℝ} (ha : Function.Injective a) (x : Fin n → ℝ) (t : ℝ) :
    ∏ j, (t - x j) = ∏ j, (t - a j) -
      ∑ i, secMap (secC a) a x i * ∏ j ∈ univ.erase i, (t - a j) := by
  let y := secMap (secC a) a x
  let A : Polynomial ℝ := ∏ j, (Polynomial.X - Polynomial.C (a j))
  let X' : Polynomial ℝ := ∏ j, (Polynomial.X - Polynomial.C (x j))
  let B : Polynomial ℝ := ∑ i, Polynomial.C (y i) *
    ∏ j ∈ univ.erase i, (Polynomial.X - Polynomial.C (a j))
  have hdeg : ∀ z : Fin n → ℝ, (∏ j, (Polynomial.X - Polynomial.C (z j))).degree = ((n : ℕ) : WithBot ℕ) := fun z => by
    simp only [Polynomial.degree_prod, Polynomial.degree_X_sub_C, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hmon : ∀ z : Fin n → ℝ, (∏ j, (Polynomial.X - Polynomial.C (z j))).Monic := fun z =>
    Polynomial.monic_prod_X_sub_C _ _
  have hBd : B.degree < ((n : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i _ => ?_)
    refine (Polynomial.degree_mul_le _ _).trans_lt
      ((add_le_add Polynomial.degree_C_le le_rfl).trans_lt ?_)
    rw [zero_add]
    simp only [Polynomial.degree_prod, Polynomial.degree_X_sub_C, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact WithBot.coe_lt_coe.2 (Nat.sub_lt i.pos one_pos)
  have hd1 : (A - X').degree < ((n : ℕ) : WithBot ℕ) := by
    have h1 := Polynomial.degree_sub_lt_left ((hdeg a).trans (hdeg x).symm) (hmon a).ne_zero
      ((hmon a).leadingCoeff.trans (hmon x).leadingCoeff.symm)
    rwa [hdeg a] at h1
  have hEq : A - X' = B := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := univ) (v := a) ha.injOn ?_ ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hd1 hBd)
    · intro i _
      have h1 : A.eval (a i) = 0 := by
        simp only [A, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      have h2 : B.eval (a i) = y i * ∏ j ∈ univ.erase i, (a i - a j) := by
        simp only [B, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        refine Finset.sum_eq_single i (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ _) h)
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hl.symm, Finset.mem_univ i⟩) (sub_self _),
          mul_zero]
      have h3 : X'.eval (a i) = ∏ j, (a i - x j) := by
        simp only [X', Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
      have h4 : ∏ j, (x j - a i) = (-1) ^ n * ∏ j, (a i - x j) := by
        rw [Finset.prod_congr rfl fun j _ => (neg_sub (a i) (x j)).symm, Finset.prod_neg,
          Finset.card_univ, Fintype.card_fin]
      have h5 : ∏ j ∈ univ.erase i, (a j - a i) =
          (-1) ^ (n - 1) * ∏ j ∈ univ.erase i, (a i - a j) := by
        rw [Finset.prod_congr rfl fun j _ => (neg_sub (a i) (a j)).symm, Finset.prod_neg,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have h6 : ((-1 : ℝ)) ^ n = (-1) ^ (n - 1) * (-1) := by
        rw [← pow_succ, Nat.sub_add_cancel i.pos]
      have h7 : ∏ j ∈ univ.erase i, (a j - a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj =>
        sub_ne_zero.2 (ha.ne (Finset.ne_of_mem_erase hj))
      have h8 : y i * ∏ j ∈ univ.erase i, (a j - a i) = ∏ j, (x j - a i) := by
        change (∏ j ∈ univ.erase i, (a j - a i))⁻¹ * (∏ j, (x j - a i)) * _ = _
        field_simp
      have h9 : ((-1 : ℝ)) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [Polynomial.eval_sub, h1, h2, h3, zero_sub]
      rw [h4, h5, h6] at h8
      apply mul_left_cancel₀ h9
      linear_combination -h8
  have h := congrArg (Polynomial.eval t) hEq
  simp only [A, X', B, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C] at h
  change _ = _ - ∑ i, y i * _
  linarith

/-- Change of variables one coordinate at a time. -/
theorem lintegral_image_coord {f f' : Fin n → ℝ → ℝ} {s : Set (Fin n → ℝ)} (hs : MeasurableSet s)
    (hf : ∀ u ∈ s, ∀ i, HasDerivAt (f i) (f' i (u i)) (u i))
    (hinj : InjOn (fun (u : Fin n → ℝ) i => f i (u i)) s) (g : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ y in (fun (u : Fin n → ℝ) i => f i (u i)) '' s, g y =
      ∫⁻ u in s, ENNReal.ofReal |∏ i, f' i (u i)| * g fun i => f i (u i) := by
  have hd : ∀ u ∈ s, HasFDerivWithinAt (fun (u : Fin n → ℝ) i => f i (u i))
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (Matrix.diagonal fun i => f' i (u i)))) s u := by
    intro u hu
    refine HasFDerivAt.hasFDerivWithinAt ?_
    rw [hasFDerivAt_pi']
    intro i
    have h1 : HasFDerivAt (fun v : Fin n → ℝ => v i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) u :=
      hasFDerivAt_apply i u
    refine ((hf u hu i).comp_hasFDerivAt u h1).congr_fderiv ?_
    ext v
    simp [Matrix.mulVec_diagonal]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hinj]
  refine setLIntegral_congr_fun hs fun u _ => ?_
  have h1 : (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (Matrix.diagonal fun i => f' i (u i)))).det = ∏ i, f' i (u i) := by
    rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', Matrix.det_diagonal]
  simp only [h1]

/-- `x_0 < a_0 < x_1 < a_1 < ⋯ < a_{k-1} < x_k`. -/
def between (x : Fin (k + 1) → ℝ) : Set (Fin k → ℝ) :=
  {a | ∀ i, x i.castSucc < a i ∧ a i < x i.succ}

/-- The points `1/(x_k - x_j)`. -/
noncomputable def invPts (x : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  fun j => (x (Fin.last k) - x j.castSucc)⁻¹

section Points

variable {x : Fin (k + 1) → ℝ}

lemma sub_last_pos (hx : StrictMono x) (j : Fin k) : 0 < x (Fin.last k) - x j.castSucc :=
  sub_pos.2 (hx (Fin.castSucc_lt_last j))

lemma invPts_pos (hx : StrictMono x) (j : Fin k) : 0 < invPts x j := inv_pos.2 (sub_last_pos hx j)

lemma invPts_strictMono (hx : StrictMono x) : StrictMono (invPts x) := fun i j hij => by
  refine (inv_lt_inv₀ (sub_last_pos hx i) (sub_last_pos hx j)).2 ?_
  have h := hx (Fin.castSucc_lt_castSucc_iff.2 hij)
  linarith

/-- The Möbius map sends the interlacing region of `invPts x` onto `between x`. -/
lemma image_mobius (hx : StrictMono x) :
    (fun (u : Fin k → ℝ) i => x (Fin.last k) - (u i)⁻¹) '' interlace (invPts x) = between x := by
  ext a
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    have hu0 : 0 < u i := (invPts_pos hx i).trans (hu.1 i)
    constructor
    · have h1 := (inv_lt_inv₀ hu0 (invPts_pos hx i)).2 (hu.1 i)
      rw [invPts, inv_inv] at h1
      change _ < x (Fin.last k) - (u i)⁻¹
      linarith
    · change x (Fin.last k) - (u i)⁻¹ < _
      rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨j, hj⟩ | hj
      · have hij : i < j := by
          have h2 := congrArg Fin.val hj
          rw [Fin.val_succ, Fin.val_castSucc] at h2
          rw [Fin.lt_def]
          omega
        have h1 := (inv_lt_inv₀ (invPts_pos hx j) hu0).2 (hu.2 i j hij)
        rw [invPts, inv_inv] at h1
        rw [hj]
        linarith
      · rw [hj]
        have h1 := inv_pos.2 hu0
        linarith
  · intro ha
    have hlast : ∀ i, a i < x (Fin.last k) := fun i =>
      (ha i).2.trans_le (hx.monotone (Fin.le_last _))
    refine ⟨fun i => (x (Fin.last k) - a i)⁻¹, ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
    · refine (inv_lt_inv₀ (sub_last_pos hx i) (sub_pos.2 (hlast i))).2 ?_
      linarith [(ha i).1]
    · refine (inv_lt_inv₀ (sub_pos.2 (hlast i)) (sub_last_pos hx j)).2 ?_
      have h1 : i.succ ≤ j.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        exact hij
      linarith [(ha i).2, hx.monotone h1]
    · funext i
      change x (Fin.last k) - ((x (Fin.last k) - a i)⁻¹)⁻¹ = a i
      rw [inv_inv, sub_sub_cancel]

end Points

lemma prod_inv_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (√(f i))⁻¹ = (√(∏ i ∈ s, f i))⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj),
      Real.sqrt_mul (hf i (Finset.mem_insert_self i s)), mul_inv]

/-- Vandermonde determinant after inversion of the points. -/
lemma vandermonde_mobius (L : ℝ) {u : Fin k → ℝ} (hu : ∀ i, 0 < u i) :
    |(vandermonde fun i => L - (u i)⁻¹).det| * (∏ i, u i) ^ k =
      |(vandermonde u).det| * ∏ i, u i := by
  have hU : 0 < ∏ i, u i := Finset.prod_pos fun i _ => hu i
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, ← prod_off_diag, ← prod_off_diag]
  have h1 : ∀ j, (∏ l ∈ univ.erase j, |(L - (u l)⁻¹) - (L - (u j)⁻¹)|) *
      ((∏ i, u i) * u j ^ k) = (∏ l ∈ univ.erase j, |u l - u j|) * u j ^ 2 := by
    intro j
    have h2 : (∏ i, u i) * u j ^ k = (u j * u j) * ∏ l ∈ univ.erase j, (u l * u j) := by
      have h3 : (∏ i, u i) * u j ^ k = ∏ l, (u l * u j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h3, ← Finset.mul_prod_erase univ _ (Finset.mem_univ j)]
    have h4 : ∀ l, |(L - (u l)⁻¹) - (L - (u j)⁻¹)| * (u l * u j) = |u l - u j| := by
      intro l
      have h5 : 0 < u l * u j := mul_pos (hu l) (hu j)
      have h6 : (L - (u l)⁻¹) - (L - (u j)⁻¹) = (u l - u j) / (u l * u j) := by
        have := (hu l).ne'
        have := (hu j).ne'
        field_simp
        ring
      rw [h6, abs_div, abs_of_pos h5, div_mul_cancel₀ _ h5.ne']
    rw [h2, mul_left_comm, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun l _ => h4 l]
    ring
  have h2 : ((∏ i, u i) ^ k) ^ 2 = ∏ j, ((∏ i, u i) * u j ^ k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow]
    ring
  rw [h2, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => h1 j,
    Finset.prod_mul_distrib, Finset.prod_pow]

/-- The square-root bookkeeping. `U = ∏u`, `Q = ∏p`, `R = ∏∏|u-p|`, `V = |Δ(p)|`. -/
lemma sqrt_bookkeeping {U Q R V : ℝ} (hU : 0 < U) (hQ : 0 < Q) (hR : 0 < R) (hV : 0 < V) (m : ℕ) :
    (U ^ 2)⁻¹ * (U / U ^ m) * (√(U⁻¹ * (R / (U ^ m * Q ^ m))))⁻¹ =
      V⁻¹ * ((√(R / V ^ 2 * Q))⁻¹ * (√(U / Q))⁻¹ ^ (m + 1)) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  have h1 : ((√(U / Q))⁻¹ ^ (m + 1)) ^ 2 = (U / Q)⁻¹ ^ (m + 1) := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by positivity)]
  rw [mul_pow, mul_pow V⁻¹, mul_pow (√(R / V ^ 2 * Q))⁻¹, h1, inv_pow (√_), inv_pow (√_),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [inv_div, div_pow]
  field_simp
  ring

/-- The constant of the integral. -/
noncomputable def daConst (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ z in {z : Fin k → ℝ | ∀ i, 0 < z i},
    ENNReal.ofReal ((∏ i, (√(z i))⁻¹) * (√(1 + ∑ i, z i))⁻¹ ^ (k + 1))

/-- The pointwise identity behind the integral. -/
lemma da_pointwise {x : Fin (k + 1) → ℝ} (hx : StrictMono x) {u : Fin k → ℝ}
    (hu : u ∈ interlace (invPts x)) :
    |∏ i, (u i ^ 2)⁻¹| * (|(vandermonde fun i => x (Fin.last k) - (u i)⁻¹).det| *
        ∏ i, ∏ j, (√|x j - (x (Fin.last k) - (u i)⁻¹)|)⁻¹) =
      |(vandermonde u).det| / |(vandermonde (invPts x)).det| *
        ((∏ i, (√(secMap (secC (invPts x)) (invPts x) u i * invPts x i))⁻¹) *
          (√(1 + ∑ i, secMap (secC (invPts x)) (invPts x) u i / invPts x i))⁻¹ ^ (k + 1)) := by
  set p := invPts x with hp
  set y := secMap (secC p) p u with hy
  set L := x (Fin.last k) with hL
  have hpm : StrictMono p := invPts_strictMono hx
  have hp0 : ∀ i, 0 < p i := invPts_pos hx
  have hu0 : ∀ i, 0 < u i := fun i => (hp0 i).trans (hu.1 i)
  have hy0 : ∀ i, 0 < y i := secMap_pos hpm hu
  have hU : 0 < ∏ i, u i := Finset.prod_pos fun i _ => hu0 i
  have hQ : 0 < ∏ i, p i := Finset.prod_pos fun i _ => hp0 i
  have hV : 0 < |(vandermonde p).det| :=
    abs_pos.2 (det_vandermonde_ne_zero_iff.2 hpm.injective)
  have hne : ∀ i j, u i - p j ≠ 0 := by
    intro i j
    rcases lt_or_ge i j with h | h
    · exact (sub_neg.2 (hu.2 i j h)).ne
    · exact (sub_pos.2 ((hpm.monotone h).trans_lt (hu.1 i))).ne'
  set R := ∏ i, ∏ j, |u i - p j| with hR
  have hR0 : 0 < R := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => abs_pos.2 (hne i j)
  -- the double product of distances
  have h1 : ∏ i, ∏ j, |x j - (L - (u i)⁻¹)| =
      (∏ i, u i)⁻¹ * (R / ((∏ i, u i) ^ k * (∏ i, p i) ^ k)) := by
    have h2 : ∀ i, ∏ j, |x j - (L - (u i)⁻¹)| =
        (u i)⁻¹ * ((∏ j, |u i - p j|) / (u i ^ k * ∏ j, p j)) := by
      intro i
      have h3 : ∀ j : Fin k, |x j.castSucc - (L - (u i)⁻¹)| = |u i - p j| / (u i * p j) := by
        intro j
        have h4 : x j.castSucc = L - (p j)⁻¹ := by
          rw [hp, invPts, inv_inv, sub_sub_cancel]
        have h5 : x j.castSucc - (L - (u i)⁻¹) = -((u i - p j) / (u i * p j)) * 1 := by
          rw [h4]
          have := (hu0 i).ne'
          have := (hp0 j).ne'
          field_simp
          ring
        rw [h5, mul_one, abs_neg, abs_div, abs_of_pos (mul_pos (hu0 i) (hp0 j))]
      rw [Fin.prod_univ_castSucc, Finset.prod_congr rfl fun j _ => h3 j, Finset.prod_div_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hL,
        sub_sub_cancel, abs_of_pos (inv_pos.2 (hu0 i)), mul_comm]
    rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have h2 : ∏ i, ∏ j, (√|x j - (L - (u i)⁻¹)|)⁻¹ =
      (√((∏ i, u i)⁻¹ * (R / ((∏ i, u i) ^ k * (∏ i, p i) ^ k))))⁻¹ := by
    rw [← h1, Finset.prod_congr rfl fun i _ => prod_inv_sqrt univ _ fun j _ => abs_nonneg _]
    exact prod_inv_sqrt univ _ fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _
  -- the product of the weights
  have h3 : ∏ i, y i = R / |(vandermonde p).det| ^ 2 := by
    have h4 : ∏ i, y i = |∏ i, y i| := (abs_of_pos (Finset.prod_pos fun i _ => hy0 i)).symm
    have h5 : ∀ i, |y i| = (∏ j ∈ univ.erase i, |p j - p i|)⁻¹ * ∏ j, |u j - p i| := by
      intro i
      rw [hy, secMap, secC, abs_mul, abs_inv, Finset.abs_prod, Finset.abs_prod]
    rw [h4, Finset.abs_prod, Finset.prod_congr rfl fun i _ => h5 i, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, prod_off_diag, Finset.prod_comm, ← hR]
    ring
  have h4 : ∏ i, (√(y i * p i))⁻¹ = (√(R / |(vandermonde p).det| ^ 2 * ∏ i, p i))⁻¹ := by
    rw [prod_inv_sqrt univ _ fun i _ => (mul_pos (hy0 i) (hp0 i)).le, Finset.prod_mul_distrib, h3]
  -- the sum of the weights: the secular identity at `0`
  have h5 : 1 + ∑ i, y i / p i = (∏ i, u i) / ∏ i, p i := by
    have h6 := secular_identity hpm.injective u 0
    have h7 : ∀ z : Fin k → ℝ, ∏ j, (0 - z j) = (-1) ^ k * ∏ j, z j := fun z => by
      rw [Finset.prod_congr rfl fun j _ => zero_sub (z j), Finset.prod_neg, Finset.card_univ,
        Fintype.card_fin]
    have h8 : ∀ i, y i * ∏ j ∈ univ.erase i, (0 - p j) =
        -((-1) ^ k * ((∏ j, p j) * (y i / p i))) := by
      intro i
      have h9 := h7 p
      rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i)] at h9
      have h10 := (hp0 i).ne'
      field_simp
      linear_combination (-(y i)) * h9
    rw [h7, h7, Finset.sum_congr rfl fun i _ => h8 i, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at h6
    have h9 : ((-1 : ℝ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [eq_div_iff hQ.ne']
    apply mul_left_cancel₀ h9
    linear_combination -h6
  have h6 : |∏ i, (u i ^ 2)⁻¹| = ((∏ i, u i) ^ 2)⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow, abs_of_pos (by positivity)]
  have h7 : |(vandermonde fun i => L - (u i)⁻¹).det| =
      |(vandermonde u).det| * ((∏ i, u i) / (∏ i, u i) ^ k) := by
    rw [← mul_div_assoc, eq_div_iff (by positivity)]
    exact vandermonde_mobius L hu0
  rw [h2, h4, h5, h6, h7]
  have h8 := sqrt_bookkeeping hU hQ hR0 hV k
  rw [div_eq_mul_inv |(vandermonde u).det|]
  linear_combination |(vandermonde u).det| * h8

/-- **Dixon-Anderson integral, exponents 1/2.** The value does not depend on `x`. -/
theorem dixon_anderson {x : Fin (k + 1) → ℝ} (hx : StrictMono x) :
    ∫⁻ a in between x, ENNReal.ofReal (|(vandermonde a).det| * ∏ i, ∏ j, (√|x j - a i|)⁻¹) =
      daConst k := by
  set p := invPts x with hp
  have hpm : StrictMono p := invPts_strictMono hx
  have hp0 : ∀ i, 0 < p i := invPts_pos hx
  -- step 1: the Möbius map
  have h1 := lintegral_image_coord (f := fun _ t => x (Fin.last k) - t⁻¹)
    (f' := fun _ t => (t ^ 2)⁻¹) (measurableSet_interlace p)
    (fun u hu i => by
      have h0 : u i ≠ 0 := ((hp0 i).trans (hu.1 i)).ne'
      simpa using (hasDerivAt_inv h0).const_sub (x (Fin.last k)))
    (fun u _ u' _ h => funext fun i => by
      have h2 : x (Fin.last k) - (u i)⁻¹ = x (Fin.last k) - (u' i)⁻¹ := congrFun h i
      exact inv_injective (by linarith))
    (fun a => ENNReal.ofReal (|(vandermonde a).det| * ∏ i, ∏ j, (√|x j - a i|)⁻¹))
  rw [hp, image_mobius hx, ← hp] at h1
  rw [h1]
  -- step 2: the secular map
  let G : (Fin k → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal ((∏ i, (√(y i * p i))⁻¹) *
    (√(1 + ∑ i, y i / p i))⁻¹ ^ (k + 1))
  have h2 : ∫⁻ y in {y : Fin k → ℝ | ∀ i, 0 < y i}, G y = daConst k := by
    -- step 3: scaling
    have h3 := lintegral_image_coord (f := fun i t => p i * t) (f' := fun i _ => p i)
      (s := {z : Fin k → ℝ | ∀ i, 0 < z i})
      (by
        rw [setOf_forall]
        exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
          (measurable_pi_apply i))
      (fun u _ i => by simpa using (hasDerivAt_id (u i)).const_mul (p i))
      (fun u _ u' _ h => funext fun i => mul_left_cancel₀ (hp0 i).ne' (congrFun h i)) G
    have h4 : (fun (u : Fin k → ℝ) i => p i * u i) '' {z : Fin k → ℝ | ∀ i, 0 < z i} =
        {y | ∀ i, 0 < y i} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩ i
        exact mul_pos (hp0 i) (hz i)
      · intro hy
        exact ⟨fun i => y i / p i, fun i => div_pos (hy i) (hp0 i),
          funext fun i => mul_div_cancel₀ _ (hp0 i).ne'⟩
    rw [h4] at h3
    rw [h3, daConst]
    refine setLIntegral_congr_fun (by
        rw [setOf_forall]
        exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
          (measurable_pi_apply i)) fun z hz => ?_
    have hQ : 0 < ∏ i, p i := Finset.prod_pos fun i _ => hp0 i
    change ENNReal.ofReal |∏ i, p i| * ENNReal.ofReal _ = _
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos hQ]
    congr 1
    have h5 : ∀ i, p i * z i / p i = z i := fun i => mul_div_cancel_left₀ _ (hp0 i).ne'
    have h6 : ∀ i, (√(p i * z i * p i))⁻¹ = (p i)⁻¹ * (√(z i))⁻¹ := by
      intro i
      rw [show p i * z i * p i = p i ^ 2 * z i by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (hp0 i).le, mul_inv]
    simp only [h5, h6]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hQ.ne', one_mul]
  rw [← h2, lintegral_orthant_eq_interlace hpm G]
  refine setLIntegral_congr_fun (measurableSet_interlace p) fun u hu => ?_
  change ENNReal.ofReal |∏ i, (u i ^ 2)⁻¹| * ENNReal.ofReal _ =
    ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  exact da_pointwise hx hu

end B301Sharp

#check @B301Sharp.dixon_anderson
#print axioms B301Sharp.dixon_anderson
#print axioms B301Sharp.secular_identity
