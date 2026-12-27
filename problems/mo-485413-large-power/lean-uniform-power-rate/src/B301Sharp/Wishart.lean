/- PORT to Lean 4.34.1 of `B301Sharp/Wishart.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridge A7: the eigenvalue density of a sum of `k ≤ n` independent Gaussian rank-one matrices in
dimension `n`, tested against all measurable functions that are invariant under rotations.
Proof by adding one row at a time (`row_step`). -/
import B301Sharp.RowStep

open MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {n k m : ℕ}

/-! ### Rotation-invariant test functions -/

/-- `μ` followed by zeros. -/
def padDiag (n : ℕ) {k : ℕ} (μ : Fin k → ℝ) : Fin n → ℝ :=
  fun i => if h : (i : ℕ) < k then μ ⟨i, h⟩ else 0

/-- The diagonal matrix with entries `μ_1, …, μ_k, 0, …, 0`. -/
noncomputable def dmat (n : ℕ) {k : ℕ} (μ : Fin k → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (padDiag n μ)

/-- Measurable functions of a matrix that are invariant under orthogonal conjugation. -/
structure InvFun (n : ℕ) (Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞) : Prop where
  meas : Measurable fun M : Fin n → Fin n → ℝ => Ψ (Matrix.of M)
  inv : ∀ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 → ∀ M, Ψ (U * M * Uᵀ) = Ψ M

lemma InvFun.eq_diagonal {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞} (hΨ : InvFun n Ψ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Ψ A = Ψ (Matrix.diagonal hA.eigenvalues) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hs : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU : Uᵀ * U = 1 := by
    rw [← hs]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    rw [← hs]
    have h1 := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    exact h1
  exact (congrArg Ψ h2).trans (hΨ.inv U hU _)

/-- Symmetric matrices with the same characteristic polynomial give the same value. -/
lemma InvFun.congr_charpoly {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞} (hΨ : InvFun n Ψ)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A.charpoly = B.charpoly) : Ψ A = Ψ B := by
  rw [hΨ.eq_diagonal hA, hΨ.eq_diagonal hB,
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hA hB).2 h]

lemma isHermitian_dmat (μ : Fin k → ℝ) : (dmat n μ).IsHermitian :=
  Matrix.isHermitian_diagonal _

lemma isHermitian_vecMulVec (g : Fin n → ℝ) : (vecMulVec g g).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, star_trivial, mul_comm]

/-! ### Rotation invariance of the Gaussian -/

lemma sum_sq_mulVec {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (g : Fin n → ℝ) :
    ∑ i, (U *ᵥ g) i ^ 2 = ∑ i, g i ^ 2 := by
  have h1 : ∀ v : Fin n → ℝ, ∑ i, v i ^ 2 = v ⬝ᵥ v := fun v => by
    simp only [dotProduct, sq]
  rw [h1 (U *ᵥ g), h1 g, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma abs_det_of_orth {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) : |U.det| = 1 := by
  have h1 := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  rcases mul_self_eq_one_iff.1 h1 with h | h <;> simp [h]

theorem lintegral_rot {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f (U *ᵥ g) ∂gaussN n = ∫⁻ g, f g ∂gaussN n := by
  have hUm : Measurable fun g : Fin n → ℝ => U *ᵥ g :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' U)).measurable
  have hdet : U.det ≠ 0 := by
    intro h
    have h1 := abs_det_of_orth hU
    rw [h, abs_zero] at h1
    exact zero_ne_one h1
  have hmap : Measure.map (fun g : Fin n → ℝ => U *ᵥ g) volume = volume := by
    have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
    rw [abs_inv, abs_det_of_orth hU, inv_one, ENNReal.ofReal_one, one_smul] at h1
    exact h1
  let ρ : (Fin n → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, x i ^ 2) / 2))
  have hsq : Measurable fun x : Fin n → ℝ =>
      (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, x i ^ 2) / 2) := by fun_prop
  have hρ : Measurable ρ := hsq.ennreal_ofReal
  have e1 : ∫⁻ g, f (U *ᵥ g) ∂volume.withDensity ρ = ∫⁻ g, ρ g * f (U *ᵥ g) :=
    lintegral_withDensity_eq_lintegral_mul volume hρ (hf.comp hUm)
  have e2 : ∫⁻ g, f g ∂volume.withDensity ρ = ∫⁻ g, ρ g * f g :=
    lintegral_withDensity_eq_lintegral_mul volume hρ hf
  have hρf : Measurable fun x : Fin n → ℝ => ρ x * f x := hρ.mul hf
  have e3 : ∫⁻ g, ρ g * f g = ∫⁻ g, ρ (U *ᵥ g) * f (U *ᵥ g) := by
    have h := lintegral_map (μ := (volume : Measure (Fin n → ℝ))) hρf hUm
    rw [hmap] at h
    exact h
  have e4 : ∀ g : Fin n → ℝ, ρ g * f (U *ᵥ g) = ρ (U *ᵥ g) * f (U *ᵥ g) := by
    intro g
    have h2 : ρ (U *ᵥ g) = ρ g := by
      change ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (U *ᵥ g) i ^ 2) / 2)) =
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, g i ^ 2) / 2))
      rw [sum_sq_mulVec hU g]
    rw [h2]
  rw [gaussN_eq]
  change ∫⁻ g, f (U *ᵥ g) ∂volume.withDensity ρ = ∫⁻ g, f g ∂volume.withDensity ρ
  rw [e1, e2, e3]
  exact lintegral_congr e4

/-- Averaging over one more Gaussian row keeps the class of test functions. -/
lemma InvFun.average {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞} (hΨ : InvFun n Ψ) :
    InvFun n fun M => ∫⁻ g, Ψ (M + vecMulVec g g) ∂gaussN n := by
  have hadd : Measurable fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) =>
      fun i j : Fin n => p.1 i j + p.2 i * p.2 j := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    fun_prop
  have hm : Measurable fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) =>
      Ψ (Matrix.of fun i j => p.1 i j + p.2 i * p.2 j) := hΨ.meas.comp hadd
  have hm1 : Measurable fun M : Fin n → Fin n → ℝ =>
      ∫⁻ g, Ψ (Matrix.of fun i j => M i j + g i * g j) ∂gaussN n := hm.lintegral_prod_right'
  refine ⟨hm1, fun U hU M => ?_⟩
  have hpair : Measurable fun g : Fin n → ℝ =>
      ((fun i j => (U * M * Uᵀ) i j : Fin n → Fin n → ℝ), g) :=
    measurable_const.prodMk measurable_id
  have hm2 : Measurable fun g : Fin n → ℝ => Ψ (U * M * Uᵀ + vecMulVec g g) := hm.comp hpair
  change ∫⁻ g, Ψ (U * M * Uᵀ + vecMulVec g g) ∂gaussN n = ∫⁻ g, Ψ (M + vecMulVec g g) ∂gaussN n
  refine (lintegral_rot hU hm2).symm.trans (lintegral_congr fun g => ?_)
  change Ψ (U * M * Uᵀ + vecMulVec (U *ᵥ g) (U *ᵥ g)) = Ψ (M + vecMulVec g g)
  have h1 : U * M * Uᵀ + vecMulVec (U *ᵥ g) (U *ᵥ g) = U * (M + vecMulVec g g) * Uᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.vecMul_transpose]
  rw [h1]
  exact hΨ.inv U hU _

/-! ### Splitting the coordinates into old eigenvectors and kernel -/

/-- The first `k` indices and the last `m`. -/
def splitE (h : k + m = n) : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)

lemma padDiag_inl (h : k + m = n) (μ : Fin k → ℝ) (i : Fin k) :
    padDiag n μ (splitE h (Sum.inl i)) = μ i := by
  have h1 : ((splitE h (Sum.inl i) : Fin n) : ℕ) = i := by simp [splitE]
  have h2 : ((splitE h (Sum.inl i) : Fin n) : ℕ) < k := by
    rw [h1]
    exact i.2
  unfold padDiag
  rw [dif_pos h2]
  exact congrArg μ (Fin.ext h1)

lemma padDiag_inr (h : k + m = n) (μ : Fin k → ℝ) (l : Fin m) :
    padDiag n μ (splitE h (Sum.inr l)) = 0 := by
  have h1 : ((splitE h (Sum.inr l) : Fin n) : ℕ) = k + l := by simp [splitE]
  have h2 : ¬((splitE h (Sum.inr l) : Fin n) : ℕ) < k := by
    rw [h1]
    omega
  unfold padDiag
  rw [dif_neg h2]

lemma charpoly_dmat (h : k + m = n) (μ : Fin k → ℝ) : (dmat n μ).charpoly =
    Polynomial.X ^ m * ∏ j, (Polynomial.X - Polynomial.C (μ j)) := by
  rw [dmat, Matrix.charpoly_diagonal, ← Equiv.prod_comp (splitE h), Fintype.prod_sum_type]
  simp only [padDiag_inl, padDiag_inr, Polynomial.C_0, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [mul_comm]

/-- `(|kernel part of g|², g_1², …, g_k²)`. -/
noncomputable def yOf (h : k + (m + 1) = n) (g : Fin n → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (∑ l, g (splitE h (Sum.inr l)) ^ 2) fun i => g (splitE h (Sum.inl i)) ^ 2

/-- A vector with prescribed squared coordinates. -/
noncomputable def wOf (h : k + (m + 1) = n) (y : Fin (k + 1) → ℝ) : Fin n → ℝ := fun j =>
  Sum.elim (fun i : Fin k => √(y i.succ)) (fun l : Fin (m + 1) => if l = 0 then √(y 0) else 0)
    ((splitE h).symm j)

lemma yOf_wOf (h : k + (m + 1) = n) {y : Fin (k + 1) → ℝ} (hy : ∀ i, 0 ≤ y i) :
    yOf h (wOf h y) = y := by
  have h1 : ∑ l : Fin (m + 1), (if l = 0 then √(y 0) else 0) ^ 2 = y 0 := by
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero, Real.sq_sqrt (hy 0)]
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · change ∑ l, wOf h y (splitE h (Sum.inr l)) ^ 2 = y 0
    simp only [wOf, Equiv.symm_apply_apply, Sum.elim_inr]
    exact h1
  · change wOf h y (splitE h (Sum.inl i)) ^ 2 = y i.succ
    simp only [wOf, Equiv.symm_apply_apply, Sum.elim_inl]
    exact Real.sq_sqrt (hy _)

lemma measurable_yOf (h : k + (m + 1) = n) : Measurable (yOf h) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · change Measurable fun g : Fin n → ℝ => ∑ l, g (splitE h (Sum.inr l)) ^ 2
    fun_prop
  · change Measurable fun g : Fin n → ℝ => g (splitE h (Sum.inl i)) ^ 2
    fun_prop

lemma measurable_wOf (h : k + (m + 1) = n) : Measurable (wOf h) := by
  have key : ∀ s : Fin k ⊕ Fin (m + 1), Measurable fun y : Fin (k + 1) → ℝ =>
      Sum.elim (fun i : Fin k => √(y i.succ))
        (fun l : Fin (m + 1) => if l = 0 then √(y 0) else 0) s := by
    rintro (i | l)
    · exact Real.continuous_sqrt.measurable.comp (measurable_pi_apply (Fin.succ i))
    · by_cases hl : l = 0
      · simp only [Sum.elim_inr, if_pos hl]
        exact Real.continuous_sqrt.measurable.comp (measurable_pi_apply 0)
      · simp only [Sum.elim_inr, if_neg hl]
        exact measurable_const
  exact Measurable.of_eval fun j => key ((splitE h).symm j)

/-- In the split coordinates. -/
lemma dmat_add_reindex (h : k + (m + 1) = n) (μ : Fin k → ℝ) (g : Fin n → ℝ) :
    dmat n μ + vecMulVec g g = Matrix.reindex (splitE h) (splitE h)
      (Matrix.diagonal (Sum.elim μ fun _ : Fin (m + 1) => (0 : ℝ)) +
        vecMulVec (fun j => g (splitE h j)) fun j => g (splitE h j)) := by
  have hp : ∀ j, padDiag n μ (splitE h j) = Sum.elim μ (fun _ : Fin (m + 1) => (0 : ℝ)) j := by
    rintro (i | l)
    · exact padDiag_inl h μ i
    · exact padDiag_inr h μ l
  ext i j
  obtain ⟨i, rfl⟩ := (splitE h).surjective i
  obtain ⟨j, rfl⟩ := (splitE h).surjective j
  have hd : Matrix.diagonal (padDiag n μ) (splitE h i) (splitE h j) =
      Matrix.diagonal (Sum.elim μ fun _ : Fin (m + 1) => (0 : ℝ)) i j := by
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hp]
    · rw [Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ ((splitE h).injective.ne hij)]
  simp only [dmat, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, hd]

/-- The characteristic polynomial depends on `g` only through `yOf h g`. -/
lemma charpoly_congr_yOf (h : k + (m + 1) = n) (μ : Fin k → ℝ) {g g' : Fin n → ℝ}
    (hg : yOf h g = yOf h g') :
    (dmat n μ + vecMulVec g g).charpoly = (dmat n μ + vecMulVec g' g').charpoly := by
  refine poly_eq_of_eval (Set.finite_range (padDiag n μ)) fun t ht => ?_
  have h0 : ∀ i, t - padDiag n μ i ≠ 0 := fun i h => ht ⟨i, (sub_eq_zero.1 h).symm⟩
  have h1 : ∀ g : Fin n → ℝ, ∑ j, g j ^ 2 / (t - padDiag n μ j) =
      (∑ i : Fin k, yOf h g i.succ / (t - μ i)) + yOf h g 0 / t := by
    intro g
    have h2 : ∑ j, g j ^ 2 / (t - padDiag n μ j) =
        ∑ s, g (splitE h s) ^ 2 / (t - padDiag n μ (splitE h s)) :=
      (Equiv.sum_comp (splitE h) fun j => g j ^ 2 / (t - padDiag n μ j)).symm
    have h3 : ∑ l : Fin (m + 1), g (splitE h (Sum.inr l)) ^ 2 / t =
        (∑ l : Fin (m + 1), g (splitE h (Sum.inr l)) ^ 2) / t := (Finset.sum_div _ _ _).symm
    rw [h2, Fintype.sum_sum_type]
    simp only [padDiag_inl, padDiag_inr, sub_zero]
    rw [h3]
    rfl
  rw [dmat, eval_charpoly_rank_one (padDiag n μ) g h0, eval_charpoly_rank_one (padDiag n μ) g' h0,
    h1 g, h1 g', hg]

/-- The new eigenvalues. -/
lemma charpoly_new (h : k + (m + 1) = n) {μ : Fin k → ℝ} (hμ : μ ∈ ordPos k)
    {x : Fin (k + 1) → ℝ} {g : Fin n → ℝ}
    (hg : yOf h g = secMap (secC (zcons μ)) (zcons μ) x) :
    (dmat n μ + vecMulVec g g).charpoly = (dmat n x).charpoly := by
  rw [dmat_add_reindex h, Matrix.charpoly_reindex, charpoly_dmat (m := m) (by omega) x]
  exact charpoly_rank_one_kernel (zcons_strictMono hμ).injective (fun j => g (splitE h j)) x
    (congrFun hg 0).symm fun i => (congrFun hg i.succ).symm

/-! ### The law of `yOf` -/

/-- The laws of the coordinates of `yOf h g`. -/
noncomputable def nuY (k m : ℕ) : Fin (k + 1) → Measure ℝ :=
  Fin.cons (gammaMeasure (((m : ℝ) + 1) / 2) (1 / 2)) fun _ => gammaMeasure (1 / 2) (1 / 2)

instance (k m : ℕ) (i : Fin (k + 1)) : IsProbabilityMeasure (nuY k m i) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · change IsProbabilityMeasure (gammaMeasure (((m : ℝ) + 1) / 2) (1 / 2))
    exact isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  · change IsProbabilityMeasure (gammaMeasure (1 / 2) (1 / 2))
    exact isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

theorem map_yOf (h : k + (m + 1) = n) :
    (gaussN n).map (yOf h) = Measure.pi (nuY k m) := by
  haveI : IsProbabilityMeasure (gammaMeasure (((m : ℝ) + 1) / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  haveI : IsProbabilityMeasure (gammaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have h1 : MeasurePreserving (fun (g : Fin n → ℝ) (j : Fin k ⊕ Fin (m + 1)) => g (splitE h j))
      (gaussN n) (Measure.pi fun _ : Fin k ⊕ Fin (m + 1) => gaussianReal 0 1) := by
    have h0 := MeasurePreserving.symm _
      (measurePreserving_piCongrLeft (fun _ : Fin n => gaussianReal 0 1) (splitE h))
    exact h0
  have h2 : MeasurePreserving
      (fun g : Fin k ⊕ Fin (m + 1) → ℝ => ((fun i => g (Sum.inl i)), fun l => g (Sum.inr l)))
      (Measure.pi fun _ : Fin k ⊕ Fin (m + 1) => gaussianReal 0 1)
      ((gaussN k).prod (gaussN (m + 1))) := by
    have h0 := measurePreserving_sumPiEquivProdPi
      fun _ : Fin k ⊕ Fin (m + 1) => gaussianReal 0 1
    exact h0
  have h3 : MeasurePreserving (fun (u : Fin k → ℝ) (i : Fin k) => u i ^ 2) (gaussN k)
      (Measure.pi fun _ : Fin k => gammaMeasure (1 / 2) (1 / 2)) :=
    ⟨by fun_prop, map_sq_gaussN k⟩
  have h4 : MeasurePreserving (fun v : Fin (m + 1) → ℝ => ∑ l, v l ^ 2) (gaussN (m + 1))
      (gammaMeasure (((m : ℝ) + 1) / 2) (1 / 2)) := ⟨by fun_prop, map_sumSq m⟩
  have h7 : (fun j : Fin k => nuY k m (Fin.succAbove 0 j)) =
      fun _ => gammaMeasure (1 / 2) (1 / 2) := by
    funext j
    exact congrArg (nuY k m) (Fin.succAbove_zero_apply j)
  have h6 : (nuY k m 0).prod (Measure.pi fun j : Fin k => nuY k m (Fin.succAbove 0 j)) =
      (gammaMeasure (((m : ℝ) + 1) / 2) (1 / 2)).prod
        (Measure.pi fun _ : Fin k => gammaMeasure (1 / 2) (1 / 2)) :=
    congrArg (fun q : Fin k → Measure ℝ => (nuY k m 0).prod (Measure.pi q)) h7
  have h5 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
      ((gammaMeasure (((m : ℝ) + 1) / 2) (1 / 2)).prod
        (Measure.pi fun _ : Fin k => gammaMeasure (1 / 2) (1 / 2))) (Measure.pi (nuY k m)) := by
    have h0 := MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove (nuY k m) 0)
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    rw [← h6]
    exact h0.map_eq
  have h8 := h5.comp (Measure.measurePreserving_swap.comp ((h3.prod h4).comp (h2.comp h1)))
  refine Eq.trans ?_ h8.map_eq
  refine congrArg (fun q : (Fin n → ℝ) → Fin (k + 1) → ℝ => (gaussN n).map q) ?_
  funext g
  have h9 : MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 (yOf h g) =
      (∑ l, g (splitE h (Sum.inr l)) ^ 2, fun i : Fin k => g (splitE h (Sum.inl i)) ^ 2) :=
    Prod.ext rfl (funext fun j => congrArg (yOf h g) (Fin.succAbove_zero_apply j))
  exact ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm_apply_apply
    (yOf h g)).symm.trans
      (congrArg (fun q : ℝ × (Fin k → ℝ) =>
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm q) h9)

lemma gammaMeasure_restrict (a r : ℝ) :
    gammaMeasure a r = (volume.restrict (Ioi 0)).withDensity (gammaPDF a r) := by
  rw [gammaMeasure, ← withDensity_indicator (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
  refine withDensity_congr_ae ?_
  have h4 : ∀ᵐ y : ℝ, y ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h4] with y hy0
  by_cases hy : y ∈ Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, gammaPDF_of_neg (lt_of_le_of_ne (not_lt.1 hy) hy0)]

/-- Normalising constant of the density of `yOf`. -/
noncomputable def rowc (k m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2) *
    ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) ^ k

lemma rowc_pos (k m : ℕ) : 0 < rowc k m := by
  have h1 : 0 < Real.Gamma (((m : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  unfold rowc
  positivity

theorem lintegral_nuY (k m : ℕ) {H : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H y ∂Measure.pi (nuY k m) = ENNReal.ofReal (rowc k m) *
      ∫⁻ y in {y : Fin (k + 1) → ℝ | ∀ i, 0 < y i},
        ENNReal.ofReal (rowW ((m : ℝ) / 2) y) * H y := by
  let d : Fin (k + 1) → ℝ → ℝ≥0∞ :=
    Fin.cons (gammaPDF (((m : ℝ) + 1) / 2) (1 / 2)) fun _ => gammaPDF (1 / 2) (1 / 2)
  have hdm : ∀ i, Measurable (d i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · change Measurable fun x : ℝ => ENNReal.ofReal (gammaPDFReal (((m : ℝ) + 1) / 2) (1 / 2) x)
      exact (measurable_gammaPDFReal (((m : ℝ) + 1) / 2) (1 / 2)).ennreal_ofReal
    · change Measurable fun x : ℝ => ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) x)
      exact (measurable_gammaPDFReal (1 / 2) (1 / 2)).ennreal_ofReal
  have h1 : nuY k m = fun i => (volume.restrict (Ioi (0 : ℝ))).withDensity (d i) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact gammaMeasure_restrict (((m : ℝ) + 1) / 2) (1 / 2)
    · exact gammaMeasure_restrict (1 / 2) (1 / 2)
  haveI : ∀ i, SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).withDensity (d i)) := fun i => by
    have e : nuY k m i = (volume.restrict (Ioi (0 : ℝ))).withDensity (d i) := congrFun h1 i
    rw [← e]
    infer_instance
  have hO : {y : Fin (k + 1) → ℝ | ∀ i, 0 < y i} =
      Set.univ.pi fun _ : Fin (k + 1) => Ioi (0 : ℝ) := by
    ext z
    simp
  have hOm : MeasurableSet {y : Fin (k + 1) → ℝ | ∀ i, 0 < y i} := by
    rw [hO]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hprod : Measurable fun y : Fin (k + 1) → ℝ => ∏ i, d i (y i) :=
    Finset.measurable_fun_prod _ fun i _ => (hdm i).comp (measurable_pi_apply i)
  have hv : Measure.pi (fun _ : Fin (k + 1) => (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) =
      (volume : Measure (Fin (k + 1) → ℝ)).restrict {y : Fin (k + 1) → ℝ | ∀ i, 0 < y i} := by
    rw [hO, volume_pi]
    exact (Measure.restrict_pi_pi (fun _ : Fin (k + 1) => (volume : Measure ℝ))
      fun _ => Ioi (0 : ℝ)).symm
  have hdens : Measure.pi (nuY k m) =
      ((volume : Measure (Fin (k + 1) → ℝ)).restrict
        {y : Fin (k + 1) → ℝ | ∀ i, 0 < y i}).withDensity fun y => ∏ i, d i (y i) := by
    rw [← hv, h1]
    exact pi_withDensity (fun _ : Fin (k + 1) => (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) hdm
  have e1 : ∫⁻ y, H y ∂Measure.pi (nuY k m) =
      ∫⁻ y in {y : Fin (k + 1) → ℝ | ∀ i, 0 < y i}, (∏ i, d i (y i)) * H y := by
    rw [hdens]
    exact lintegral_withDensity_eq_lintegral_mul _ hprod hH
  have e2 : ∫⁻ y in {y : Fin (k + 1) → ℝ | ∀ i, 0 < y i}, ENNReal.ofReal (rowc k m) *
        (ENNReal.ofReal (rowW ((m : ℝ) / 2) y) * H y) =
      ENNReal.ofReal (rowc k m) * ∫⁻ y in {y : Fin (k + 1) → ℝ | ∀ i, 0 < y i},
        ENNReal.ofReal (rowW ((m : ℝ) / 2) y) * H y :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [e1, ← e2]
  refine setLIntegral_congr_fun hOm fun y hy => ?_
  change (∏ i, d i (y i)) * H y =
    ENNReal.ofReal (rowc k m) * (ENNReal.ofReal (rowW ((m : ℝ) / 2) y) * H y)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (rowc_pos k m).le]
  refine congrArg (fun q : ℝ≥0∞ => q * H y) ?_
  have hG0 : 0 < Real.Gamma (((m : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG1 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hc0 : 0 < (1 / 2 : ℝ) ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) hG0
  have hc1 : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) hG1
  have hy0 : 0 < y 0 := hy 0
  have h2 : ∀ i : Fin k, (y i.succ) ^ ((1 / 2 : ℝ) - 1) = (√(y i.succ))⁻¹ := by
    intro i
    have h5 : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
    rw [h5, Real.rpow_neg (hy i.succ).le, ← Real.sqrt_eq_rpow]
  have h3 : ((m : ℝ) + 1) / 2 - 1 = (m : ℝ) / 2 - 1 / 2 := by ring
  have h4 : Real.exp (-(∑ i, y i) / 2) =
      Real.exp (-(1 / 2 * y 0)) * Real.exp (∑ i : Fin k, -(1 / 2 * y i.succ)) := by
    rw [← Real.exp_add, Fin.sum_univ_succ, Finset.sum_neg_distrib, ← Finset.mul_sum]
    refine congrArg Real.exp ?_
    ring
  have hp0 : gammaPDF (((m : ℝ) + 1) / 2) (1 / 2) (y 0) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2) *
        y 0 ^ ((m : ℝ) / 2 - 1 / 2) * Real.exp (-(1 / 2 * y 0))) := by
    rw [gammaPDF_of_nonneg hy0.le, h3]
  have hp1 : ∀ i : Fin k, gammaPDF (1 / 2) (1 / 2) (y i.succ) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * (√(y i.succ))⁻¹ *
        Real.exp (-(1 / 2 * y i.succ))) := by
    intro i
    rw [gammaPDF_of_nonneg (hy i.succ).le, h2 i]
  have hp2 : ∏ i : Fin k, gammaPDF (1 / 2) (1 / 2) (y i.succ) =
      ENNReal.ofReal (∏ i : Fin k, ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
        (√(y i.succ))⁻¹ * Real.exp (-(1 / 2 * y i.succ)))) := by
    have h5 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * (√(y i.succ))⁻¹ *
          Real.exp (-(1 / 2 * y i.succ)) := fun i _ =>
      mul_nonneg (mul_nonneg hc1.le (inv_nonneg.2 (Real.sqrt_nonneg _))) (Real.exp_pos _).le
    exact (Finset.prod_congr rfl fun i _ => hp1 i).trans (ENNReal.ofReal_prod_of_nonneg h5).symm
  have hn0 : 0 ≤ (1 / 2 : ℝ) ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2) *
      y 0 ^ ((m : ℝ) / 2 - 1 / 2) * Real.exp (-(1 / 2 * y 0)) :=
    mul_nonneg (mul_nonneg hc0.le (Real.rpow_nonneg hy0.le _)) (Real.exp_pos _).le
  rw [Fin.prod_univ_succ]
  change gammaPDF (((m : ℝ) + 1) / 2) (1 / 2) (y 0) *
    ∏ i : Fin k, gammaPDF (1 / 2) (1 / 2) (y i.succ) =
      ENNReal.ofReal (rowc k m * rowW ((m : ℝ) / 2) y)
  rw [hp0, hp2, ← ENNReal.ofReal_mul hn0]
  refine congrArg ENNReal.ofReal ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, rowW, rowc, h4]
  ring

/-! ### Adding one row -/

theorem lintegral_add_row (h : k + (m + 1) = n) {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞}
    (hΨ : InvFun n Ψ) {μ : Fin k → ℝ} (hμ : μ ∈ ordPos k) :
    ∫⁻ g, Ψ (dmat n μ + vecMulVec g g) ∂gaussN n = ENNReal.ofReal (rowc k m) *
      ∫⁻ x in interlace (zcons μ),
        ENNReal.ofReal (|(vandermonde x).det| / |(vandermonde (zcons μ)).det|) *
          (ENNReal.ofReal (rowW ((m : ℝ) / 2) (secMap (secC (zcons μ)) (zcons μ) x)) *
            Ψ (dmat n x)) := by
  have hc := zcons_strictMono hμ
  let H : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun y =>
    Ψ (dmat n μ + vecMulVec (wOf h y) (wOf h y))
  have hherm : ∀ g : Fin n → ℝ, (dmat n μ + vecMulVec g g).IsHermitian := fun g =>
    (isHermitian_dmat μ).add (isHermitian_vecMulVec g)
  have hH : Measurable H := by
    have h1 : Measurable fun y : Fin (k + 1) → ℝ =>
        fun i j => dmat n μ i j + wOf h y i * wOf h y j := by
      refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      exact measurable_const.add (((measurable_pi_apply i).comp (measurable_wOf h)).mul
        ((measurable_pi_apply j).comp (measurable_wOf h)))
    exact hΨ.meas.comp h1
  have h1 : ∀ g : Fin n → ℝ, Ψ (dmat n μ + vecMulVec g g) = H (yOf h g) := by
    intro g
    change Ψ (dmat n μ + vecMulVec g g) =
      Ψ (dmat n μ + vecMulVec (wOf h (yOf h g)) (wOf h (yOf h g)))
    have hy0 : ∀ i, 0 ≤ yOf h g i := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · change 0 ≤ ∑ l, g (splitE h (Sum.inr l)) ^ 2
        exact Finset.sum_nonneg fun l _ => sq_nonneg _
      · change 0 ≤ g (splitE h (Sum.inl i)) ^ 2
        exact sq_nonneg _
    exact hΨ.congr_charpoly (hherm g) (hherm (wOf h (yOf h g)))
      (charpoly_congr_yOf h μ (yOf_wOf h hy0).symm)
  have e1 : ∫⁻ g, Ψ (dmat n μ + vecMulVec g g) ∂gaussN n =
      ∫⁻ y, H y ∂Measure.pi (nuY k m) := by
    rw [← map_yOf h, lintegral_map hH (measurable_yOf h)]
    exact lintegral_congr h1
  have e2 := lintegral_orthant_eq_interlace hc
    fun y => ENNReal.ofReal (rowW ((m : ℝ) / 2) y) * H y
  rw [e1, lintegral_nuY k m hH]
  refine congrArg (fun q : ℝ≥0∞ => ENNReal.ofReal (rowc k m) * q) (e2.trans ?_)
  refine setLIntegral_congr_fun (measurableSet_interlace _) fun x hx => ?_
  have hy : yOf h (wOf h (secMap (secC (zcons μ)) (zcons μ) x)) =
      secMap (secC (zcons μ)) (zcons μ) x := yOf_wOf h fun i => (secMap_pos hc hx i).le
  have h2 : H (secMap (secC (zcons μ)) (zcons μ) x) = Ψ (dmat n x) :=
    hΨ.congr_charpoly (hherm (wOf h (secMap (secC (zcons μ)) (zcons μ) x))) (isHermitian_dmat x)
      (charpoly_new h hμ hy)
  simp only [h2]

/-! ### The density -/

/-- The sum of the rank-one matrices of the rows of `G`. -/
noncomputable def gramS (G : Fin k → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j, vecMulVec (G j) (G j)

lemma gramS_apply (G : Fin k → Fin n → ℝ) (i j : Fin n) :
    gramS G i j = ∑ l, G l i * G l j := by
  simp only [gramS, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The normalising constant, built up one row at a time. -/
noncomputable def wishC (n : ℕ) : ℕ → ℝ≥0∞
  | 0 => 1
  | k + 1 => wishC n k * (ENNReal.ofReal (rowc k (n - k - 1)) * daConst k)

lemma wishC_ne_zero (n : ℕ) : ∀ k, wishC n k ≠ 0
  | 0 => one_ne_zero
  | k + 1 => mul_ne_zero (wishC_ne_zero n k)
      (mul_ne_zero (ENNReal.ofReal_pos.2 (rowc_pos _ _)).ne' (daConst_pos k))

lemma wishC_ne_top (n : ℕ) : ∀ k, wishC n k ≠ ⊤
  | 0 => ENNReal.one_ne_top
  | k + 1 => ENNReal.mul_ne_top (wishC_ne_top n k)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (daConst_ne_top k))

lemma measurable_dmat {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞} (hΨ : InvFun n Ψ) :
    Measurable fun x : Fin k → ℝ => Ψ (dmat n x) := by
  have h1 : Measurable fun x : Fin k → ℝ => fun i j => dmat n x i j := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [dmat, Matrix.diagonal_apply, padDiag]
    split_ifs <;> fun_prop
  exact hΨ.meas.comp h1

/-- **Eigenvalue density (bridge A7).** For `k ≤ n` independent standard Gaussian rows in dimension
`n` and every measurable rotation-invariant `Ψ ≥ 0`, the expectation of `Ψ` of the Gram sum is the
integral of `Ψ(diag(μ, 0))` against the weight
`∏ μ_i^{(n-k-1)/2} e^{-μ_i/2} |Δ(μ)|` on `0 < μ_1 < ⋯ < μ_k`, times a finite nonzero constant. -/
theorem wishart_density (n : ℕ) : ∀ (k : ℕ), k ≤ n →
    ∀ {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞}, InvFun n Ψ →
    ∫⁻ G : Fin k → Fin n → ℝ, Ψ (gramS G) ∂(Measure.pi fun _ => gaussN n) =
      wishC n k * ∫⁻ μ in ordPos k,
        ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) μ) * Ψ (dmat n μ) := by
  intro k
  induction k with
  | zero =>
    intro _ Ψ _
    have h1 : ∀ G : Fin 0 → Fin n → ℝ, Ψ (gramS G) = Ψ 0 := fun G => by
      simp only [gramS, Finset.univ_eq_empty, Finset.sum_empty]
    have h2 : ordPos 0 = Set.univ :=
      Set.eq_univ_of_forall fun a => ⟨fun i => i.elim0, fun i => i.elim0⟩
    have h3 : ∀ μ : Fin 0 → ℝ,
        ENNReal.ofReal (wishW (((n : ℝ) - ((0 : ℕ) : ℝ) - 1) / 2) μ) * Ψ (dmat n μ) = Ψ 0 := by
      intro μ
      have h4 : dmat n μ = 0 := by
        have h5 : padDiag n μ = 0 := by
          funext i
          simp [padDiag]
        rw [dmat, h5]
        exact Matrix.diagonal_zero'
      have h6 : wishW (((n : ℝ) - ((0 : ℕ) : ℝ) - 1) / 2) μ = 1 := by simp [wishW]
      rw [h4, h6, ENNReal.ofReal_one, one_mul]
    have h7 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [volume_pi, Measure.pi_univ]
      simp
    have e1 : ∫⁻ G : Fin 0 → Fin n → ℝ, Ψ (gramS G) ∂(Measure.pi fun _ => gaussN n) = Ψ 0 := by
      rw [lintegral_congr h1, lintegral_const, measure_univ, mul_one]
    have e2 : ∫⁻ μ in ordPos 0,
        ENNReal.ofReal (wishW (((n : ℝ) - ((0 : ℕ) : ℝ) - 1) / 2) μ) * Ψ (dmat n μ) = Ψ 0 := by
      rw [h2, Measure.restrict_univ, lintegral_congr h3, lintegral_const, h7, mul_one]
    refine e1.trans (Eq.trans ?_ (congrArg (fun q : ℝ≥0∞ => wishC n 0 * q) e2).symm)
    exact (one_mul (Ψ 0)).symm
  | succ k ih =>
    intro hk Ψ hΨ
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n - k - 1 := ⟨_, rfl⟩
    have h : k + (m + 1) = n := by omega
    have hnr : (n : ℝ) = (k : ℝ) + ((m : ℝ) + 1) := by exact_mod_cast h.symm
    have hw : wishC n (k + 1) = wishC n k * (ENNReal.ofReal (rowc k m) * daConst k) := by
      subst hm
      rfl
    let f : (Fin n → ℝ) × (Fin k → Fin n → ℝ) → ℝ≥0∞ := fun p =>
      Ψ (gramS p.2 + vecMulVec p.1 p.1)
    have hf : Measurable f := by
      have h1 : Measurable fun p : (Fin n → ℝ) × (Fin k → Fin n → ℝ) =>
          fun i j : Fin n => (∑ l, p.2 l i * p.2 l j) + p.1 i * p.1 j := by
        refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
        fun_prop
      have h2 : f = fun p : (Fin n → ℝ) × (Fin k → Fin n → ℝ) =>
          Ψ (Matrix.of fun i j => (∑ l, p.2 l i * p.2 l j) + p.1 i * p.1 j) := by
        funext p
        have h3 : gramS p.2 + vecMulVec p.1 p.1 =
            Matrix.of fun i j => (∑ l, p.2 l i * p.2 l j) + p.1 i * p.1 j := by
          ext i j
          rw [Matrix.add_apply, gramS_apply, Matrix.vecMulVec_apply, Matrix.of_apply]
        exact congrArg Ψ h3
      rw [h2]
      exact hΨ.meas.comp h1
    have h2 : ∀ G : Fin (k + 1) → Fin n → ℝ, Ψ (gramS G) =
        f (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin n → ℝ) 0 G) := by
      intro G
      have h3 : gramS G =
          gramS (fun j : Fin k => G (Fin.succAbove 0 j)) + vecMulVec (G 0) (G 0) := by
        unfold gramS
        rw [Fin.sum_univ_succAbove (fun j => vecMulVec (G j) (G j)) 0, add_comm]
      exact congrArg Ψ h3
    have h1 : ∫⁻ G : Fin (k + 1) → Fin n → ℝ, Ψ (gramS G) ∂(Measure.pi fun _ => gaussN n) =
        ∫⁻ p, f p ∂((gaussN n).prod (Measure.pi fun _ : Fin k => gaussN n)) :=
      (lintegral_congr h2).trans
        ((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussN n) 0).lintegral_comp hf)
    have h4 : ∫⁻ p, f p ∂((gaussN n).prod (Measure.pi fun _ : Fin k => gaussN n)) =
        ∫⁻ G : Fin k → Fin n → ℝ, ∫⁻ g, Ψ (gramS G + vecMulVec g g) ∂gaussN n
          ∂(Measure.pi fun _ => gaussN n) := lintegral_prod_symm' f hf
    have h5 : ∫⁻ G : Fin k → Fin n → ℝ, ∫⁻ g, Ψ (gramS G + vecMulVec g g) ∂gaussN n
          ∂(Measure.pi fun _ => gaussN n) =
        wishC n k * ∫⁻ μ in ordPos k, ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) μ) *
          ∫⁻ g, Ψ (dmat n μ + vecMulVec g g) ∂gaussN n := ih (by omega) hΨ.average
    have hp : ((n : ℝ) - k - 1) / 2 = (m : ℝ) / 2 := by
      rw [hnr]
      ring
    have hp' : ((n : ℝ) - ((k + 1 : ℕ) : ℝ) - 1) / 2 = (m : ℝ) / 2 - 1 / 2 := by
      rw [hnr]
      push_cast
      ring
    have hstep : ∫⁻ μ in ordPos k, ENNReal.ofReal (wishW ((m : ℝ) / 2) μ) *
          ∫⁻ g, Ψ (dmat n μ + vecMulVec g g) ∂gaussN n =
        ENNReal.ofReal (rowc k m) * (daConst k * ∫⁻ x in ordPos (k + 1),
          ENNReal.ofReal (wishW ((m : ℝ) / 2 - 1 / 2) x) * Ψ (dmat n x)) := by
      refine Eq.trans ?_ (congrArg (fun q : ℝ≥0∞ => ENNReal.ofReal (rowc k m) * q)
        (row_step ((m : ℝ) / 2) (measurable_dmat hΨ)))
      refine Eq.trans ?_ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      refine setLIntegral_congr_fun (measurableSet_ordPos k) fun μ hμ => ?_
      change ENNReal.ofReal (wishW ((m : ℝ) / 2) μ) *
        ∫⁻ g, Ψ (dmat n μ + vecMulVec g g) ∂gaussN n = _
      rw [lintegral_add_row h hΨ hμ]
      exact mul_left_comm _ _ _
    refine h1.trans (h4.trans (h5.trans ?_))
    rw [hp, hp', hstep, hw, mul_assoc, mul_assoc]

end B301Sharp

#print axioms B301Sharp.wishart_density
