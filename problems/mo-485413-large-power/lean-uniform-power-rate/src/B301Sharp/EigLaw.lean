/- PORT to Lean 4.34.1 of `B301Sharp/EigLaw.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridge A8: the ordered eigenvalues of a symmetric matrix are a measurable function of the matrix
(by the Lusin-Souslin theorem), and the density of the ordered eigenvalues. -/
import B301Sharp.Wishart

open MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {n k m : ℕ}

/-- The values at `0, 1, …, n` of the monic polynomial with roots `v`. -/
noncomputable def polyVals (v : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun i => ∏ j, (((i : ℕ) : ℝ) - v j)

lemma continuous_polyVals : Continuous (polyVals : (Fin n → ℝ) → Fin (n + 1) → ℝ) := by
  refine continuous_pi fun i => ?_
  change Continuous fun v : Fin n → ℝ => ∏ j, (((i : ℕ) : ℝ) - v j)
  exact continuous_finsetProd _ fun j _ => continuous_const.sub (continuous_apply j)

lemma sort_map_antitone {v : Fin n → ℝ} (hv : Antitone v) :
    (Multiset.map v Finset.univ.val).sort (· ≥ ·) = List.ofFn v := by
  simp_rw [Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hv.sortedGE_ofFn

lemma roots_prod_X_sub (v : Fin n → ℝ) :
    (∏ j, (Polynomial.X - Polynomial.C (v j))).roots = Multiset.map v Finset.univ.val := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun j _ => Polynomial.X_sub_C_ne_zero _)]
  simp

lemma poly_eq_of_polyVals {v w : Fin n → ℝ} (h : polyVals v = polyVals w) :
    ∏ j, (Polynomial.X - Polynomial.C (v j)) = ∏ j, (Polynomial.X - Polynomial.C (w j)) := by
  have hdeg : ∀ z : Fin n → ℝ, (∏ j, (Polynomial.X - Polynomial.C (z j))).degree <
      ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := fun z => by
    simp only [Polynomial.degree_prod, Polynomial.degree_X_sub_C, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact WithBot.coe_lt_coe.2 (Nat.lt_succ_self n)
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := Finset.univ)
    (v := fun i : Fin (n + 1) => ((i : ℕ) : ℝ))
    (fun i _ j _ hij => Fin.ext (Nat.cast_injective hij)) (hdeg v) (hdeg w) fun i _ => ?_
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact congrFun h i

lemma injOn_polyVals : InjOn (polyVals : (Fin n → ℝ) → Fin (n + 1) → ℝ) {v | Antitone v} := by
  intro v hv w hw h
  have h1 := congrArg Polynomial.roots (poly_eq_of_polyVals h)
  rw [roots_prod_X_sub, roots_prod_X_sub] at h1
  apply List.ofFn_injective
  rw [← sort_map_antitone hv, ← sort_map_antitone hw, h1]

lemma measurableSet_antitone : MeasurableSet {v : Fin n → ℝ | Antitone v} := by
  have h : {v : Fin n → ℝ | Antitone v} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {v : Fin n → ℝ | v j ≤ v i} := by
    ext v
    simp [Antitone]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

open Classical in
/-- All eigenvalues of a symmetric matrix in decreasing order (`0` for other matrices). -/
noncomputable def specL (M : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  if h : M.IsHermitian then fun i => h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) else 0

lemma specL_of_herm {M : Matrix (Fin n) (Fin n) ℝ} (h : M.IsHermitian) :
    specL M = fun i => h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  unfold specL
  rw [dif_pos h]

lemma specL_antitone {M : Matrix (Fin n) (Fin n) ℝ} (h : M.IsHermitian) : Antitone (specL M) := by
  rw [specL_of_herm h]
  exact fun i j hij => h.eigenvalues₀_antitone hij

lemma charpoly_specL {M : Matrix (Fin n) (Fin n) ℝ} (h : M.IsHermitian) :
    M.charpoly = ∏ j, (Polynomial.X - Polynomial.C (specL M j)) := by
  rw [h.charpoly_eq, specL_of_herm h]
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  refine (Equiv.prod_comp e _).symm.trans (Finset.prod_congr rfl fun j _ => ?_)
  have h1 : h.eigenvalues (e j) =
      h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  exact congrArg (fun t : ℝ => (Polynomial.X : Polynomial ℝ) - Polynomial.C t) h1

/-- The same values, read off the matrix. -/
noncomputable def detVals (M : Matrix (Fin n) (Fin n) ℝ) : Fin (n + 1) → ℝ :=
  fun i => (Matrix.scalar (Fin n) ((i : ℕ) : ℝ) - M).det

lemma detVals_eq {M : Matrix (Fin n) (Fin n) ℝ} (h : M.IsHermitian) :
    detVals M = polyVals (specL M) := by
  funext i
  have h1 := congrArg (Polynomial.eval ((i : ℕ) : ℝ)) (charpoly_specL h)
  rw [Matrix.eval_charpoly] at h1
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
  exact h1

lemma measurable_detVals :
    Measurable fun M : Fin n → Fin n → ℝ => detVals (Matrix.of M) := by
  refine Measurable.of_eval fun i => ?_
  have h0 : Continuous fun M : Fin n → Fin n → ℝ => (Matrix.of M : Matrix (Fin n) (Fin n) ℝ) :=
    continuous_matrix fun a b => (continuous_apply b).comp (continuous_apply a)
  have h1 : Continuous fun M : Fin n → Fin n → ℝ =>
      (Matrix.scalar (Fin n) ((i : ℕ) : ℝ) - Matrix.of M).det :=
    Continuous.matrix_det (continuous_const.sub h0)
  exact h1.measurable

lemma measurableSet_herm :
    MeasurableSet {M : Fin n → Fin n → ℝ | (Matrix.of M).IsHermitian} := by
  have h : {M : Fin n → Fin n → ℝ | (Matrix.of M).IsHermitian} =
      ⋂ i : Fin n, ⋂ j : Fin n, {M : Fin n → Fin n → ℝ | M j i = M i j} := by
    ext M
    constructor
    · intro hM
      exact Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun j =>
        (star_trivial (M j i)).symm.trans (Matrix.IsHermitian.apply hM i j)
    · intro hM
      exact Matrix.IsHermitian.ext fun i j =>
        (star_trivial (M j i)).trans (Set.mem_iInter.1 (Set.mem_iInter.1 hM i) j)
  have he : ∀ a b : Fin n, Measurable fun M : Fin n → Fin n → ℝ => M a b := fun a b =>
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_eq_fun (he j i) (he i j)

/-- **Measurability of the ordered eigenvalues.** -/
theorem measurable_specL : Measurable fun M : Fin n → Fin n → ℝ => specL (Matrix.of M) := by
  classical
  intro s hs
  have hI : MeasurableSet (polyVals '' (s ∩ {v : Fin n → ℝ | Antitone v})) :=
    (hs.inter measurableSet_antitone).image_of_continuousOn_injOn
      continuous_polyVals.continuousOn (injOn_polyVals.mono Set.inter_subset_right)
  have h1 : (fun M : Fin n → Fin n → ℝ => specL (Matrix.of M)) ⁻¹' s =
      ({M : Fin n → Fin n → ℝ | (Matrix.of M).IsHermitian} ∩
        (fun M : Fin n → Fin n → ℝ => detVals (Matrix.of M)) ⁻¹'
          (polyVals '' (s ∩ {v : Fin n → ℝ | Antitone v}))) ∪
      ({M : Fin n → Fin n → ℝ | (Matrix.of M).IsHermitian}ᶜ ∩
        {_M : Fin n → Fin n → ℝ | (0 : Fin n → ℝ) ∈ s}) := by
    ext M
    by_cases h : (Matrix.of M).IsHermitian
    · constructor
      · intro h3
        exact Or.inl ⟨h, specL (Matrix.of M), ⟨h3, specL_antitone h⟩, (detVals_eq h).symm⟩
      · rintro (⟨_, v, ⟨hv, hva⟩, h3⟩ | ⟨hn, _⟩)
        · have h4 : v = specL (Matrix.of M) :=
            injOn_polyVals hva (specL_antitone h) (h3.trans (detVals_eq h))
          change specL (Matrix.of M) ∈ s
          rwa [← h4]
        · exact absurd h hn
    · have h3 : specL (Matrix.of M) = 0 := by
        unfold specL
        rw [dif_neg h]
      constructor
      · intro h4
        have h5 : specL (Matrix.of M) ∈ s := h4
        rw [h3] at h5
        exact Or.inr ⟨h, h5⟩
      · rintro (⟨hy, _⟩ | ⟨_, h0⟩)
        · exact absurd hy h
        · change specL (Matrix.of M) ∈ s
          rw [h3]
          exact h0
  rw [h1]
  exact (measurableSet_herm.inter (measurable_detVals hI)).union
    (measurableSet_herm.compl.inter (MeasurableSet.const _))

lemma herm_conj_iff {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (M : Matrix (Fin n) (Fin n) ℝ) : (U * M * Uᵀ).IsHermitian ↔ M.IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  constructor
  · intro h
    have h1 : ∀ N : Matrix (Fin n) (Fin n) ℝ, Uᵀ * (U * (N * Uᵀ)) * U = N := fun N => by
      rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
    have h2 := congrArg (fun N => Uᵀ * N * U) h
    simp only [Matrix.mul_assoc U M] at h2
    rwa [h1, h1] at h2
  · intro h
    rw [h, Matrix.mul_assoc]

lemma charpoly_conj {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (M : Matrix (Fin n) (Fin n) ℝ) : (U * M * Uᵀ).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- The ordered eigenvalues are determined by the characteristic polynomial. -/
lemma specL_eq_of_charpoly {M : Matrix (Fin n) (Fin n) ℝ} (h : M.IsHermitian) {v : Fin n → ℝ}
    (hv : Antitone v) (hp : M.charpoly = ∏ j, (Polynomial.X - Polynomial.C (v j))) :
    specL M = v := by
  refine injOn_polyVals (specL_antitone h) hv ?_
  funext i
  have h1 := congrArg (Polynomial.eval ((i : ℕ) : ℝ)) ((charpoly_specL h).symm.trans hp)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
  exact h1

lemma specL_conj {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (M : Matrix (Fin n) (Fin n) ℝ) : specL (U * M * Uᵀ) = specL M := by
  by_cases h : M.IsHermitian
  · exact specL_eq_of_charpoly ((herm_conj_iff hU M).2 h) (specL_antitone h)
      ((charpoly_conj hU M).trans (charpoly_specL h))
  · unfold specL
    rw [dif_neg h, dif_neg fun h' => h ((herm_conj_iff hU M).1 h')]

/-- The `k` largest eigenvalues in increasing order. -/
noncomputable def eigTop (h : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) : Fin k → ℝ :=
  fun i => specL M (Fin.castLE h (Fin.rev i))

lemma invFun_eigTop (h : k ≤ n) {F : (Fin k → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    InvFun n fun M => F (eigTop h M) := by
  have hE : Measurable fun M : Fin n → Fin n → ℝ => eigTop h (Matrix.of M) :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply (Fin.castLE h (Fin.rev i))).comp measurable_specL
  refine ⟨hF.comp hE, fun U hU M => ?_⟩
  have e : eigTop h (U * M * Uᵀ) = eigTop h M := by
    funext i
    exact congrFun (specL_conj hU M) (Fin.castLE h (Fin.rev i))
  exact congrArg F e

lemma eigTop_dmat (h : k ≤ n) {μ : Fin k → ℝ} (hμ : μ ∈ ordPos k) : eigTop h (dmat n μ) = μ := by
  have hkm : k + (n - k) = n := by omega
  have hanti : Antitone (padDiag n fun i => μ (Fin.rev i)) := by
    intro i j hij
    unfold padDiag
    by_cases hj : (j : ℕ) < k
    · have hij0 : (i : ℕ) ≤ (j : ℕ) := hij
      have hi : (i : ℕ) < k := lt_of_le_of_lt hij0 hj
      have hij' : (⟨i, hi⟩ : Fin k) ≤ ⟨j, hj⟩ := hij
      rw [dif_pos hj, dif_pos hi]
      exact hμ.1.monotone (Fin.rev_le_rev.2 hij')
    · rw [dif_neg hj]
      split_ifs
      · exact (hμ.2 _).le
      · exact le_rfl
  have h1 : specL (dmat n μ) = padDiag n fun i => μ (Fin.rev i) := by
    refine specL_eq_of_charpoly (isHermitian_dmat μ) hanti ?_
    have h2 := charpoly_dmat hkm fun i => μ (Fin.rev i)
    rw [dmat, Matrix.charpoly_diagonal] at h2
    rw [charpoly_dmat hkm, h2]
    exact congrArg (fun q : Polynomial ℝ => Polynomial.X ^ (n - k) * q)
      (Equiv.prod_comp Fin.revPerm fun i => Polynomial.X - Polynomial.C (μ i)).symm
  funext i
  have h3 : ((Fin.castLE h (Fin.rev i) : Fin n) : ℕ) < k := (Fin.rev i).2
  change specL (dmat n μ) (Fin.castLE h (Fin.rev i)) = μ i
  rw [h1]
  unfold padDiag
  rw [dif_pos h3]
  exact congrArg μ (Fin.rev_rev i)

/-- **Density of the ordered eigenvalues (bridges A7 and A8).** The `k` largest eigenvalues
`μ_1 < ⋯ < μ_k` of a sum of `k ≤ n` independent Gaussian rank-one matrices in dimension `n` have
density `wishC n k * ∏ μ_i^{(n-k-1)/2} e^{-μ_i/2} |Δ(μ)|` on `0 < μ_1 < ⋯ < μ_k`. -/
theorem eigenvalue_density (h : k ≤ n) {F : (Fin k → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G : Fin k → Fin n → ℝ, F (eigTop h (gramS G)) ∂(Measure.pi fun _ => gaussN n) =
      wishC n k * ∫⁻ μ in ordPos k, ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) μ) * F μ := by
  refine (wishart_density n k h (invFun_eigTop h hF)).trans ?_
  refine congrArg (fun q : ℝ≥0∞ => wishC n k * q) ?_
  refine setLIntegral_congr_fun (measurableSet_ordPos k) fun μ hμ => ?_
  exact congrArg (fun v : Fin k → ℝ => ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) μ) * F v)
    (eigTop_dmat h hμ)

end B301Sharp

#print axioms B301Sharp.measurable_specL
#print axioms B301Sharp.eigenvalue_density
