/- PORT to Lean 4.34.1 of `B301Sharp/NormTail.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridge C1 and the diagonal event. Tail of the largest eigenvalue of `XᵀX`, and the diagonal of
`XᵀX / d` near 1, for the Gaussian model `gaussN` used in this folder. Both are transferred from the
project's column model. The norm uses the ROWS of `X`: `XᵀX` and `XXᵀ` have the same positive
eigenvalues, so no exchange of rows and columns is needed. -/
import B301Rate.NormBound
import B301Sharp.EigLaw

open MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {d : ℕ}

/-- The rows as vectors of the Euclidean space. -/
noncomputable def rowsE (G : Fin d → Fin d → ℝ) : B301.Cols d := fun l => WithLp.toLp 2 (G l)

lemma measurable_rowsE : Measurable (rowsE : (Fin d → Fin d → ℝ) → B301.Cols d) :=
  Measurable.of_eval fun l =>
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_apply l)

lemma map_toLp : (gaussN d).map (WithLp.toLp 2) = stdGaussian (B301.E d) :=
  (B301.pl_stdGaussian_eq_map d).symm

lemma map_rowsE : (Measure.pi fun _ : Fin d => gaussN d).map rowsE = B301.gaussCols d := by
  have h0 : ∀ _ : Fin d,
      SigmaFinite ((gaussN d).map (WithLp.toLp 2 : (Fin d → ℝ) → B301.E d)) := fun _ => by
    rw [map_toLp]
    infer_instance
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin d => gaussN d)
    (f := fun _ : Fin d => (WithLp.toLp 2 : (Fin d → ℝ) → B301.E d))
    fun _ => (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable
  refine Eq.trans h1 ?_
  simp only [map_toLp]
  rfl

lemma norm_comb (c : B301.E d) (G : Fin d → Fin d → ℝ) :
    ‖∑ l, c l • rowsE G l‖ ^ 2 = ∑ b, (∑ l, c l * G l b) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : (∑ l, c l • rowsE G l) b = ∑ l, c l * G l b := by
    simp [rowsE, WithLp.ofLp_sum, Finset.sum_apply]
  rw [h]

lemma le_lamMax (x : B301.Cols d) {c : B301.E d} (hc : ‖c‖ = 1) :
    ‖∑ j, c j • x j‖ ^ 2 ≤ B301.lamMax x := by
  have hcont : Continuous fun c : B301.E d => ‖∑ j, c j • x j‖ ^ 2 :=
    (continuous_finsetSum _ fun j _ =>
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).smul continuous_const).norm.pow 2
  have hb : BddAbove ((fun c : B301.E d => ‖∑ j, c j • x j‖ ^ 2) '' Metric.sphere 0 1) :=
    ((isCompact_sphere (0 : B301.E d) 1).image hcont).bddAbove
  exact le_csSup hb ⟨c, mem_sphere_zero_iff_norm.2 hc, rfl⟩

lemma lamMax_nonneg' (x : B301.Cols d) : 0 ≤ B301.lamMax x := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨c, _, rfl⟩
  exact sq_nonneg _

/-- An eigenvalue of `GᵀG` with a unit eigenvector is at most `lamMax` of the rows. -/
lemma eig_vec_le (G : Fin d → Fin d → ℝ) {μ : ℝ} {v : Fin d → ℝ}
    (hv : ∀ b, ∑ a, gramS G b a * v a = μ * v b) (h1 : ∑ a, v a ^ 2 = 1) :
    μ ≤ B301.lamMax (rowsE G) := by
  rcases le_or_gt μ 0 with hμ | hμ
  · exact hμ.trans (lamMax_nonneg' _)
  let c : Fin d → ℝ := fun l => ∑ a, G l a * v a
  have hGc : ∀ b, ∑ l, c l * G l b = μ * v b := by
    intro b
    rw [← hv b]
    simp only [c, gramS_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
  have hcc : ∑ l, c l ^ 2 = μ := by
    have e1 : ∀ l, c l ^ 2 = ∑ a, c l * G l a * v a := by
      intro l
      have e2 : c l ^ 2 = c l * ∑ a, G l a * v a := sq (c l)
      rw [e2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
    simp only [e1]
    rw [Finset.sum_comm]
    have e3 : ∀ a, ∑ l, c l * G l a * v a = μ * v a ^ 2 := by
      intro a
      rw [← Finset.sum_mul, hGc a]
      ring
    simp only [e3]
    rw [← Finset.mul_sum, h1, mul_one]
  set s : ℝ := (√μ)⁻¹ with hs
  have hs2 : s ^ 2 * μ = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt hμ.le]
    exact inv_mul_cancel₀ hμ.ne'
  let u : B301.E d := WithLp.toLp 2 fun l => s * c l
  have hu : ‖u‖ = 1 := by
    have h2 : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change ∑ l, (s * c l) ^ 2 = 1
      simp only [mul_pow]
      rw [← Finset.mul_sum, hcc, hs2]
    exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).1 (h2.trans (one_pow 2).symm)
  have h3 := le_lamMax (rowsE G) hu
  rw [norm_comb] at h3
  have h4 : ∀ b, ∑ l, u l * G l b = s * (μ * v b) := by
    intro b
    rw [← hGc b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_assoc s (c l) (G l b)
  have h5 : ∑ b, (∑ l, u l * G l b) ^ 2 = μ := by
    simp only [h4]
    have e4 : ∀ b, (s * (μ * v b)) ^ 2 = s ^ 2 * μ * μ * v b ^ 2 := fun b => by ring
    simp only [e4]
    rw [← Finset.mul_sum, h1, hs2]
    ring
  rwa [h5] at h3

lemma specL_le_lamMax (G : Fin d → Fin d → ℝ) (j : Fin d) :
    specL (gramS G) j ≤ B301.lamMax (rowsE G) := by
  by_cases h : (gramS G).IsHermitian
  · let e : Fin d ≃ Fin d := (finCongr (Fintype.card_fin d).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
    have h1 : h.eigenvalues (e j) =
        h.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm j) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [specL_of_herm h]
    change h.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm j) ≤ _
    rw [← h1]
    refine eig_vec_le G (v := fun a => h.eigenvectorBasis (e j) a) (fun b => ?_) ?_
    · exact congrFun (h.mulVec_eigenvectorBasis (e j)) b
    · have h2 : ‖h.eigenvectorBasis (e j)‖ = 1 := h.eigenvectorBasis.orthonormal.1 (e j)
      have h3 := EuclideanSpace.real_norm_sq_eq (h.eigenvectorBasis (e j))
      rw [h2, one_pow] at h3
      exact h3.symm
  · unfold specL
    rw [dif_neg h]
    exact lamMax_nonneg' _

/-- **Bridge C1.** Some eigenvalue of `XᵀX` exceeds `36 d` with probability at most `e^{-d/4}`. -/
theorem norm_tail (hd : 1 ≤ d) :
    (Measure.pi fun _ : Fin d => gaussN d) {G | ∃ j, 36 * (d : ℝ) < specL (gramS G) j} ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) / 4)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : {G : Fin d → Fin d → ℝ | ∃ j, 36 * (d : ℝ) < specL (gramS G) j} ⊆
      rowsE ⁻¹' {x : B301.Cols d | 36 < B301.lamMax x / d} := by
    rintro G ⟨j, hj⟩
    change 36 < B301.lamMax (rowsE G) / d
    rw [lt_div_iff₀ hd']
    exact hj.trans_le (specL_le_lamMax G j)
  refine (measure_mono h1).trans ((Measure.le_map_apply measurable_rowsE.aemeasurable _).trans ?_)
  rw [map_rowsE]
  exact B301Rate.lamMax_tail_36 hd

/-! ### The diagonal -/

lemma map_col (i : Fin d) :
    (Measure.pi fun _ : Fin d => gaussN d).map (fun G l => G l i) = gaussN d := by
  have h0 : (gaussN d).map (fun g : Fin d → ℝ => g i) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).map_eq
  have h1 : ∀ _ : Fin d, SigmaFinite ((gaussN d).map fun g : Fin d → ℝ => g i) := fun _ => by
    rw [h0]
    infer_instance
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin d => gaussN d)
    (f := fun _ : Fin d => fun g : Fin d → ℝ => g i)
    fun _ => (measurable_pi_apply i).aemeasurable
  refine Eq.trans h2 ?_
  simp only [h0]
  rfl

/-- One diagonal entry. -/
lemma diag_one (hd : 0 < d) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (i : Fin d) :
    (Measure.pi fun _ : Fin d => gaussN d) {G | u ≤ |gramS G i i / d - 1|} ≤
      ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 8)) := by
  let f : (Fin d → Fin d → ℝ) → B301.E d := fun G => WithLp.toLp 2 fun l => G l i
  have hc : Measurable fun (G : Fin d → Fin d → ℝ) (l : Fin d) => G l i :=
    Measurable.of_eval fun l => (measurable_pi_apply i).comp (measurable_pi_apply l)
  have hf : Measurable f := (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hc
  have hmap : (Measure.pi fun _ : Fin d => gaussN d).map f = stdGaussian (B301.E d) := by
    have e : (Measure.pi fun _ : Fin d => gaussN d).map f =
        ((Measure.pi fun _ : Fin d => gaussN d).map fun G l => G l i).map (WithLp.toLp 2) :=
      (Measure.map_map (WithLp.measurable_toLp 2 (Fin d → ℝ)) hc).symm
    rw [e, map_col i, map_toLp]
  have hset : {G : Fin d → Fin d → ℝ | u ≤ |gramS G i i / d - 1|} =
      f ⁻¹' {x : B301.E d | u ≤ |‖x‖ ^ 2 / d - 1|} := by
    ext G
    have h1 : ‖f G‖ ^ 2 = gramS G i i := by
      rw [EuclideanSpace.real_norm_sq_eq, gramS_apply]
      exact Finset.sum_congr rfl fun l _ => sq (G l i)
    change u ≤ |gramS G i i / d - 1| ↔ u ≤ |‖f G‖ ^ 2 / d - 1|
    rw [h1]
  rw [hset]
  refine (Measure.le_map_apply hf.aemeasurable _).trans ?_
  rw [hmap]
  exact B301.chiSquare_tail hd hu hu1

/-- **Diagonal event.** All diagonal entries of `XᵀX / d` are within `u` of 1, up to probability
`2 d e^{-d u²/8}`. The event also gives `|tr W / d - 1| < u`, see `trace_near`. -/
theorem diag_tail (hd : 0 < d) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    (Measure.pi fun _ : Fin d => gaussN d) {G | ∃ i, u ≤ |gramS G i i / d - 1|} ≤
      ENNReal.ofReal (2 * d * Real.exp (-(d * u ^ 2) / 8)) := by
  have hset : {G : Fin d → Fin d → ℝ | ∃ i, u ≤ |gramS G i i / d - 1|} =
      ⋃ i, {G : Fin d → Fin d → ℝ | u ≤ |gramS G i i / d - 1|} := by
    ext G
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun i _ => diag_one hd hu hu1 i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  refine congrArg ENNReal.ofReal ?_
  ring

/-- If every diagonal entry of `W` is within `u` of 1, so is `tr W / d`. -/
lemma trace_near (hd : 0 < d) {W : Matrix (Fin d) (Fin d) ℝ} {u : ℝ}
    (h : ∀ i, |W i i - 1| ≤ u) : |W.trace / d - 1| ≤ u := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : W.trace / d - 1 = (∑ i, (W i i - 1)) / d := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_div, div_self hd'.ne']
    rfl
  rw [h1, abs_div, abs_of_pos hd', div_le_iff₀ hd']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end B301Sharp

#print axioms B301Sharp.norm_tail
#print axioms B301Sharp.diag_tail
#print axioms B301Sharp.trace_near
