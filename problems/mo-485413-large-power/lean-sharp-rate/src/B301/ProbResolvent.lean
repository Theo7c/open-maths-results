/- B3-01 probability half: Part 4: integration by parts and the resolvent -/
import B301.ProbLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301

noncomputable section

open OMA.S_mo_485413_large_power

/-! ## Part 4 (d). Gaussian integration by parts. ELEMENTARY ROUTE -/

theorem integrable_gaussian_iff {f : ℝ → ℝ} :
    Integrable f γ ↔ Integrable (fun x => gaussianPDFReal 0 1 x * f x) volume := by
  rw [pl_gamma_eq,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF, smul_eq_mul]

theorem hasDerivAt_gaussianPDFReal (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
  rw [gaussianPDFReal_def]
  have h : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) (-x) x := by
    have h0 := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : ℝ≥0) : ℝ))
    refine HasDerivAt.congr_deriv (f := fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) h0 ?_
    simp only [NNReal.coe_one, id]
    norm_num
    ring
  refine HasDerivAt.congr_deriv (h.exp.const_mul (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹) ?_
  simp only
  ring

/-- One-variable Gaussian integration by parts. -/
theorem gaussian_ibp {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hxf : Integrable (fun x => x * f x) γ) (hf' : Integrable f' γ) (hfi : Integrable f γ) :
    ∫ x, x * f x ∂γ = ∫ x, f' x ∂γ := by
  have h1 := integrable_gaussian_iff.mp hxf
  have h2 := integrable_gaussian_iff.mp hf'
  have h3 := integrable_gaussian_iff.mp hfi
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (u' := f') (v := gaussianPDFReal 0 1)
    (v' := fun x => -(x * gaussianPDFReal 0 1 x))
    (fun x _ => hf x) (fun x _ => hasDerivAt_gaussianPDFReal x)
    (by refine h1.neg.congr (ae_of_all _ fun x => ?_); simp; ring)
    (by refine h2.congr (ae_of_all _ fun x => ?_); simp; ring)
    (by refine h3.congr (ae_of_all _ fun x => ?_); simp; ring)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have e1 : ∫ x, gaussianPDFReal 0 1 x * (x * f x)
      = -∫ x, f x * -(x * gaussianPDFReal 0 1 x) := by
    rw [← integral_neg]; congr 1; ext x; ring
  rw [e1, key, neg_neg]
  congr 1; ext x; ring

/-- Replacing one coordinate of a product sample by a fresh sample preserves the product law. -/
theorem rsv_resample {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun p : (ι → α) × α => Function.update p.1 i p.2)
      ((Measure.pi fun _ : ι => μ).prod μ) (Measure.pi fun _ : ι => μ) := by
  have hm : Measurable (fun p : (ι → α) × α => Function.update p.1 i p.2) := by
    refine measurable_pi_lambda _ fun k => ?_
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_fst
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hpre : (fun p : (ι → α) × α => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s i Set.univ)) ×ˢ (s i) := by
    ext ⟨z, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k => ?_, by simpa using h i⟩
      by_cases hk : k = i
      · subst hk
        simp
      · simpa [hk] using h k
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk
        simpa using h2
      · simpa [hk] using h1 k
  have e1 : ∏ k, μ (Function.update s i Set.univ k) = ∏ k ∈ Finset.univ.erase i, μ (s k) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => μ (Function.update s i Set.univ k))
      (Finset.mem_univ i)]
    simp only [Function.update_self, measure_univ, one_mul]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
    e1, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun k => μ (s k)) (Finset.mem_univ i)

theorem rsv_integral_resample {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) {g : (ι → α) → ℝ}
    (hg : Integrable g (Measure.pi fun _ : ι => μ)) :
    ∫ z, g z ∂(Measure.pi fun _ : ι => μ)
      = ∫ z, ∫ y, g (Function.update z i y) ∂μ ∂(Measure.pi fun _ : ι => μ) := by
  have h := rsv_resample μ i
  have hc : Integrable (fun p : (ι → α) × α => g (Function.update p.1 i p.2))
      ((Measure.pi fun _ : ι => μ).prod μ) := h.integrable_comp_of_integrable hg
  have hs : AEStronglyMeasurable g (Measure.map
      (fun p : (ι → α) × α => Function.update p.1 i p.2)
      ((Measure.pi fun _ : ι => μ).prod μ)) := by
    rw [h.map_eq]; exact hg.aestronglyMeasurable
  have h1 := integral_map h.measurable.aemeasurable hs
  rw [h.map_eq] at h1
  exact h1.trans (integral_prod _ hc)

theorem rsv_ae_integrable_slice {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) {g : (ι → α) → ℝ}
    (hg : Integrable g (Measure.pi fun _ : ι => μ)) :
    ∀ᵐ z ∂(Measure.pi fun _ : ι => μ), Integrable (fun y => g (Function.update z i y)) μ := by
  have hc : Integrable (fun p : (ι → α) × α => g (Function.update p.1 i p.2))
      ((Measure.pi fun _ : ι => μ).prod μ) :=
    (rsv_resample μ i).integrable_comp_of_integrable hg
  exact hc.prod_right_ae

/-- Coordinate version on a finite product. The slices are integrable only almost everywhere; that
is where the three hypotheses are used. -/
theorem pi_ibp {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) {F F' : (ι → ℝ) → ℝ}
    (hF : ∀ z, HasDerivAt (fun s => F (Function.update z i s)) (F' z) (z i))
    (h1 : Integrable (fun z => z i * F z) (Measure.pi fun _ : ι => γ))
    (h2 : Integrable F' (Measure.pi fun _ : ι => γ))
    (h3 : Integrable F (Measure.pi fun _ : ι => γ)) :
    ∫ z, z i * F z ∂(Measure.pi fun _ : ι => γ) = ∫ z, F' z ∂(Measure.pi fun _ : ι => γ) := by
  refine (rsv_integral_resample γ i h1).trans (Eq.trans ?_ (rsv_integral_resample γ i h2).symm)
  refine integral_congr_ae ?_
  filter_upwards [rsv_ae_integrable_slice γ i h1, rsv_ae_integrable_slice γ i h2,
    rsv_ae_integrable_slice γ i h3] with z k1 k2 k3
  simp only [Function.update_self] at k1 ⊢
  have hd : ∀ s, HasDerivAt (fun y => F (Function.update z i y))
      (F' (Function.update z i s)) s := fun s => by
    have h := hF (Function.update z i s)
    simpa only [Function.update_idem, Function.update_self] using h
  exact gaussian_ibp hd k1 k2 k3

/-- Entries of `gaussCols` are i.i.d. `N(0,1)`, as a nested product. -/
theorem gaussCols_eq_map_entries (d : ℕ) :
    gaussCols d = (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d => γ).map
      (fun z j => WithLp.toLp 2 (z j)) := by
  haveI : ∀ _ : Fin d, SigmaFinite ((Measure.pi fun _ : Fin d => γ).map
      (WithLp.toLp 2 : (Fin d → ℝ) → E d)) := fun _ => by
    rw [map_pi_eq_stdGaussian]; infer_instance
  rw [Measure.pi_map_pi fun _ => (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable]
  simp only [map_pi_eq_stdGaussian]
  rfl

/-- Perturb the entry in row `i`, column `j`. -/
def bump {d : ℕ} (x : Cols d) (i j : Fin d) (s : ℝ) : Cols d :=
  Function.update x j (x j + s • EuclideanSpace.single i (1 : ℝ))

theorem rsv_toLp_measurePreserving (d : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → E d)
      (Measure.pi fun _ : Fin d => γ) (stdGaussian (E d)) :=
  ⟨WithLp.measurable_toLp 2 (Fin d → ℝ), map_pi_eq_stdGaussian⟩

theorem rsv_integral_toLp {d : ℕ} {g : E d → ℝ} (hg : Integrable g (stdGaussian (E d))) :
    ∫ y, g y ∂stdGaussian (E d)
      = ∫ z, g (WithLp.toLp 2 z) ∂(Measure.pi fun _ : Fin d => γ) := by
  have h := rsv_toLp_measurePreserving d
  have hs : AEStronglyMeasurable g (Measure.map (WithLp.toLp 2 : (Fin d → ℝ) → E d)
      (Measure.pi fun _ : Fin d => γ)) := by
    rw [h.map_eq]; exact hg.aestronglyMeasurable
  have h1 := integral_map h.measurable.aemeasurable hs
  rw [h.map_eq] at h1
  exact h1

/-- Changing one coordinate of the fresh column is a `bump`. -/
theorem rsv_bump_toLp {d : ℕ} (x : Cols d) (i j : Fin d) (z : Fin d → ℝ) (s : ℝ) :
    Function.update x j (WithLp.toLp 2 (Function.update z i s) : E d)
      = bump (Function.update x j (WithLp.toLp 2 z : E d)) i j (s - z i) := by
  unfold bump
  rw [Function.update_self, Function.update_idem]
  refine congrArg (Function.update x j) ?_
  ext r
  by_cases hr : r = i
  · subst hr
    simp [Pi.single_apply]
  · simp [hr, Pi.single_apply]

/-- Integration by parts in one matrix entry. -/
theorem entry_ibp {d : ℕ} (i j : Fin d) {F F' : Cols d → ℝ}
    (hF : ∀ x, HasDerivAt (fun s => F (bump x i j s)) (F' x) 0)
    (h1 : Integrable (fun x => x j i * F x) (gaussCols d))
    (h2 : Integrable F' (gaussCols d)) (h3 : Integrable F (gaussCols d)) :
    ∫ x, x j i * F x ∂gaussCols d = ∫ x, F' x ∂gaussCols d := by
  have g1 : Integrable (fun x : Cols d => x j i * F x)
      (Measure.pi fun _ : Fin d => stdGaussian (E d)) := h1
  have g2 : Integrable F' (Measure.pi fun _ : Fin d => stdGaussian (E d)) := h2
  have g3 : Integrable F (Measure.pi fun _ : Fin d => stdGaussian (E d)) := h3
  have hT := rsv_toLp_measurePreserving d
  refine (rsv_integral_resample (stdGaussian (E d)) j g1).trans
    (Eq.trans ?_ (rsv_integral_resample (stdGaussian (E d)) j g2).symm)
  refine integral_congr_ae ?_
  filter_upwards [rsv_ae_integrable_slice (stdGaussian (E d)) j g1,
    rsv_ae_integrable_slice (stdGaussian (E d)) j g2,
    rsv_ae_integrable_slice (stdGaussian (E d)) j g3] with x k1 k2 k3
  have m1 : Integrable (fun z : Fin d → ℝ =>
      z i * F (Function.update x j (WithLp.toLp 2 z : E d)))
      (Measure.pi fun _ : Fin d => γ) := by
    refine (hT.integrable_comp_of_integrable k1).congr (ae_of_all _ fun z => ?_)
    simp
  have m2 : Integrable (fun z : Fin d → ℝ => F' (Function.update x j (WithLp.toLp 2 z : E d)))
      (Measure.pi fun _ : Fin d => γ) := hT.integrable_comp_of_integrable k2
  have m3 : Integrable (fun z : Fin d → ℝ => F (Function.update x j (WithLp.toLp 2 z : E d)))
      (Measure.pi fun _ : Fin d => γ) := hT.integrable_comp_of_integrable k3
  have hd : ∀ z : Fin d → ℝ, HasDerivAt
      (fun s => F (Function.update x j (WithLp.toLp 2 (Function.update z i s) : E d)))
      (F' (Function.update x j (WithLp.toLp 2 z : E d))) (z i) := fun z => by
    have h' : HasDerivAt
        (fun s => F (bump (Function.update x j (WithLp.toLp 2 z : E d)) i j (s - z i)))
        (F' (Function.update x j (WithLp.toLp 2 z : E d))) (z i) :=
      HasDerivAt.comp_sub_const
        (f := fun s => F (bump (Function.update x j (WithLp.toLp 2 z : E d)) i j s))
        (z i) (z i) (by rw [sub_self]; exact hF _)
    have hf : (fun s => F (Function.update x j (WithLp.toLp 2 (Function.update z i s) : E d)))
        = fun s => F (bump (Function.update x j (WithLp.toLp 2 z : E d)) i j (s - z i)) :=
      funext fun s => congrArg F (rsv_bump_toLp x i j z s)
    rw [hf]
    exact h'
  have key := pi_ibp i (F := fun z => F (Function.update x j (WithLp.toLp 2 z : E d)))
    (F' := fun z => F' (Function.update x j (WithLp.toLp 2 z : E d))) hd m1 m2 m3
  refine (rsv_integral_toLp k1).trans (Eq.trans ?_ (key.trans (rsv_integral_toLp k2).symm))
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp

/-- The resolvent `(M + t)⁻¹`. -/
def res {d : ℕ} (t : ℝ) (x : Cols d) : Matrix (Fin d) (Fin d) ℝ :=
  (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹

/-- `X (M+t)⁻¹`, entry (row `i`, column `j`). -/
def XG {d : ℕ} (t : ℝ) (x : Cols d) (i j : Fin d) : ℝ := ∑ k, x k i * res t x k j

theorem posDef_shift {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (Matrix.posSemidef_gram ..) (Matrix.PosDef.one.smul ht)

/-! ### Entrywise algebra of the resolvent

Everything below is written with scalar sums, so no norm on matrices is ever chosen. -/

theorem rsv_gram_apply {d : ℕ} (x : Cols d) (a b : Fin d) :
    gramM x a b = ∑ i, x a i * x b i := by
  simp only [gramM, Matrix.gram_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Real.inner_apply _ _

theorem rsv_shift_apply {d : ℕ} (t : ℝ) (x : Cols d) (a b : Fin d) :
    (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)) a b
      = ∑ i, x a i * x b i + (if a = b then t else 0) := by
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, rsv_gram_apply, smul_eq_mul]
  split_ifs <;> simp

theorem rsv_isUnit_det {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    IsUnit (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_shift ht x).isUnit

theorem rsv_mul_res {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)) * res t x = 1 :=
  Matrix.mul_nonsing_inv _ (rsv_isUnit_det ht x)

theorem rsv_res_mul {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    res t x * (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 :=
  Matrix.nonsing_inv_mul _ (rsv_isUnit_det ht x)

/-- The resolvent is symmetric. -/
theorem rsv_symm {d : ℕ} (t : ℝ) (x : Cols d) (a b : Fin d) :
    res t x a b = res t x b a := by
  have hA : (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)).transpose
      = gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext p q
    rw [Matrix.transpose_apply, rsv_shift_apply, rsv_shift_apply]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · by_cases h : p = q
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
  have h : (res t x).transpose = res t x := by
    unfold res
    rw [Matrix.transpose_nonsing_inv, hA]
  calc res t x a b = (res t x).transpose b a := rfl
    _ = res t x b a := by rw [h]

/-- `Xᵀ (X G) + t G = 1`, entrywise. -/
theorem rsv_col {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (a b : Fin d) :
    ∑ i, x a i * XG t x i b + t * res t x a b = if a = b then 1 else 0 := by
  have h : ((gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)) * res t x) a b
      = (1 : Matrix (Fin d) (Fin d) ℝ) a b := by rw [rsv_mul_res ht x]
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  refine Eq.trans ?_ h
  simp only [rsv_shift_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  simp only [XG, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `X G Xᵀ` is symmetric. -/
theorem rsv_P_symm {d : ℕ} (t : ℝ) (x : Cols d) (i i0 : Fin d) :
    ∑ b, XG t x i b * x b i0 = ∑ a, XG t x i0 a * x a i := by
  simp only [XG, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [rsv_symm t x a b]
  ring

/-- `Xᵀ (X G Xᵀ) + t G Xᵀ = Xᵀ`, entrywise. -/
theorem rsv_row {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (a i0 : Fin d) :
    ∑ i, x a i * (∑ b, XG t x i b * x b i0) + t * XG t x i0 a = x a i0 := by
  have h : ∑ b, (∑ i, x a i * XG t x i b + t * res t x a b) * x b i0 = x a i0 := by
    simp only [rsv_col ht, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  refine Eq.trans ?_ h
  have h1 : ∑ i, x a i * (∑ b, XG t x i b * x b i0)
      = ∑ b, (∑ i, x a i * XG t x i b) * x b i0 := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : t * XG t x i0 a = ∑ b, t * res t x a b * x b i0 := by
    simp only [XG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [rsv_symm t x b a]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `G = (XG)ᵀ (XG) + t G²`, diagonal entry. -/
theorem rsv_quad_col {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (b : Fin d) :
    ∑ i, XG t x i b ^ 2 + t * ∑ a, res t x a b ^ 2 = res t x b b := by
  have h : ∑ a, (∑ i, x a i * XG t x i b + t * res t x a b) * res t x a b = res t x b b := by
    simp only [rsv_col ht, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  refine Eq.trans ?_ h
  have h1 : ∑ i, XG t x i b ^ 2 = ∑ a, (∑ i, x a i * XG t x i b) * res t x a b := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hX : XG t x i b = ∑ k, x k i * res t x k b := rfl
    calc XG t x i b ^ 2 = (∑ k, x k i * res t x k b) * XG t x i b := by rw [← hX]; ring
      _ = ∑ k, x k i * XG t x i b * res t x k b := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
  rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- `P = P² + t (XG)(XG)ᵀ` for `P = X G Xᵀ`, diagonal entry. -/
theorem rsv_quad_row {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (i0 : Fin d) :
    ∑ i, (∑ b, XG t x i b * x b i0) ^ 2 + t * ∑ a, XG t x i0 a ^ 2
      = ∑ a, XG t x i0 a * x a i0 := by
  have h : ∑ a, XG t x i0 a * (∑ i, x a i * (∑ b, XG t x i b * x b i0) + t * XG t x i0 a)
      = ∑ a, XG t x i0 a * x a i0 := by
    simp only [rsv_row ht]
  refine Eq.trans ?_ h
  have h1 : ∑ i, (∑ b, XG t x i b * x b i0) ^ 2
      = ∑ a, XG t x i0 a * ∑ i, x a i * (∑ b, XG t x i b * x b i0) := by
    have h2 : ∀ i, (∑ b, XG t x i b * x b i0) ^ 2
        = ∑ a, XG t x i0 a * (x a i * (∑ b, XG t x i b * x b i0)) := fun i => by
      calc (∑ b, XG t x i b * x b i0) ^ 2
          = (∑ b, XG t x i b * x b i0) * (∑ b, XG t x i b * x b i0) := sq _
        _ = (∑ a, XG t x i0 a * x a i) * (∑ b, XG t x i b * x b i0) :=
            congrArg (fun r => r * (∑ b, XG t x i b * x b i0)) (rsv_P_symm t x i i0)
        _ = _ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### Continuity -/

theorem rsv_continuous_entry {d : ℕ} (a i : Fin d) : Continuous (fun x : Cols d => x a i) := by
  first
    | fun_prop
    | exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp (continuous_apply a)

theorem continuous_res_entry {d : ℕ} {t : ℝ} (ht : 0 < t) (a b : Fin d) :
    Continuous (fun x : Cols d => res t x a b) := by
  have hA : Continuous (fun x : Cols d => gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    refine continuous_matrix fun p q => ?_
    simp only [rsv_shift_apply]
    exact (continuous_finsetSum _ fun i _ =>
      (rsv_continuous_entry p i).mul (rsv_continuous_entry q i)).add continuous_const
  have he : (fun x : Cols d => res t x a b) = fun x : Cols d =>
      ((gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)).det)⁻¹
        * (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ)).adjugate a b := by
    funext x
    unfold res
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [he]
  exact (hA.matrix_det.inv₀ fun x => (rsv_isUnit_det ht x).ne_zero).mul
    (hA.matrix_adjugate.matrix_elem a b)

theorem rsv_continuous_XG {d : ℕ} {t : ℝ} (ht : 0 < t) (i j : Fin d) :
    Continuous (fun x : Cols d => XG t x i j) := by
  unfold XG
  exact continuous_finsetSum _ fun k _ =>
    (rsv_continuous_entry k i).mul (continuous_res_entry ht k j)

/-! ### Bounds -/

theorem rsv_le_one {u : ℝ} (h : u ^ 2 ≤ u) : u ≤ 1 := by
  by_contra hc
  have hc' : 1 < u := not_le.mp hc
  nlinarith [sq_nonneg (u - 1)]

/-- The three facts about one column of `G` from which all bounds follow. -/
theorem rsv_col_bounds {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (a i b : Fin d) :
    0 ≤ res t x b b ∧ t * res t x a b ^ 2 ≤ res t x b b
      ∧ XG t x i b ^ 2 + t * res t x b b ^ 2 ≤ res t x b b := by
  have hq := rsv_quad_col ht x b
  have p1 : 0 ≤ ∑ i, XG t x i b ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have p2 : 0 ≤ ∑ a, res t x a b ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s1 : ∀ i, XG t x i b ^ 2 ≤ ∑ i, XG t x i b ^ 2 := fun i =>
    Finset.single_le_sum (f := fun i => XG t x i b ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have s2 : ∀ a, res t x a b ^ 2 ≤ ∑ a, res t x a b ^ 2 := fun a =>
    Finset.single_le_sum (f := fun a => res t x a b ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)
  have q0 := mul_nonneg ht.le p2
  have q1 := mul_le_mul_of_nonneg_left (s2 a) ht.le
  have q2 := mul_le_mul_of_nonneg_left (s2 b) ht.le
  have q3 := s1 i
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem rsv_diag_le {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (b : Fin d) :
    res t x b b ≤ 1 / t := by
  have h := (rsv_col_bounds ht x b b b).2.1
  have h1 : res t x b b * t ≤ 1 := by
    refine rsv_le_one ?_
    have h2 := mul_le_mul_of_nonneg_left h ht.le
    calc (res t x b b * t) ^ 2 = t * (t * res t x b b ^ 2) := by ring
      _ ≤ t * res t x b b := h2
      _ = res t x b b * t := mul_comm _ _
  exact (le_div_iff₀ ht).mpr h1

/-- Uniform bounds: these make every integrability side condition immediate, for fixed `t > 0`. -/
theorem abs_res_entry_le {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (a b : Fin d) :
    |res t x a b| ≤ 1 / t := by
  have h1 := (rsv_col_bounds ht x a a b).2.1
  have h2 := rsv_diag_le ht x b
  have h3 : res t x a b ^ 2 ≤ (1 / t) / t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact h1.trans h2
  have h4 : (1 / t) / t = (1 / t) ^ 2 := by ring
  rw [h4] at h3
  exact abs_le_of_sq_le_sq h3 (by positivity)

theorem abs_XG_le {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (i j : Fin d) :
    |XG t x i j| ≤ 1 / (2 * √t) := by
  have h1 := (rsv_col_bounds ht x j i j).2.2
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * t by positivity)
  have h3 : XG t x i j ^ 2 * (4 * t) ≤ 1 := by
    nlinarith [sq_nonneg (2 * (t * res t x j j) - 1)]
  have h4 : XG t x i j ^ 2 ≤ 1 / (4 * t) := (le_div_iff₀ (by positivity)).mpr h3
  have h5 : (1 / (2 * √t)) ^ 2 = 1 / (4 * t) := by
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
    norm_num
  rw [← h5] at h4
  exact abs_le_of_sq_le_sq h4 (by positivity)

theorem abs_XGXt_diag_le {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (i : Fin d) :
    |∑ k, XG t x i k * x k i| ≤ 1 := by
  have hq := rsv_quad_row ht x i
  have p2 : 0 ≤ t * ∑ a, XG t x i a ^ 2 :=
    mul_nonneg ht.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have s1 : (∑ b, XG t x i b * x b i) ^ 2 ≤ ∑ r, (∑ b, XG t x r b * x b i) ^ 2 :=
    Finset.single_le_sum (f := fun r => (∑ b, XG t x r b * x b i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h1 : (∑ b, XG t x i b * x b i) ^ 2 ≤ ∑ b, XG t x i b * x b i := by linarith
  have h0 : 0 ≤ ∑ b, XG t x i b * x b i := (sq_nonneg _).trans h1
  rw [abs_of_nonneg h0]
  exact rsv_le_one h1

/-! ### The derivative, from `G(s) = G - G(s) (M(s) - M) G` -/

theorem rsv_bump_apply {d : ℕ} (x : Cols d) (i j : Fin d) (s : ℝ) (a r : Fin d) :
    bump x i j s a r = x a r + (if r = i then s * (if a = j then 1 else 0) else 0) := by
  unfold bump
  by_cases ha : a = j
  · subst ha
    rw [Function.update_self]
    by_cases hr : r = i <;> simp [hr, Pi.single_apply]
  · rw [Function.update_of_ne ha]
    simp [ha]

theorem rsv_bump_zero {d : ℕ} (x : Cols d) (i j : Fin d) : bump x i j 0 = x := by
  unfold bump
  rw [zero_smul, add_zero, Function.update_eq_self]

theorem rsv_continuous_bump {d : ℕ} (x : Cols d) (i j : Fin d) :
    Continuous (fun s : ℝ => bump x i j s) := by
  unfold bump
  exact continuous_const.update j (continuous_const.add (continuous_id.smul continuous_const))

theorem rsv_gram_bump {d : ℕ} (x : Cols d) (i j : Fin d) (s : ℝ) (a b : Fin d) :
    ∑ r, bump x i j s a r * bump x i j s b r
      = ∑ r, x a r * x b r + s * ((if a = j then 1 else 0) * x b i
          + x a i * (if b = j then 1 else 0)
          + s * (if a = j then 1 else 0) * (if b = j then 1 else 0)) := by
  have h : ∀ r, bump x i j s a r * bump x i j s b r = x a r * x b r
      + (if r = i then s * ((if a = j then 1 else 0) * x b r
          + x a r * (if b = j then 1 else 0)
          + s * (if a = j then 1 else 0) * (if b = j then 1 else 0)) else 0) := fun r => by
    rw [rsv_bump_apply, rsv_bump_apply]
    by_cases hr : r = i
    · rw [if_pos hr, if_pos hr, if_pos hr]
      ring
    · rw [if_neg hr, if_neg hr, if_neg hr]
      ring
  rw [Finset.sum_congr rfl fun r _ => h r, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ i)]

/-- `Σ_k f k * 1_{k=j} = f j`. -/
theorem rsv_sum_delta {d : ℕ} (f : Fin d → ℝ) (j : Fin d) :
    ∑ k, f k * (if k = j then 1 else 0) = f j := by
  simp

/-- Resolvent identity along a bump, entrywise. -/
theorem rsv_res_bump {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (i j : Fin d) (s : ℝ)
    (a b : Fin d) :
    res t (bump x i j s) a b = res t x a b - s * (res t (bump x i j s) a j * XG t x i b
      + (∑ k, res t (bump x i j s) a k * x k i) * res t x j b
      + s * res t (bump x i j s) a j * res t x j b) := by
  set H := res t (bump x i j s) with hH
  -- the matrix identity
  have h0 : H = res t x - H * ((gramM (bump x i j s) + t • (1 : Matrix (Fin d) (Fin d) ℝ))
      - (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ))) * res t x := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hH, rsv_res_mul ht (bump x i j s), Matrix.one_mul,
      Matrix.mul_assoc, rsv_mul_res ht x, Matrix.mul_one]
    abel
  -- the entries of the perturbation
  have hD : ∀ k l, ((gramM (bump x i j s) + t • (1 : Matrix (Fin d) (Fin d) ℝ))
      - (gramM x + t • (1 : Matrix (Fin d) (Fin d) ℝ))) k l
      = s * ((if k = j then 1 else 0) * x l i + x k i * (if l = j then 1 else 0)
          + s * (if k = j then 1 else 0) * (if l = j then 1 else 0)) := fun k l => by
    rw [Matrix.sub_apply, rsv_shift_apply, rsv_shift_apply, rsv_gram_bump]
    ring
  have hin : ∀ l, ∑ k, H a k * (s * ((if k = j then 1 else 0) * x l i
        + x k i * (if l = j then 1 else 0)
        + s * (if k = j then 1 else 0) * (if l = j then 1 else 0)))
      = s * (H a j * x l i + (∑ k, H a k * x k i) * (if l = j then 1 else 0)
          + s * H a j * (if l = j then 1 else 0)) := fun l => by
    generalize (if l = j then (1 : ℝ) else 0) = c
    have e : ∑ k, H a k * (s * ((if k = j then 1 else 0) * x l i + x k i * c
          + s * (if k = j then 1 else 0) * c))
        = (∑ k, H a k * (if k = j then 1 else 0)) * (s * x l i + s * s * c)
          + (∑ k, H a k * x k i) * (s * c) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e, rsv_sum_delta]
    ring
  have hout : ∑ l, s * (H a j * x l i + (∑ k, H a k * x k i) * (if l = j then 1 else 0)
        + s * H a j * (if l = j then 1 else 0)) * res t x l b
      = s * (H a j * XG t x i b + (∑ k, H a k * x k i) * res t x j b
          + s * H a j * res t x j b) := by
    generalize (∑ k, H a k * x k i) = q
    have hX : XG t x i b = ∑ l, x l i * res t x l b := rfl
    have e : ∑ l, s * (H a j * x l i + q * (if l = j then 1 else 0)
          + s * H a j * (if l = j then 1 else 0)) * res t x l b
        = (s * H a j) * (∑ l, x l i * res t x l b)
          + (s * q + s * s * H a j) * (∑ l, res t x l b * (if l = j then 1 else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [e, rsv_sum_delta (fun l => res t x l b) j, ← hX]
    ring
  have h1 := congrArg (fun N : Matrix (Fin d) (Fin d) ℝ => N a b) h0
  simp only [Matrix.sub_apply (res t x), Matrix.mul_apply] at h1
  refine h1.trans ?_
  congr 1
  refine Eq.trans ?_ hout
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hin l]
  congr 1
  exact Finset.sum_congr rfl fun k _ => congrArg (fun r => H a k * r) (hD k l)

/-- If `f s = c + s φ(s)` with `φ` continuous at `0`, then `f'(0) = φ(0)`. -/
theorem rsv_deriv_of_factor {f φ : ℝ → ℝ} {c : ℝ} (h : ∀ s, f s = c + s * φ s)
    (hφ : ContinuousAt φ 0) : HasDerivAt f (φ 0) 0 := by
  have h0 : f 0 = c := by rw [h 0]; ring
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto φ (𝓝[≠] 0) (𝓝 (φ 0)) := hφ.tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [slope_def_field, h0, h s, sub_zero, add_sub_cancel_left, mul_div_cancel_left₀ _ hs']

theorem rsv_Q {d : ℕ} (t : ℝ) (x : Cols d) (i k : Fin d) :
    ∑ l, res t x k l * x l i = XG t x i k := by
  unfold XG
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rsv_symm t x k l, mul_comm]

/-- Derivative of the entry `(X G)_ij` in the variable `X_ij`. -/
theorem hasDerivAt_XG {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) (i j : Fin d) :
    HasDerivAt (fun s => XG t (bump x i j s) i j)
      (res t x j j - XG t x i j ^ 2 - (∑ k, XG t x i k * x k i) * res t x j j) 0 := by
  let φ : ℝ → ℝ := fun s => res t (bump x i j s) j j
    - ∑ k, x k i * (res t (bump x i j s) k j * XG t x i j
      + (∑ l, res t (bump x i j s) k l * x l i) * res t x j j
      + s * res t (bump x i j s) k j * res t x j j)
  have hc : ∀ a b, Continuous (fun s : ℝ => res t (bump x i j s) a b) := fun a b =>
    (continuous_res_entry ht a b).comp (rsv_continuous_bump x i j)
  have hφ : Continuous φ := by
    refine (hc j j).sub (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
    refine (((hc k j).mul continuous_const).add ?_).add
      ((continuous_id.mul (hc k j)).mul continuous_const)
    exact (continuous_finsetSum _ fun l _ => (hc k l).mul continuous_const).mul continuous_const
  have hf : ∀ s, XG t (bump x i j s) i j = XG t x i j + s * φ s := fun s => by
    have e1 : XG t (bump x i j s) i j
        = ∑ k, x k i * res t (bump x i j s) k j + s * res t (bump x i j s) j j := by
      have hX : XG t (bump x i j s) i j
          = ∑ k, bump x i j s k i * res t (bump x i j s) k j := rfl
      rw [hX, ← rsv_sum_delta (fun k => res t (bump x i j s) k j) j, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [rsv_bump_apply, if_pos rfl]
      ring
    have e2 : ∑ k, x k i * res t (bump x i j s) k j
        = XG t x i j - s * ∑ k, x k i * (res t (bump x i j s) k j * XG t x i j
          + (∑ l, res t (bump x i j s) k l * x l i) * res t x j j
          + s * res t (bump x i j s) k j * res t x j j) := by
      have hX : XG t x i j = ∑ k, x k i * res t x k j := rfl
      rw [eq_sub_iff_add_eq]
      refine Eq.trans ?_ hX.symm
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := rsv_res_bump ht x i j s k j
      linear_combination (x k i) * hk
    have e3 : φ s = res t (bump x i j s) j j
        - ∑ k, x k i * (res t (bump x i j s) k j * XG t x i j
          + (∑ l, res t (bump x i j s) k l * x l i) * res t x j j
          + s * res t (bump x i j s) k j * res t x j j) := rfl
    rw [e1, e2, e3]
    ring
  have hd := rsv_deriv_of_factor hf hφ.continuousAt
  have hv : φ 0 = res t x j j - XG t x i j ^ 2
      - (∑ k, XG t x i k * x k i) * res t x j j := by
    have hX : ∑ k, x k i * res t x k j = XG t x i j := rfl
    have e : ∑ k, x k i * (res t x k j * XG t x i j + XG t x i k * res t x j j
          + 0 * res t x k j * res t x j j)
        = (∑ k, x k i * res t x k j) * XG t x i j
          + (∑ k, XG t x i k * x k i) * res t x j j := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    show res t (bump x i j 0) j j
      - ∑ k, x k i * (res t (bump x i j 0) k j * XG t x i j
        + (∑ l, res t (bump x i j 0) k l * x l i) * res t x j j
        + 0 * res t (bump x i j 0) k j * res t x j j) = _
    simp only [rsv_bump_zero, rsv_Q]
    rw [e, hX]
    ring
  rw [hv] at hd
  exact hd

/-! ### Traces -/

theorem rsv_trace {d : ℕ} (t : ℝ) (x : Cols d) : (res t x).trace = ∑ b, res t x b b := by
  simp only [Matrix.trace, Matrix.diag_apply]

theorem rsv_trace_sq {d : ℕ} (t : ℝ) (x : Cols d) :
    (res t x * res t x).trace = ∑ b, ∑ a, res t x a b ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [rsv_symm t x b a, sq]

theorem trace_res_bounds {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    0 ≤ (res t x).trace ∧ (res t x).trace ≤ d / t := by
  rw [rsv_trace]
  refine ⟨Finset.sum_nonneg fun b _ => (rsv_col_bounds ht x b b b).1, ?_⟩
  calc ∑ b, res t x b b ≤ ∑ _b : Fin d, 1 / t :=
        Finset.sum_le_sum fun b _ => rsv_diag_le ht x b
    _ = d / t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `Σ_ij X_ij (XG)_ij = d - t T`. -/
theorem rsv_sum_XXG {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    ∑ i, ∑ j, x j i * XG t x i j = d - t * (res t x).trace := by
  have h : ∑ a : Fin d, (∑ i, x a i * XG t x i a + t * res t x a a) = d := by
    have h1 : ∀ a : Fin d, ∑ i, x a i * XG t x i a + t * res t x a a = 1 := fun a => by
      rw [rsv_col ht x a a, if_pos rfl]
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← rsv_trace] at h
  rw [Finset.sum_comm]
  linarith

/-- `Σ_ij (XG)_ij² = T - t T₂`. -/
theorem rsv_sum_XG_sq {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    ∑ i, ∑ j, XG t x i j ^ 2 = (res t x).trace - t * (res t x * res t x).trace := by
  have h : ∑ b, (∑ i, XG t x i b ^ 2 + t * ∑ a, res t x a b ^ 2) = ∑ b, res t x b b :=
    Finset.sum_congr rfl fun b _ => rsv_quad_col ht x b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← rsv_trace, ← rsv_trace_sq] at h
  rw [Finset.sum_comm]
  linarith

/-- The divergence: `Σ_ij ∂(XG)_ij/∂X_ij = t T² + t T₂ - T`. -/
theorem rsv_sum_div {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Cols d) :
    ∑ i, ∑ j, (res t x j j - XG t x i j ^ 2 - (∑ k, XG t x i k * x k i) * res t x j j)
      = t * (res t x).trace ^ 2 + t * (res t x * res t x).trace - (res t x).trace := by
  have h1 : ∀ i : Fin d,
      ∑ j, (res t x j j - XG t x i j ^ 2 - (∑ k, XG t x i k * x k i) * res t x j j)
        = (res t x).trace - ∑ j, XG t x i j ^ 2
          - (∑ k, XG t x i k * x k i) * (res t x).trace := fun i => by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← rsv_trace]
  have h2 : ∑ i, ∑ k, XG t x i k * x k i = d - t * (res t x).trace := by
    rw [← rsv_sum_XXG ht x]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, h2, rsv_sum_XG_sq ht x, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Integrability: bounded continuous functions -/

/-- Continuous with a uniform bound. -/
def RsvBC {d : ℕ} (f : Cols d → ℝ) : Prop := Continuous f ∧ ∃ C, ∀ x, |f x| ≤ C

theorem RsvBC.integrable {d : ℕ} {f : Cols d → ℝ} (h : RsvBC f) :
    Integrable f (gaussCols d) := by
  obtain ⟨hc, C, hC⟩ := h
  refine Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hC x

theorem RsvBC.const {d : ℕ} (c : ℝ) : RsvBC (fun _ : Cols d => c) :=
  ⟨continuous_const, |c|, fun _ => le_rfl⟩

theorem RsvBC.add {d : ℕ} {f g : Cols d → ℝ} (hf : RsvBC f) (hg : RsvBC g) :
    RsvBC (fun x => f x + g x) := by
  obtain ⟨cf, A, hA⟩ := hf
  obtain ⟨cg, B, hB⟩ := hg
  refine ⟨cf.add cg, A + B, fun x => ?_⟩
  have h1 := abs_le.mp (hA x)
  have h2 := abs_le.mp (hB x)
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem RsvBC.sub {d : ℕ} {f g : Cols d → ℝ} (hf : RsvBC f) (hg : RsvBC g) :
    RsvBC (fun x => f x - g x) := by
  obtain ⟨cf, A, hA⟩ := hf
  obtain ⟨cg, B, hB⟩ := hg
  refine ⟨cf.sub cg, A + B, fun x => ?_⟩
  have h1 := abs_le.mp (hA x)
  have h2 := abs_le.mp (hB x)
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem RsvBC.mul {d : ℕ} {f g : Cols d → ℝ} (hf : RsvBC f) (hg : RsvBC g) :
    RsvBC (fun x => f x * g x) := by
  obtain ⟨cf, A, hA⟩ := hf
  obtain ⟨cg, B, hB⟩ := hg
  refine ⟨cf.mul cg, A * B, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hA x) (hB x) (abs_nonneg _) ((abs_nonneg _).trans (hA x))

theorem RsvBC.sum {d n : ℕ} {f : Fin n → Cols d → ℝ} (hf : ∀ i, RsvBC (f i)) :
    RsvBC (fun x => ∑ i, f i x) := by
  choose hc C hC using hf
  exact ⟨continuous_finsetSum _ fun i _ => hc i, ∑ i, C i, fun x =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hC i x)⟩

theorem rsv_bc_res {d : ℕ} {t : ℝ} (ht : 0 < t) (a b : Fin d) :
    RsvBC (fun x : Cols d => res t x a b) :=
  ⟨continuous_res_entry ht a b, 1 / t, fun x => abs_res_entry_le ht x a b⟩

theorem rsv_bc_XG {d : ℕ} {t : ℝ} (ht : 0 < t) (i j : Fin d) :
    RsvBC (fun x : Cols d => XG t x i j) :=
  ⟨rsv_continuous_XG ht i j, 1 / (2 * √t), fun x => abs_XG_le ht x i j⟩

theorem rsv_bc_P {d : ℕ} {t : ℝ} (ht : 0 < t) (i : Fin d) :
    RsvBC (fun x : Cols d => ∑ k, XG t x i k * x k i) :=
  ⟨continuous_finsetSum _ fun k _ => (rsv_continuous_XG ht i k).mul (rsv_continuous_entry k i),
    1, fun x => abs_XGXt_diag_le ht x i⟩

theorem rsv_bc_trace {d : ℕ} {t : ℝ} (ht : 0 < t) :
    RsvBC (fun x : Cols d => (res t x).trace) := by
  have h : RsvBC (fun x : Cols d => ∑ b, res t x b b) := RsvBC.sum fun b => rsv_bc_res ht b b
  simpa only [rsv_trace] using h

theorem rsv_bc_trace_sq {d : ℕ} {t : ℝ} (ht : 0 < t) :
    RsvBC (fun x : Cols d => (res t x * res t x).trace) := by
  have h : RsvBC (fun x : Cols d => ∑ b, ∑ a, res t x a b * res t x a b) :=
    RsvBC.sum fun b => RsvBC.sum fun a => (rsv_bc_res ht a b).mul (rsv_bc_res ht a b)
  simpa only [rsv_trace_sq, sq] using h

theorem rsv_bc_div {d : ℕ} {t : ℝ} (ht : 0 < t) (i j : Fin d) :
    RsvBC (fun x : Cols d =>
      res t x j j - XG t x i j ^ 2 - (∑ k, XG t x i k * x k i) * res t x j j) := by
  have h := ((rsv_bc_res ht j j).sub ((rsv_bc_XG ht i j).mul (rsv_bc_XG ht i j))).sub
    ((rsv_bc_P ht i).mul (rsv_bc_res ht j j))
  simpa only [sq] using h

/-- One Gaussian entry is integrable. -/
theorem rsv_integrable_entry {d : ℕ} (i j : Fin d) :
    Integrable (fun x : Cols d => x j i) (gaussCols d) := by
  have h1 : Integrable (id : ℝ → ℝ) γ :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
  have h2 : Integrable (fun z : Fin d → ℝ => z i) (Measure.pi fun _ : Fin d => γ) :=
    (measurePreserving_eval (fun _ : Fin d => γ) i).integrable_comp_of_integrable h1
  have hc : Continuous (fun y : E d => y i) := by
    first
      | fun_prop
      | exact PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
  have h3 : Integrable (fun y : E d => y i) (stdGaussian (E d)) :=
    ((rsv_toLp_measurePreserving d).integrable_comp hc.aestronglyMeasurable).mp h2
  have hj := measurePreserving_eval (fun _ : Fin d => stdGaussian (E d)) j
  exact hj.integrable_comp_of_integrable h3

theorem rsv_integrable_entry_XG {d : ℕ} {t : ℝ} (ht : 0 < t) (i j : Fin d) :
    Integrable (fun x : Cols d => x j i * XG t x i j) (gaussCols d) := by
  refine (rsv_integrable_entry i j).mul_bdd (c := 1 / (2 * √t))
    (rsv_continuous_XG ht i j).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_XG_le ht x i j

/-- Integration by parts, summed over all entries. -/
theorem rsv_integrated {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ x, ((d : ℝ) - t * (res t x).trace) ∂gaussCols d
      = ∫ x, (t * (res t x).trace ^ 2 + t * (res t x * res t x).trace - (res t x).trace)
          ∂gaussCols d := by
  have hA : ∫ x, (∑ i, ∑ j, x j i * XG t x i j) ∂gaussCols d
      = ∑ i, ∑ j, ∫ x, x j i * XG t x i j ∂gaussCols d := by
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => rsv_integrable_entry_XG ht i j]
    exact Finset.sum_congr rfl fun i _ =>
      integral_finsetSum Finset.univ fun j _ => rsv_integrable_entry_XG ht i j
  have hB : ∫ x, (∑ i, ∑ j,
        (res t x j j - XG t x i j ^ 2 - (∑ k, XG t x i k * x k i) * res t x j j)) ∂gaussCols d
      = ∑ i, ∑ j, ∫ x, (res t x j j - XG t x i j ^ 2
          - (∑ k, XG t x i k * x k i) * res t x j j) ∂gaussCols d := by
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => (rsv_bc_div ht i j).integrable]
    exact Finset.sum_congr rfl fun i _ =>
      integral_finsetSum Finset.univ fun j _ => (rsv_bc_div ht i j).integrable
  have hAB : ∑ i, ∑ j, ∫ x, x j i * XG t x i j ∂gaussCols d
      = ∑ i, ∑ j, ∫ x, (res t x j j - XG t x i j ^ 2
          - (∑ k, XG t x i k * x k i) * res t x j j) ∂gaussCols d :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      entry_ibp i j (F := fun x => XG t x i j)
        (F' := fun x => res t x j j - XG t x i j ^ 2
          - (∑ k, XG t x i k * x k i) * res t x j j)
        (fun x => hasDerivAt_XG ht x i j) (rsv_integrable_entry_XG ht i j)
        (rsv_bc_div ht i j).integrable (rsv_bc_XG ht i j).integrable
  calc ∫ x, ((d : ℝ) - t * (res t x).trace) ∂gaussCols d
      = ∫ x, (∑ i, ∑ j, x j i * XG t x i j) ∂gaussCols d :=
        integral_congr_ae (ae_of_all _ fun x => (rsv_sum_XXG ht x).symm)
    _ = _ := hA.trans (hAB.trans hB.symm)
    _ = _ := integral_congr_ae (ae_of_all _ fun x => rsv_sum_div ht x)

/-- [E] section D, the exact identity `E[tT² + tT₂ + tT] = d + E T`. -/
theorem resolvent_identity {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ x, (t * (res t x).trace ^ 2 + t * (res t x * res t x).trace + t * (res t x).trace)
        ∂gaussCols d
      = d + ∫ x, (res t x).trace ∂gaussCols d := by
  have bT : RsvBC (fun x : Cols d => (res t x).trace) := rsv_bc_trace ht
  have b1 : RsvBC (fun x : Cols d => t * (res t x).trace) := (RsvBC.const t).mul bT
  have b2 : RsvBC (fun x : Cols d => (d : ℝ) - t * (res t x).trace) := (RsvBC.const (d : ℝ)).sub b1
  have b3 : RsvBC (fun x : Cols d =>
      t * (res t x).trace ^ 2 + t * (res t x * res t x).trace - (res t x).trace) := by
    have h := (((RsvBC.const t).mul (bT.mul bT)).add
      ((RsvBC.const t).mul (rsv_bc_trace_sq ht))).sub bT
    simpa only [sq] using h
  have b4 : RsvBC (fun x : Cols d => (d : ℝ) + (res t x).trace) := (RsvBC.const (d : ℝ)).add bT
  have hI := rsv_integrated (d := d) ht
  have e1 : ∫ x, (t * (res t x).trace ^ 2 + t * (res t x * res t x).trace
        + t * (res t x).trace) ∂gaussCols d
      = ∫ x, (((t * (res t x).trace ^ 2 + t * (res t x * res t x).trace - (res t x).trace)
          - ((d : ℝ) - t * (res t x).trace)) + ((d : ℝ) + (res t x).trace)) ∂gaussCols d := by
    congr 1
    funext x
    ring
  have e2 := integral_add (b3.sub b2).integrable b4.integrable
  have e3 := integral_sub b3.integrable b2.integrable
  have e4 := integral_add (RsvBC.const (d := d) (d : ℝ)).integrable bT.integrable
  have e5 : ∫ _x : Cols d, (d : ℝ) ∂gaussCols d = d := by
    rw [integral_const, probReal_univ, one_smul]
  rw [e1, e2, e3, e4, e5, hI, sub_self, zero_add]

/-- With `t = 1/d`. No Cauchy-Schwarz step is needed: pointwise
`T² ≤ 2d (tT² + tT₂ + tT) - 2d T + d²`, because the difference is `(T - d)² + 2T₂ + 2T`. -/
theorem resolvent_second_moment {d : ℕ} (hd : 0 < d) :
    ∫ x, (res (1 / (d : ℝ)) x).trace ^ 2 ∂gaussCols d ≤ 3 * (d : ℝ) ^ 2 := by
  have hD : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ht : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hD
  have ht1 : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hD.ne'
  have hid := resolvent_identity (d := d) ht
  generalize (1 / (d : ℝ)) = t at ht ht1 hid ⊢
  have bT : RsvBC (fun x : Cols d => (res t x).trace) := rsv_bc_trace ht
  have bT2 : RsvBC (fun x : Cols d => (res t x).trace ^ 2) := by
    simpa only [sq] using bT.mul bT
  have bJ : RsvBC (fun x : Cols d => t * (res t x).trace ^ 2
      + t * (res t x * res t x).trace + t * (res t x).trace) :=
    (((RsvBC.const t).mul bT2).add ((RsvBC.const t).mul (rsv_bc_trace_sq ht))).add
      ((RsvBC.const t).mul bT)
  have b1 : RsvBC (fun x : Cols d => 2 * (d : ℝ) * (t * (res t x).trace ^ 2
      + t * (res t x * res t x).trace + t * (res t x).trace)) := (RsvBC.const _).mul bJ
  have b2 : RsvBC (fun x : Cols d => 2 * (d : ℝ) * (res t x).trace) := (RsvBC.const _).mul bT
  have b3 : RsvBC (fun _ : Cols d => (d : ℝ) ^ 2) := RsvBC.const _
  have hpt : ∀ x : Cols d, (res t x).trace ^ 2 ≤ (2 * (d : ℝ) * (t * (res t x).trace ^ 2
      + t * (res t x * res t x).trace + t * (res t x).trace)
      - 2 * (d : ℝ) * (res t x).trace) + (d : ℝ) ^ 2 := fun x => by
    have p1 := (trace_res_bounds ht x).1
    have p2 : 0 ≤ (res t x * res t x).trace := by
      rw [rsv_trace_sq]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e : (d : ℝ) * (t * (res t x).trace ^ 2 + t * (res t x * res t x).trace
        + t * (res t x).trace)
        = (res t x).trace ^ 2 + (res t x * res t x).trace + (res t x).trace := by
      linear_combination
        ((res t x).trace ^ 2 + (res t x * res t x).trace + (res t x).trace) * ht1
    nlinarith [sq_nonneg ((res t x).trace - (d : ℝ))]
  have e1 := integral_add (b1.sub b2).integrable b3.integrable
  have e2 := integral_sub b1.integrable b2.integrable
  have e3 : ∫ x, 2 * (d : ℝ) * (t * (res t x).trace ^ 2
      + t * (res t x * res t x).trace + t * (res t x).trace) ∂gaussCols d
      = 2 * (d : ℝ) * (d + ∫ x, (res t x).trace ∂gaussCols d) := by
    rw [integral_const_mul, hid]
  have e4 : ∫ x, 2 * (d : ℝ) * (res t x).trace ∂gaussCols d
      = 2 * (d : ℝ) * ∫ x, (res t x).trace ∂gaussCols d := integral_const_mul _ _
  have e5 : ∫ _x : Cols d, (d : ℝ) ^ 2 ∂gaussCols d = (d : ℝ) ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  have hm := integral_mono bT2.integrable ((b1.sub b2).add b3).integrable hpt
  rw [e1, e2, e3, e4, e5] at hm
  refine hm.trans (le_of_eq ?_)
  ring

end

end B301
