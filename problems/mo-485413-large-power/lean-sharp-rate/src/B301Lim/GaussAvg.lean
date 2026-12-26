/- F2, step 1. For the Gram sum `M` of `m` Gaussian rows in dimension `m + 5`, the average of
`exp(-zᵀMz/(2x))` over a Gaussian vector `z` is computed in two ways: through the eigenvalues of
`M`, and by averaging over the rows first. -/
import B301Sharp.Wishart
import B301Rate.BlockGauss

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace B301Lim

open B301Sharp

variable {N m : ℕ}

/-! ### Gaussian facts -/

lemma prod_ofReal_exp {n : ℕ} (f : Fin n → ℝ) :
    ∏ i, ENNReal.ofReal (Real.exp (f i)) = ENNReal.ofReal (Real.exp (∑ i, f i)) := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ Real.exp (f i) :=
    fun i _ => (Real.exp_pos (f i)).le
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg h]

lemma prod_ofReal_sqrt {n : ℕ} (f : Fin n → ℝ) :
    ∏ i, ENNReal.ofReal (√(f i))⁻¹ = ENNReal.ofReal (∏ i, (√(f i))⁻¹) := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (√(f i))⁻¹ :=
    fun i _ => inv_nonneg.2 (Real.sqrt_nonneg (f i))
  rw [ENNReal.ofReal_prod_of_nonneg h]

lemma gauss_sq {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-(c * t ^ 2))) ∂gaussianReal 0 1 =
      ENNReal.ofReal (√(1 + 2 * c))⁻¹ := by
  have h0 : ∫ t, Real.exp (-(c * t ^ 2)) ∂gaussianReal 0 1 = (√(1 + 2 * c))⁻¹ :=
    B301Rate.integral_exp_neg_sq_gamma hc
  have hcont : Continuous fun t : ℝ => Real.exp (-(c * t ^ 2)) := by fun_prop
  have hi : Integrable (fun t : ℝ => Real.exp (-(c * t ^ 2))) (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc (sq_nonneg t)))
  rw [← h0]
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => (Real.exp_pos _).le)).symm

/-- A linear form of a standard Gaussian vector. -/
lemma lintegral_inner (z : Fin N → ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f (∑ i, z i * g i) ∂gaussN N =
      ∫⁻ t, f (√(∑ i, z i ^ 2) * t) ∂gaussianReal 0 1 := by
  let w : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 z
  have hS : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hw : ‖w‖ ^ 2 = ∑ i, z i ^ 2 := EuclideanSpace.real_norm_sq_eq w
  have hm1 : Measurable fun g : Fin N → ℝ => ∑ i, z i * g i := by fun_prop
  have hm2 : Measurable fun t : ℝ => √(∑ i, z i ^ 2) * t := by fun_prop
  have hmt : Measurable fun g : Fin N → ℝ => (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin N)) := by
    fun_prop
  have hpi : (gaussN N).map (fun g => (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin N))) =
      stdGaussian (EuclideanSpace ℝ (Fin N)) := map_pi_eq_stdGaussian
  have he : (fun g : Fin N → ℝ => ∑ i, z i * g i) =
      (fun x : EuclideanSpace ℝ (Fin N) => ⟪w, x⟫) ∘ fun g => WithLp.toLp 2 g := by
    funext g
    change ∑ i, z i * g i = ⟪w, (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin N))⟫
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change z i * g i = inner ℝ (z i) (g i)
    simp [mul_comm]
  have h1 : (gaussN N).map (fun g => ∑ i, z i * g i) = gaussianReal 0 (‖w‖₊ ^ 2) := by
    rw [he, ← Measure.map_map (B301.pg_measurable_inner w) hmt, hpi]
    exact B301.map_inner_stdGaussian w
  have h2 : (gaussianReal 0 1).map (fun t => √(∑ i, z i ^ 2) * t) =
      gaussianReal 0 (‖w‖₊ ^ 2) := by
    refine (gaussianReal_map_const_mul (√(∑ i, z i ^ 2))).trans ?_
    rw [mul_zero]
    refine congrArg (gaussianReal 0) (NNReal.eq ?_)
    rw [mul_one, NNReal.coe_pow, coe_nnnorm, hw]
    exact Real.sq_sqrt hS
  have e1 := lintegral_map (μ := gaussN N) hf hm1
  have e2 := lintegral_map (μ := gaussianReal 0 1) hf hm2
  rw [h1] at e1
  rw [h2] at e2
  exact e1.symm.trans e2

/-- Independent rows with the same law. -/
lemma lint_rows {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] {f : α → ℝ≥0∞}
    (hf : Measurable f) : ∀ m : ℕ,
    ∫⁻ G : Fin m → α, ∏ l, f (G l) ∂(Measure.pi fun _ => μ) = (∫⁻ a, f a ∂μ) ^ m
  | 0 => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one, Measure.pi_univ, pow_zero]
  | m + 1 => by
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)
      (fun p : α × (Fin m → α) => f p.1 * ∏ i, f (p.2 i))
    have hm : Measurable fun x : Fin m → α => ∏ i, f (x i) :=
      Finset.measurable_fun_prod _ fun i _ => hf.comp (measurable_pi_apply i)
    have h3 := lintegral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin m => μ)
      hf.aemeasurable hm.aemeasurable
    rw [pow_succ', ← lint_rows μ hf m]
    refine Eq.trans (lintegral_congr fun G => ?_) (h1.trans h3)
    rw [Fin.prod_univ_succAbove _ 0]
    rfl

/-! ### The average of `exp(-zᵀMz/(2x))` -/

/-- `zᵀ M z`. -/
noncomputable def qform (M : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, z i * M i j * z j

lemma qform_eq (M : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) : qform M z = z ⬝ᵥ (M *ᵥ z) := by
  simp only [qform, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

lemma qform_rot (U M : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) :
    qform (U * M * Uᵀ) z = qform M (Uᵀ *ᵥ z) := by
  have h : (U * M * Uᵀ) *ᵥ z = U *ᵥ (M *ᵥ (Uᵀ *ᵥ z)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [qform_eq, qform_eq, h, Matrix.dotProduct_mulVec z U, ← Matrix.mulVec_transpose]

/-- The Gaussian average. -/
noncomputable def avg (x : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Real.exp (-(qform M z / (2 * x)))) ∂gaussN N

lemma invFun_avg (x : ℝ) : InvFun N (avg x) := by
  have hm : Measurable fun p : (Fin N → Fin N → ℝ) × (Fin N → ℝ) =>
      ENNReal.ofReal (Real.exp (-((∑ i, ∑ j, p.2 i * p.1 i j * p.2 j) / (2 * x)))) := by
    fun_prop
  refine ⟨hm.lintegral_prod_right', fun U hU M => ?_⟩
  have hU' : Uᵀᵀ * Uᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.1 hU
  have hF : Measurable fun z : Fin N → ℝ =>
      ENNReal.ofReal (Real.exp (-(qform M z / (2 * x)))) := by
    unfold qform
    fun_prop
  refine Eq.trans (lintegral_congr fun z => ?_) (lintegral_rot hU' hF)
  rw [qform_rot]

lemma padDiag_nonneg {n : ℕ} {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j) (i : Fin n) :
    0 ≤ padDiag n μ i := by
  unfold padDiag
  split_ifs
  · exact (hμ _).le
  · exact le_rfl

/-- The average for a diagonal matrix. -/
lemma avg_dmat {x : ℝ} (hx : 0 < x) {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j) :
    avg x (dmat (m + 5) μ) = ENNReal.ofReal (∏ j, (√(1 + μ j / x))⁻¹) := by
  let p : Fin (m + 5) → ℝ := padDiag (m + 5) μ
  have hp : ∀ i, 0 ≤ p i / (2 * x) := fun i => div_nonneg (padDiag_nonneg hμ i) (by linarith)
  have hq : ∀ z : Fin (m + 5) → ℝ, qform (dmat (m + 5) μ) z = ∑ i, p i * z i ^ 2 := by
    intro z
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · have h1 : dmat (m + 5) μ i i = p i := Matrix.diagonal_apply_eq _ _
      rw [h1]
      ring
    · intro j _ hj
      have h1 : dmat (m + 5) μ i j = 0 := Matrix.diagonal_apply_ne _ hj.symm
      rw [h1, mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ i) h
  have h1 : ∀ z : Fin (m + 5) → ℝ,
      ENNReal.ofReal (Real.exp (-(qform (dmat (m + 5) μ) z / (2 * x)))) =
        ∏ i, ENNReal.ofReal (Real.exp (-(p i / (2 * x) * z i ^ 2))) := by
    intro z
    refine Eq.trans ?_ (prod_ofReal_exp fun i => -(p i / (2 * x) * z i ^ 2)).symm
    rw [hq, Finset.sum_neg_distrib, Finset.sum_div]
    refine congrArg (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) ?_
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 := lintegral_pi_prod (fun _ : Fin (m + 5) => gaussianReal 0 1)
    (f := fun i t => ENNReal.ofReal (Real.exp (-(p i / (2 * x) * t ^ 2)))) fun i => by fun_prop
  have h3 : ∀ i, ∫⁻ t, ENNReal.ofReal (Real.exp (-(p i / (2 * x) * t ^ 2))) ∂gaussianReal 0 1 =
      ENNReal.ofReal (√(1 + p i / x))⁻¹ := by
    intro i
    have h4 : 2 * (p i / (2 * x)) = p i / x := by
      rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
    rw [gauss_sq (hp i), h4]
  have h5 : avg x (dmat (m + 5) μ) = ∏ i, ENNReal.ofReal (√(1 + p i / x))⁻¹ :=
    (lintegral_congr h1).trans (h2.trans (Finset.prod_congr rfl fun i _ => h3 i))
  have hs : m + 5 = m + 5 := rfl
  have h6 : ∏ i, (√(1 + p i / x))⁻¹ = ∏ j, (√(1 + μ j / x))⁻¹ := by
    refine (Equiv.prod_comp (splitE hs) fun i => (√(1 + p i / x))⁻¹).symm.trans ?_
    rw [Fintype.prod_sum_type]
    have h7 : ∀ j : Fin m, p (splitE hs (Sum.inl j)) = μ j := padDiag_inl hs μ
    have h8 : ∀ l : Fin 5, p (splitE hs (Sum.inr l)) = 0 := padDiag_inr hs μ
    simp only [h7, h8, zero_div, add_zero, Real.sqrt_one, inv_one, Finset.prod_const_one, mul_one]
  rw [h5, ← h6]
  exact prod_ofReal_sqrt fun i => 1 + p i / x

lemma qform_gramS (G : Fin m → Fin N → ℝ) (z : Fin N → ℝ) :
    qform (gramS G) z = ∑ l, (∑ i, z i * G l i) ^ 2 := by
  have h1 : ∀ l, (∑ i, z i * G l i) ^ 2 = ∑ i, ∑ j, z i * G l i * (z j * G l j) := fun l => by
    rw [sq, Finset.sum_mul_sum]
  have h2 : ∀ i j, z i * gramS G i j * z j = ∑ l, z i * G l i * (z j * G l j) := fun i j => by
    rw [gramS_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  calc qform (gramS G) z = ∑ i, ∑ j, ∑ l, z i * G l i * (z j * G l j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j
    _ = ∑ i, ∑ l, ∑ j, z i * G l i * (z j * G l j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, z i * G l i * (z j * G l j) := Finset.sum_comm
    _ = ∑ l, (∑ i, z i * G l i) ^ 2 := Finset.sum_congr rfl fun l _ => (h1 l).symm

/-- Averaging over the rows first. -/
lemma avg_gramS {x : ℝ} (hx : 0 < x) :
    ∫⁻ G : Fin m → Fin N → ℝ, avg x (gramS G) ∂(Measure.pi fun _ => gaussN N) =
      ∫⁻ z, ENNReal.ofReal ((√(1 + (∑ i, z i ^ 2) / x))⁻¹ ^ m) ∂gaussN N := by
  let F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-(s ^ 2 / (2 * x))))
  have hF : Measurable F := by
    change Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(s ^ 2 / (2 * x))))
    fun_prop
  let H : (Fin m → Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞ := fun G z => ∏ l, F (∑ i, z i * G l i)
  have h1 : ∀ (G : Fin m → Fin N → ℝ) z,
      ENNReal.ofReal (Real.exp (-(qform (gramS G) z / (2 * x)))) = H G z := by
    intro G z
    change _ = ∏ l, ENNReal.ofReal (Real.exp (-((∑ i, z i * G l i) ^ 2 / (2 * x))))
    refine Eq.trans ?_ (prod_ofReal_exp fun l => -((∑ i, z i * G l i) ^ 2 / (2 * x))).symm
    rw [qform_gramS, Finset.sum_neg_distrib, Finset.sum_div]
  have hH : Measurable (Function.uncurry H) := by
    refine Finset.measurable_fun_prod _ fun l _ => ?_
    have h : Measurable fun p : (Fin m → Fin N → ℝ) × (Fin N → ℝ) => ∑ i, p.2 i * p.1 l i := by
      fun_prop
    exact hF.comp h
  have h2 : ∀ z : Fin N → ℝ, ∫⁻ G, H G z ∂(Measure.pi fun _ : Fin m => gaussN N) =
      ENNReal.ofReal ((√(1 + (∑ i, z i ^ 2) / x))⁻¹ ^ m) := by
    intro z
    have hS : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hf : Measurable fun g : Fin N → ℝ => F (∑ i, z i * g i) := by
      have h : Measurable fun g : Fin N → ℝ => ∑ i, z i * g i := by fun_prop
      exact hF.comp h
    have h3 : ∀ t : ℝ, F (√(∑ i, z i ^ 2) * t) =
        ENNReal.ofReal (Real.exp (-((∑ i, z i ^ 2) / (2 * x) * t ^ 2))) := by
      intro t
      refine congrArg (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) ?_
      rw [mul_pow, Real.sq_sqrt hS]
      ring
    have h4 : 2 * ((∑ i, z i ^ 2) / (2 * x)) = (∑ i, z i ^ 2) / x := by
      rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
    refine (lint_rows (gaussN N) hf m).trans ?_
    rw [lintegral_inner z hF, lintegral_congr h3, gauss_sq (div_nonneg hS (by linarith)), h4]
    exact (ENNReal.ofReal_pow (inv_nonneg.2 (Real.sqrt_nonneg _)) m).symm
  calc ∫⁻ G : Fin m → Fin N → ℝ, avg x (gramS G) ∂(Measure.pi fun _ => gaussN N)
      = ∫⁻ G, ∫⁻ z, H G z ∂gaussN N ∂(Measure.pi fun _ : Fin m => gaussN N) :=
        lintegral_congr fun G => lintegral_congr fun z => h1 G z
    _ = ∫⁻ z, ∫⁻ G, H G z ∂(Measure.pi fun _ : Fin m => gaussN N) ∂gaussN N :=
        lintegral_lintegral_swap hH.aemeasurable
    _ = _ := lintegral_congr h2

/-- **The two computations agree.** -/
theorem wish_avg (m : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫⁻ r, ENNReal.ofReal ((√(1 + r / x))⁻¹ ^ m)
        ∂gammaMeasure ((((m + 4 : ℕ) : ℝ) + 1) / 2) (1 / 2) =
      wishC (m + 5) m * ∫⁻ μ in ordPos m,
        ENNReal.ofReal (wishW 2 μ) * ENNReal.ofReal (∏ j, (√(1 + μ j / x))⁻¹) := by
  have hf : Measurable fun r : ℝ => ENNReal.ofReal ((√(1 + r / x))⁻¹ ^ m) := by fun_prop
  have hs : Measurable fun g : Fin (m + 4 + 1) → ℝ => ∑ i, g i ^ 2 := by fun_prop
  have h1 : ∫⁻ r, ENNReal.ofReal ((√(1 + r / x))⁻¹ ^ m)
        ∂gammaMeasure ((((m + 4 : ℕ) : ℝ) + 1) / 2) (1 / 2) =
      ∫⁻ z, ENNReal.ofReal ((√(1 + (∑ i, z i ^ 2) / x))⁻¹ ^ m) ∂gaussN (m + 5) := by
    rw [← map_sumSq (m + 4)]
    exact lintegral_map hf hs
  have h2 := wishart_density (m + 5) m (by omega) (invFun_avg x)
  have h3 : (((m + 5 : ℕ) : ℝ) - m - 1) / 2 = 2 := by
    push_cast
    ring
  rw [h3] at h2
  refine h1.trans ((avg_gramS hx).symm.trans (h2.trans ?_))
  refine congrArg (fun q : ℝ≥0∞ => wishC (m + 5) m * q) ?_
  refine setLIntegral_congr_fun (measurableSet_ordPos m) fun μ hμ => ?_
  exact congrArg (fun q : ℝ≥0∞ => ENNReal.ofReal (wishW 2 μ) * q) (avg_dmat hx hμ.2)

end B301Lim

#print axioms B301Lim.wish_avg
