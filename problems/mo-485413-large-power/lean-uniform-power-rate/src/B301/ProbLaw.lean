/- PORT to Lean 4.34.1 of `B301/ProbLaw.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- B3-01 probability half: Parts 0 to 3: model, registry law, invertibility, tails -/
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301

noncomputable section


/-- The ambient space. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- A `d x d` real matrix, stored as its `d` columns. Using columns avoids any need for a
`MeasurableSpace` instance on `Matrix`. -/
abbrev Cols (d : ℕ) : Type := Fin d → E d

/-- Independent standard Gaussian columns. -/
def gaussCols (d : ℕ) : Measure (Cols d) := Measure.pi fun _ => stdGaussian (E d)

instance (d : ℕ) : IsProbabilityMeasure (gaussCols d) := by
  unfold gaussCols; infer_instance

/-- One-dimensional standard Gaussian. -/
abbrev γ : Measure ℝ := gaussianReal 0 1

/-- The matrix with columns `x j`: entry (row `i`, column `j`) is `x j i`. -/
def colMat {d : ℕ} (x : Cols d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => x j i

/-- `M = Xᵀ X`, as Mathlib's Gram matrix of the columns. `W = M / d`. -/
abbrev gramM {d : ℕ} (x : Cols d) : Matrix (Fin d) (Fin d) ℝ := Matrix.gram ℝ x

/-- `R = M⁻¹` (Mathlib's total inverse; only meaningful when the columns are independent). -/
def invM {d : ℕ} (x : Cols d) : Matrix (Fin d) (Fin d) ℝ := (gramM x)⁻¹

/-- Smallest eigenvalue of `M`, in variational form, so no spectral choice is needed. -/
def lamMin {d : ℕ} (x : Cols d) : ℝ :=
  sInf ((fun c : E d => ‖∑ j, c j • x j‖ ^ 2) '' Metric.sphere 0 1)

/-- Largest eigenvalue of `M` (`= ‖M‖`), in variational form. -/
def lamMax {d : ℕ} (x : Cols d) : ℝ :=
  sSup ((fun c : E d => ‖∑ j, c j • x j‖ ^ 2) '' Metric.sphere 0 1)

/-- `Sig = ∑ l_1 / l_i = l_1 tr M⁻¹` (scale invariant, so `M` and `W` agree). -/
def Sig {d : ℕ} (x : Cols d) : ℝ := lamMin x * (invM x).trace

/-- Bridge to the deterministic half. -/
theorem gramM_eq {d : ℕ} (x : Cols d) : gramM x = (colMat x).transpose * colMat x := by
  ext i j
  simp [gramM, colMat, Matrix.gram_apply, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

theorem pl_continuous_coord {d : ℕ} (i : Fin d) : Continuous fun y : E d => y i := by
  first
    | exact PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
    | fun_prop

theorem pl_continuous_entry {d : ℕ} (i j : Fin d) : Continuous fun x : Cols d => x j i :=
  (pl_continuous_coord i).comp (continuous_apply j)

/-- Joint continuity of the quadratic form behind `lamMin` and `lamMax`. -/
theorem pl_continuous_form (d : ℕ) :
    Continuous fun p : Cols d × E d => ‖∑ j, p.2 j • p.1 j‖ ^ 2 := by
  have h : Continuous fun p : Cols d × E d => ∑ j, p.2 j • p.1 j :=
    continuous_finsetSum _ fun j _ =>
      ((pl_continuous_coord j).comp continuous_snd).smul
        ((continuous_apply j).comp continuous_fst)
  exact h.norm.pow 2

/-- Used for every measurability claim about `lamMin`. -/
theorem continuous_lamMin (d : ℕ) : Continuous (lamMin : Cols d → ℝ) := by
  have h := IsCompact.continuous_sInf
    (f := fun (x : Cols d) (c : E d) => ‖∑ j, c j • x j‖ ^ 2)
    (isCompact_sphere (0 : E d) 1) (by have h := pl_continuous_form d; exact h)
  exact h

theorem continuous_lamMax (d : ℕ) : Continuous (lamMax : Cols d → ℝ) := by
  have h := IsCompact.continuous_sSup
    (f := fun (x : Cols d) (c : E d) => ‖∑ j, c j • x j‖ ^ 2)
    (isCompact_sphere (0 : E d) 1) (by have h := pl_continuous_form d; exact h)
  exact h

theorem pl_continuous_gramM (d : ℕ) : Continuous fun x : Cols d => gramM x := by
  refine continuous_matrix fun i j => ?_
  have hi : Continuous fun x : Cols d => x i := continuous_apply i
  have hj : Continuous fun x : Cols d => x j := continuous_apply j
  have h : Continuous fun x : Cols d => ⟪x i, x j⟫ := by fun_prop
  exact h

theorem measurable_invM_entry {d : ℕ} (a b : Fin d) :
    Measurable (fun x : Cols d => invM x a b) := by
  have h : (fun x : Cols d => invM x a b)
      = fun x : Cols d => ((gramM x).det)⁻¹ * (gramM x).adjugate a b := by
    funext x
    rw [invM, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  have h1 : Measurable fun x : Cols d => (gramM x).det :=
    (pl_continuous_gramM d).matrix_det.measurable
  have h2 : Measurable fun x : Cols d => (gramM x).adjugate a b :=
    ((pl_continuous_gramM d).matrix_adjugate.matrix_elem a b).measurable
  rw [h]
  exact h1.inv.mul h2

/-- Absolute continuity passes to finite products of one measure.
No ready `Measure.pi` version was found at the pin; `AbsolutelyContinuous.prod` was. -/
theorem pi_absolutelyContinuous {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ) ≪ Measure.pi fun _ : Fin n => ν := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    have e1 := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => α) (fun _ => μ) 0
    have e2 := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => α) (fun _ => ν) 0
    have hp := h.prod ih
    rw [← (MeasurePreserving.symm _ e1).map_eq, ← (MeasurePreserving.symm _ e2).map_eq]
    exact hp.map (MeasurableEquiv.measurable _)

theorem stdGaussian_ac_volume (d : ℕ) : stdGaussian (E d) ≪ (volume : Measure (E d)) := by
  have h1 : (Measure.pi fun _ : Fin d => γ) ≪ Measure.pi fun _ : Fin d => (volume : Measure ℝ) :=
    pi_absolutelyContinuous _ _ (gaussianReal_absolutelyContinuous 0 one_ne_zero) d
  have h2 := h1.map (WithLp.measurable_toLp 2 (Fin d → ℝ))
  rw [map_pi_eq_stdGaussian, ← volume_pi, (PiLp.volume_preserving_toLp (Fin d)).map_eq] at h2
  exact h2

/-- Almost-sure non-vanishing of one column. Needs `d ≥ 1`: for `d = 0` it is false. -/
theorem stdGaussian_ne_zero {d : ℕ} (hd : 0 < d) : ∀ᵐ x ∂stdGaussian (E d), x ≠ 0 := by
  haveI : Nontrivial (E d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hvol : (volume : Measure (E d)) {0} = 0 := measure_singleton _
  have hstd : stdGaussian (E d) {0} = 0 := stdGaussian_ac_volume d hvol
  exact compl_mem_ae_iff.mpr hstd

theorem gaussCols_ne_zero {d : ℕ} (hd : 0 < d) : ∀ᵐ x ∂gaussCols d, ∀ j, x j ≠ 0 := by
  refine ae_all_iff.mpr fun j => ?_
  exact (measurePreserving_eval (fun _ : Fin d => stdGaussian (E d)) j).quasiMeasurePreserving.ae
    (stdGaussian_ne_zero hd)

/-- Radial density of the standard Gaussian on `ℝ^d`. -/
def radialPDF (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ d * Real.exp (-r ^ 2 / 2))

theorem pl_measurable_radialPDF (d : ℕ) : Measurable (radialPDF d) := by
  unfold radialPDF
  exact Measurable.ennreal_ofReal (by fun_prop)

/-- Tonelli for a finite product of one-variable functions. No ready version was found. -/
theorem pl_lintegral_pi_prod {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : Fin n → Measure α)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty]
    simp
  | succ n ih =>
    have hmp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => α) μ 0
    have hg : Measurable fun z : Fin n → α => ∏ j, f j.succ (z j) :=
      Finset.measurable_fun_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    have hG : Measurable fun p : α × (Fin n → α) => f 0 p.1 * ∏ j, f j.succ (p.2 j) :=
      ((hf 0).comp measurable_fst).mul (hg.comp measurable_snd)
    have hpt : ∀ x : Fin (n + 1) → α, ∏ i, f i (x i)
        = f 0 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0) x).1
          * ∏ j, f j.succ
            (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0) x).2 j) := by
      intro x
      have h1 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0) x).1 = x 0 := rfl
      have h2 : ∀ j : Fin n,
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0) x).2 j = x j.succ := by
        intro j
        change x ((0 : Fin (n + 1)).succAbove j) = x j.succ
        rw [Fin.zero_succAbove]
      rw [Fin.prod_univ_succ, h1]
      congr 1
    have hih : ∫⁻ z : Fin n → α, ∏ j, f j.succ (z j)
          ∂(Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j))
        = ∏ j, ∫⁻ y, f j.succ y ∂μ ((0 : Fin (n + 1)).succAbove j) := ih (fun j => μ ((0 : Fin (n + 1)).succAbove j)) (fun j => f j.succ)
      (fun j => hf j.succ)
    calc ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ
        = ∫⁻ x, f 0 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0) x).1
            * ∏ j, f j.succ
              (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0) x).2 j)
            ∂Measure.pi μ := lintegral_congr hpt
      _ = ∫⁻ p : α × (Fin n → α), f 0 p.1 * ∏ j, f j.succ (p.2 j)
            ∂((μ 0).prod (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j))) :=
          hmp.lintegral_comp hG
      _ = (∫⁻ y, f 0 y ∂μ 0) * ∫⁻ z : Fin n → α, ∏ j, f j.succ (z j)
            ∂(Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)) :=
          lintegral_prod_mul (f := f 0) (g := fun z : Fin n → α => ∏ j, f j.succ (z j))
            (hf 0).aemeasurable hg.aemeasurable
      _ = ∏ i, ∫⁻ y, f i y ∂μ i := by
          rw [hih, Fin.prod_univ_succ]
          simp only [Fin.zero_succAbove]

/-- A product of measures with densities has the product density. -/
theorem pl_pi_withDensity {α : Type*} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν]
    {f : α → ℝ≥0∞} (hf : Measurable f) [SigmaFinite (ν.withDensity f)] (n : ℕ) :
    (Measure.pi fun _ : Fin n => ν.withDensity f)
      = (Measure.pi fun _ : Fin n => ν).withDensity fun x => ∏ i, f (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  calc ((Measure.pi fun _ : Fin n => ν).withDensity fun x => ∏ i, f (x i)) (Set.pi Set.univ s)
      = ∫⁻ x in Set.pi Set.univ s, ∏ i, f (x i) ∂(Measure.pi fun _ : Fin n => ν) :=
        withDensity_apply _ (MeasurableSet.univ_pi hs)
    _ = ∫⁻ x, ∏ i, f (x i) ∂(Measure.pi fun i : Fin n => ν.restrict (s i)) := by
        rw [Measure.restrict_pi_pi]
    _ = ∏ i, ∫⁻ y, f y ∂(ν.restrict (s i)) :=
        pl_lintegral_pi_prod n (fun i => ν.restrict (s i)) (fun _ => f) (fun _ => hf)
    _ = ∏ i, (ν.withDensity f) (s i) :=
        Finset.prod_congr rfl fun i _ => (withDensity_apply f (hs i)).symm

theorem pl_pdf (y : ℝ) :
    gaussianPDFReal 0 1 y = (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
  rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, sub_zero]

theorem pl_norm_sq_toLp {d : ℕ} (x : Fin d → ℝ) :
    ‖(WithLp.toLp 2 x : E d)‖ ^ 2 = ∑ i, x i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x : E d)

theorem pl_prod_pdf {d : ℕ} (x : Fin d → ℝ) :
    ∏ i, gaussianPDF 0 1 (x i) = radialPDF d ‖(WithLp.toLp 2 x : E d)‖ := by
  have hsum : ∑ i, -x i ^ 2 / 2 = -‖(WithLp.toLp 2 x : E d)‖ ^ 2 / 2 := by
    rw [pl_norm_sq_toLp, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hreal : ∏ i, gaussianPDFReal 0 1 (x i)
      = (√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖(WithLp.toLp 2 x : E d)‖ ^ 2 / 2) := by
    simp only [pl_pdf]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, hsum]
  unfold radialPDF
  rw [← hreal, ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)]
  rfl

theorem pl_stdGaussian_eq_map (d : ℕ) :
    stdGaussian (E d) = (Measure.pi fun _ : Fin d => γ).map (WithLp.toLp 2) :=
  map_pi_eq_stdGaussian.symm

theorem pl_gamma_eq : γ = (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
  gaussianReal_of_var_ne_zero 0 one_ne_zero

theorem pl_pi_gamma_eq (d : ℕ) : (Measure.pi fun _ : Fin d => γ)
    = (volume : Measure (Fin d → ℝ)).withDensity fun x => ∏ i, gaussianPDF 0 1 (x i) := by
  haveI : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← pl_gamma_eq]
    infer_instance
  rw [pl_gamma_eq]
  exact pl_pi_withDensity (volume : Measure ℝ) (measurable_gaussianPDF 0 1) d

theorem stdGaussian_eq_withDensity (d : ℕ) :
    stdGaussian (E d) = (volume : Measure (E d)).withDensity (fun x => radialPDF d ‖x‖) := by
  have hT : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → E d) :=
    WithLp.measurable_toLp 2 (Fin d → ℝ)
  have hR : Measurable fun x : E d => radialPDF d ‖x‖ :=
    (pl_measurable_radialPDF d).comp measurable_norm
  ext s hs
  have hvol : ∫⁻ x in (WithLp.toLp 2 : (Fin d → ℝ) → E d) ⁻¹' s,
        radialPDF d ‖(WithLp.toLp 2 x : E d)‖
      = ∫⁻ y in s, radialPDF d ‖y‖ :=
    (PiLp.volume_preserving_toLp (Fin d)).setLIntegral_comp_preimage hs hR
  rw [pl_stdGaussian_eq_map, pl_pi_gamma_eq, Measure.map_apply hT hs,
    withDensity_apply _ (hT hs), withDensity_apply _ hs, ← hvol]
  exact lintegral_congr fun x => pl_prod_pdf x

/-! ## Part 2 (b). Almost-sure invertibility. BOTH ROUTES -/
/-- `⟪y, x⟫` is `N(0, ‖y‖²)`. -/
theorem map_inner_stdGaussian {d : ℕ} (y : E d) :
    (stdGaussian (E d)).map (fun x => ⟪y, x⟫) = gaussianReal 0 (‖y‖₊ ^ 2) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (E d)) (innerSL ℝ y)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  have hv : (‖y‖ ^ 2).toNNReal = ‖y‖₊ ^ 2 := by
    ext; simp [Real.coe_toNNReal _ (sq_nonneg ‖y‖)]
  rw [hv] at h
  exact h

/-- Two different coordinates of an i.i.d. family are an independent pair. -/
theorem pl_map_eval_pair {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {i j : ι} (hij : i ≠ j) :
    (Measure.pi fun _ : ι => μ).map (fun x => (x i, x j)) = μ.prod μ := by
  have hI : iIndepFun (fun (k : ι) (x : ι → α) => x k) (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (X := fun (_ : ι) (y : α) => y) fun _ => measurable_id.aemeasurable
  have mi : AEMeasurable (fun x : ι → α => x i) (Measure.pi fun _ : ι => μ) :=
    (measurable_pi_apply i).aemeasurable
  have mj : AEMeasurable (fun x : ι → α => x j) (Measure.pi fun _ : ι => μ) :=
    (measurable_pi_apply j).aemeasurable
  have ei : (Measure.pi fun _ : ι => μ).map (fun x : ι → α => x i) = μ :=
    (measurePreserving_eval (fun _ : ι => μ) i).map_eq
  have ej : (Measure.pi fun _ : ι => μ).map (fun x : ι → α => x j) = μ :=
    (measurePreserving_eval (fun _ : ι => μ) j).map_eq
  have h := (indepFun_iff_map_prod_eq_prod_map_map mi mj).mp (hI.indepFun hij)
  rw [ei, ej] at h
  exact h

theorem pl_orthonormal_pair {d : ℕ} (w₀ w₁ : E d) (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1)
    (h : ⟪w₀, w₁⟫ = 0) :
    w₀ ≠ w₁ ∧ Orthonormal ℝ ((↑) : ({w₀, w₁} : Set (E d)) → E d) := by
  classical
  have s₀ : ⟪w₀, w₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀, one_pow]
  have s₁ : ⟪w₁, w₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h' : ⟪w₁, w₀⟫ = 0 := by rw [real_inner_comm]; exact h
  have hne : w₀ ≠ w₁ := by
    intro heq
    rw [← heq, s₀] at h
    exact one_ne_zero h
  refine ⟨hne, orthonormal_subtype_iff_ite.mpr ?_⟩
  intro v hv w hw
  rcases (Set.mem_insert_iff.mp hv) with hv0 | hv1
  · rcases (Set.mem_insert_iff.mp hw) with hw0 | hw1
    · rw [hv0, hw0, if_pos rfl, s₀]
    · rw [hv0, Set.mem_singleton_iff.mp hw1, if_neg hne, h]
  · rcases (Set.mem_insert_iff.mp hw) with hw0 | hw1
    · rw [Set.mem_singleton_iff.mp hv1, hw0, if_neg hne.symm, h']
    · rw [Set.mem_singleton_iff.mp hv1, Set.mem_singleton_iff.mp hw1, if_pos rfl, s₁]

/-- Two orthonormal projections are independent standard Gaussians. -/
theorem map_pair_stdGaussian {d : ℕ} (w₀ w₁ : E d) (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1)
    (h : ⟪w₀, w₁⟫ = 0) :
    (stdGaussian (E d)).map (fun x => (⟪w₀, x⟫, ⟪w₁, x⟫)) = γ.prod γ := by
  obtain ⟨hne, hv⟩ := pl_orthonormal_pair w₀ w₁ h₀ h₁ h
  obtain ⟨u, b, hu, hb⟩ := hv.exists_orthonormalBasis_extension
  have m₀ : w₀ ∈ u := Finset.mem_coe.mp (hu (Set.mem_insert w₀ {w₁}))
  have m₁ : w₁ ∈ u :=
    Finset.mem_coe.mp (hu (Set.mem_insert_of_mem w₀ (Set.mem_singleton w₁)))
  have b₀ : b ⟨w₀, m₀⟩ = w₀ := congrFun hb ⟨w₀, m₀⟩
  have b₁ : b ⟨w₁, m₁⟩ = w₁ := congrFun hb ⟨w₁, m₁⟩
  have hij : (⟨w₀, m₀⟩ : u) ≠ ⟨w₁, m₁⟩ := fun heq => hne (congrArg Subtype.val heq)
  have c₀ : ∀ y : u → ℝ, ⟪w₀, ∑ i, y i • b i⟫ = y ⟨w₀, m₀⟩ := by
    intro y
    have := b.orthonormal.inner_right_fintype y ⟨w₀, m₀⟩
    rwa [b₀] at this
  have c₁ : ∀ y : u → ℝ, ⟪w₁, ∑ i, y i • b i⟫ = y ⟨w₁, m₁⟩ := by
    intro y
    have := b.orthonormal.inner_right_fintype y ⟨w₁, m₁⟩
    rwa [b₁] at this
  have hm1 : Measurable fun x : E d => (⟪w₀, x⟫, ⟪w₁, x⟫) :=
    Continuous.measurable (by fun_prop)
  have hm2 : Measurable fun y : u → ℝ => ∑ i, y i • b i :=
    Continuous.measurable (by fun_prop)
  have hcomp : (fun x : E d => (⟪w₀, x⟫, ⟪w₁, x⟫)) ∘ (fun y : u → ℝ => ∑ i, y i • b i)
      = fun y : u → ℝ => (y ⟨w₀, m₀⟩, y ⟨w₁, m₁⟩) := by
    funext y
    exact Prod.ext (c₀ y) (c₁ y)
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map hm1 hm2, hcomp]
  exact pl_map_eval_pair γ hij

theorem gaussian_tail (v : ℝ≥0) (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    gaussianReal 0 v {z | a ≤ |z|} ≤ ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * v))) := by
  have hsg : HasSubgaussianMGF (fun z : ℝ => z) v (gaussianReal 0 v) :=
    ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => by
      rw [mgf_fun_id_gaussianReal]
      exact le_of_eq (by simp)⟩
  have hpos : 0 ≤ Real.exp (-a ^ 2 / (2 * v)) := (Real.exp_pos _).le
  have h1 : gaussianReal 0 v {z | a ≤ z} ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * v))) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hpos).mpr (hsg.measure_ge_le ha)
  have h2 : gaussianReal 0 v {z | a ≤ -z} ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * v))) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hpos).mpr (hsg.neg.measure_ge_le ha)
  calc gaussianReal 0 v {z | a ≤ |z|}
      ≤ gaussianReal 0 v ({z | a ≤ z} ∪ {z | a ≤ -z}) :=
        measure_mono fun z hz => (le_abs.mp (show a ≤ |z| from hz)).elim
          (fun h => Or.inl h) (fun h => Or.inr h)
    _ ≤ gaussianReal 0 v {z | a ≤ z} + gaussianReal 0 v {z | a ≤ -z} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * v)))
          + ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * v))) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * v))) := by
        rw [← ENNReal.ofReal_add hpos hpos, two_mul (Real.exp _)]

/-- Small-ball bound; the true constant is `2/√(2π) < 1`. -/
theorem gaussian_small_ball {a : ℝ} (ha : 0 ≤ a) :
    γ {z | |z| < a} ≤ ENNReal.ofReal a := by
  have hset : {z : ℝ | |z| < a} = Set.Ioo (-a) a := by
    ext z
    exact (abs_lt : |z| < a ↔ -a < z ∧ z < a)
  have hsqrt : 2 ≤ √(2 * Real.pi) :=
    (Real.le_sqrt' (by norm_num)).mpr (by nlinarith [Real.pi_gt_three])
  have hc : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hc2 : (√(2 * Real.pi))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hsqrt
  have hpt : ∀ z : ℝ, gaussianPDF 0 1 z ≤ ENNReal.ofReal (√(2 * Real.pi))⁻¹ := by
    intro z
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pl_pdf]
    refine mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr ?_)
    have := sq_nonneg z
    linarith
  calc γ {z | |z| < a} = ∫⁻ z in Set.Ioo (-a) a, gaussianPDF 0 1 z := by
        rw [hset]
        exact gaussianReal_apply 0 one_ne_zero _
    _ ≤ ∫⁻ _z in Set.Ioo (-a) a, ENNReal.ofReal (√(2 * Real.pi))⁻¹ :=
        lintegral_mono fun z => hpt z
    _ = ENNReal.ofReal (√(2 * Real.pi))⁻¹ * ENNReal.ofReal (a - -a) := by
        rw [setLIntegral_const, Real.volume_Ioo]
    _ = ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (a - -a)) := (ENNReal.ofReal_mul hc).symm
    _ ≤ ENNReal.ofReal a := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (√(2 * Real.pi))⁻¹ * (a - -a) ≤ 2⁻¹ * (a - -a) :=
          mul_le_mul_of_nonneg_right hc2 (by linarith)
        linarith

theorem pl_integrable_sq : Integrable (fun z : ℝ => z ^ 2) γ :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq

theorem pl_integral_sq : ∫ z : ℝ, z ^ 2 ∂γ = 1 := by
  have h := variance_of_integral_eq_zero (X := fun x : ℝ => x) (μ := γ)
    measurable_id.aemeasurable integral_id_gaussianReal
  rw [variance_fun_id_gaussianReal, NNReal.coe_one] at h
  exact h.symm

theorem lintegral_abs_gaussian_le : ∫⁻ z, ENNReal.ofReal |z| ∂γ ≤ 1 := by
  have h1 : ∫ _z : ℝ, (1 : ℝ) ∂γ = 1 := by simp
  have hI : Integrable (fun z : ℝ => (1 + z ^ 2) / 2) γ :=
    ((integrable_const (1 : ℝ)).add pl_integrable_sq).div_const 2
  have hi : ∫ z : ℝ, (1 + z ^ 2) / 2 ∂γ = 1 := by
    rw [integral_div, integral_add (integrable_const (1 : ℝ)) pl_integrable_sq, h1,
      pl_integral_sq]
    norm_num
  have hnn : ∀ z : ℝ, 0 ≤ (1 + z ^ 2) / 2 := fun z => by positivity
  calc ∫⁻ z, ENNReal.ofReal |z| ∂γ
      ≤ ∫⁻ z : ℝ, ENNReal.ofReal ((1 + z ^ 2) / 2) ∂γ := by
        refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
        have h2 := sq_nonneg (|z| - 1)
        have h3 := sq_abs z
        nlinarith [h2, h3]
    _ = ENNReal.ofReal (∫ z : ℝ, (1 + z ^ 2) / 2 ∂γ) :=
        (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hnn)).symm
    _ = 1 := by rw [hi, ENNReal.ofReal_one]

/-- `-log(1 - y) ≤ y + y²` for `|y| ≤ 1/2`, in exponential form. -/
theorem pl_exp_bound {y : ℝ} (h1 : -(1 / 2) ≤ y) (h2 : y ≤ 1 / 2) :
    1 ≤ (1 - y) * Real.exp (y + y ^ 2) := by
  have h1y : 0 ≤ 1 - y := by linarith
  rcases le_total 0 y with hy | hy
  · have hw : 0 ≤ y + y ^ 2 := by positivity
    have hq := Real.quadratic_le_exp_of_nonneg hw
    have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith
    have hy3 : y ^ 3 ≤ 1 / 8 := by
      have h := mul_le_mul h2 hy2 (sq_nonneg y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc y ^ 3 = y * y ^ 2 := by ring
        _ ≤ 1 / 2 * (1 / 4) := h
        _ = 1 / 8 := by norm_num
    have hnn : 0 ≤ y ^ 2 / 2 * (1 - y - y ^ 2 - y ^ 3) :=
      mul_nonneg (by positivity) (by linarith)
    calc (1 : ℝ) ≤ 1 + y ^ 2 / 2 * (1 - y - y ^ 2 - y ^ 3) := by linarith
      _ = (1 - y) * (1 + (y + y ^ 2) + (y + y ^ 2) ^ 2 / 2) := by ring
      _ ≤ (1 - y) * Real.exp (y + y ^ 2) := mul_le_mul_of_nonneg_left hq h1y
  · have hq := Real.add_one_le_exp (y + y ^ 2)
    have hy3 : 0 ≤ -y * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
    calc (1 : ℝ) ≤ 1 + -y * y ^ 2 := by linarith
      _ = (1 - y) * (y + y ^ 2 + 1) := by ring
      _ ≤ (1 - y) * Real.exp (y + y ^ 2) := mul_le_mul_of_nonneg_left hq h1y

theorem pl_sqrt_bound {t : ℝ} (ht : |t| ≤ 1 / 4) :
    (√(2 * Real.pi))⁻¹ * √(Real.pi / (1 / 2 - t)) ≤ Real.exp (t + 2 * t ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  have hb : 0 < 1 / 2 - t := by linarith
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hb' : 1 / 2 - t ≠ 0 := hb.ne'
  have halg : ∀ b : ℝ, b ≠ 0 → (2 * Real.pi)⁻¹ * (Real.pi / b) = 1 / (2 * b) := by
    intro b hb0
    field_simp
  have hkey : 1 ≤ (1 - 2 * t) * Real.exp (2 * t + (2 * t) ^ 2) :=
    pl_exp_bound (by linarith) (by linarith)
  have hexp : Real.exp (t + 2 * t ^ 2) ^ 2 = Real.exp (2 * t + (2 * t) ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), halg _ hb']
  refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
  rw [hexp, div_le_iff₀ (by linarith)]
  calc (1 : ℝ) ≤ (1 - 2 * t) * Real.exp (2 * t + (2 * t) ^ 2) := hkey
    _ = Real.exp (2 * t + (2 * t) ^ 2) * (2 * (1 / 2 - t)) := by ring

theorem pl_measurable_exp_sq (t : ℝ) :
    Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (t * z ^ 2)) :=
  Measurable.ennreal_ofReal (by fun_prop)

/-- Moment generating function of the square of one standard Gaussian. -/
theorem pl_mgf_sq {t : ℝ} (ht : |t| ≤ 1 / 4) :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (t * z ^ 2)) ∂γ
      ≤ ENNReal.ofReal (Real.exp (t + 2 * t ^ 2)) := by
  have hb : 0 < 1 / 2 - t := by linarith [(abs_le.mp ht).2]
  have hc : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpt : ∀ z : ℝ,
      (gaussianPDF 0 1 * fun z : ℝ => ENNReal.ofReal (Real.exp (t * z ^ 2))) z
        = ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * z ^ 2)) := by
    intro z
    have he : -z ^ 2 / 2 + t * z ^ 2 = -(1 / 2 - t) * z ^ 2 := by ring
    change ENNReal.ofReal (gaussianPDFReal 0 1 z) * ENNReal.ofReal (Real.exp (t * z ^ 2)) = _
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z), pl_pdf, mul_assoc,
      ← Real.exp_add, he]
  have hint : Integrable
      (fun z : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * z ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  have hnn : ∀ z : ℝ, 0 ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * z ^ 2) :=
    fun z => mul_nonneg hc (Real.exp_pos _).le
  rw [pl_gamma_eq, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      (pl_measurable_exp_sq t), lintegral_congr hpt,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), integral_const_mul,
    integral_gaussian]
  exact ENNReal.ofReal_le_ofReal (pl_sqrt_bound ht)

theorem pl_measurable_exp_normSq (d : ℕ) (t : ℝ) :
    Measurable fun x : E d => ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2)) :=
  Measurable.ennreal_ofReal (by fun_prop)

/-- Moment generating function of `‖x‖²` in dimension `d`. -/
theorem pl_mgf_normSq (d : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2)) ∂stdGaussian (E d)
      ≤ ENNReal.ofReal (Real.exp (d * (t + 2 * t ^ 2))) := by
  have hT : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → E d) :=
    WithLp.measurable_toLp 2 (Fin d → ℝ)
  have hpt : ∀ x : Fin d → ℝ,
      ENNReal.ofReal (Real.exp (t * ‖(WithLp.toLp 2 x : E d)‖ ^ 2))
        = ∏ i, ENNReal.ofReal (Real.exp (t * x i ^ 2)) := by
    intro x
    rw [pl_norm_sq_toLp, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  have h1 := pl_mgf_sq ht
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2)) ∂stdGaussian (E d)
      = ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (Real.exp (t * ‖(WithLp.toLp 2 x : E d)‖ ^ 2))
          ∂(Measure.pi fun _ : Fin d => γ) := by
        rw [pl_stdGaussian_eq_map]
        exact lintegral_map (pl_measurable_exp_normSq d t) hT
    _ = ∫⁻ x : Fin d → ℝ, ∏ i, ENNReal.ofReal (Real.exp (t * x i ^ 2))
          ∂(Measure.pi fun _ : Fin d => γ) := lintegral_congr hpt
    _ = ∏ _i : Fin d, ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (t * z ^ 2)) ∂γ :=
        pl_lintegral_pi_prod d (fun _ => γ)
          (fun _ z => ENNReal.ofReal (Real.exp (t * z ^ 2))) (fun _ => pl_measurable_exp_sq t)
    _ = (∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (t * z ^ 2)) ∂γ) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ENNReal.ofReal (Real.exp (t + 2 * t ^ 2)) ^ d := by gcongr
    _ = ENNReal.ofReal (Real.exp (d * (t + 2 * t ^ 2))) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]

/-- Chernoff bound for `t ‖x‖²`, for either sign of `t`. -/
theorem pl_chernoff (d : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 4) (c : ℝ) :
    stdGaussian (E d) {x | c ≤ t * ‖x‖ ^ 2}
      ≤ ENNReal.ofReal (Real.exp (d * (t + 2 * t ^ 2) - c)) := by
  have hM : ENNReal.ofReal (Real.exp c) * stdGaussian (E d)
        {x | ENNReal.ofReal (Real.exp c) ≤ ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2))}
      ≤ ENNReal.ofReal (Real.exp (d * (t + 2 * t ^ 2))) :=
    (mul_meas_ge_le_lintegral (pl_measurable_exp_normSq d t) _).trans (pl_mgf_normSq d ht)
  have hone : ENNReal.ofReal (Real.exp (-c)) * ENNReal.ofReal (Real.exp c) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  calc stdGaussian (E d) {x | c ≤ t * ‖x‖ ^ 2}
      ≤ stdGaussian (E d)
          {x | ENNReal.ofReal (Real.exp c) ≤ ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2))} :=
        measure_mono fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
    _ = ENNReal.ofReal (Real.exp (-c)) * (ENNReal.ofReal (Real.exp c) * stdGaussian (E d)
          {x | ENNReal.ofReal (Real.exp c) ≤ ENNReal.ofReal (Real.exp (t * ‖x‖ ^ 2))}) := by
        rw [← mul_assoc, hone, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-c))
          * ENNReal.ofReal (Real.exp (d * (t + 2 * t ^ 2))) := mul_le_mul' le_rfl hM
    _ = ENNReal.ofReal (Real.exp (d * (t + 2 * t ^ 2) - c)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_eq_sub]

/-- Chi-square tail, with the constant used in [P] step 5, item 3. -/
theorem chiSquare_tail {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    stdGaussian (E d) {x | u ≤ |‖x‖ ^ 2 / d - 1|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 8)) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have t1 : |u / 4| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have t2 : |-(u / 4)| ≤ 1 / 4 := by rw [abs_neg]; exact t1
  have hpos : 0 ≤ Real.exp (-(d * u ^ 2) / 8) := (Real.exp_pos _).le
  have hA : stdGaussian (E d) {x | u / 4 * ((1 + u) * d) ≤ u / 4 * ‖x‖ ^ 2}
      ≤ ENNReal.ofReal (Real.exp (-(d * u ^ 2) / 8)) := by
    have h := pl_chernoff d t1 (u / 4 * ((1 + u) * d))
    have he : (d : ℝ) * (u / 4 + 2 * (u / 4) ^ 2) - u / 4 * ((1 + u) * d)
        = -(d * u ^ 2) / 8 := by ring
    rwa [he] at h
  have hB : stdGaussian (E d) {x | -(u / 4) * ((1 - u) * d) ≤ -(u / 4) * ‖x‖ ^ 2}
      ≤ ENNReal.ofReal (Real.exp (-(d * u ^ 2) / 8)) := by
    have h := pl_chernoff d t2 (-(u / 4) * ((1 - u) * d))
    have he : (d : ℝ) * (-(u / 4) + 2 * (-(u / 4)) ^ 2) - -(u / 4) * ((1 - u) * d)
        = -(d * u ^ 2) / 8 := by ring
    rwa [he] at h
  have hsub : {x : E d | u ≤ |‖x‖ ^ 2 / d - 1|}
      ⊆ {x | u / 4 * ((1 + u) * d) ≤ u / 4 * ‖x‖ ^ 2}
        ∪ {x | -(u / 4) * ((1 - u) * d) ≤ -(u / 4) * ‖x‖ ^ 2} := by
    intro x hx
    rcases le_abs.mp (show u ≤ |‖x‖ ^ 2 / d - 1| from hx) with h | h
    · refine Or.inl ?_
      have h1 : 1 + u ≤ ‖x‖ ^ 2 / d := by linarith
      have h2 : (1 + u) * d ≤ ‖x‖ ^ 2 := (le_div_iff₀ hd').mp h1
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    · refine Or.inr ?_
      have h1 : ‖x‖ ^ 2 / d ≤ 1 - u := by linarith
      have h2 : ‖x‖ ^ 2 ≤ (1 - u) * d := (div_le_iff₀ hd').mp h1
      exact mul_le_mul_of_nonpos_left h2 (by linarith)
  calc stdGaussian (E d) {x | u ≤ |‖x‖ ^ 2 / d - 1|}
      ≤ stdGaussian (E d) ({x | u / 4 * ((1 + u) * d) ≤ u / 4 * ‖x‖ ^ 2}
        ∪ {x | -(u / 4) * ((1 - u) * d) ≤ -(u / 4) * ‖x‖ ^ 2}) := measure_mono hsub
    _ ≤ stdGaussian (E d) {x | u / 4 * ((1 + u) * d) ≤ u / 4 * ‖x‖ ^ 2}
        + stdGaussian (E d) {x | -(u / 4) * ((1 - u) * d) ≤ -(u / 4) * ‖x‖ ^ 2} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(d * u ^ 2) / 8))
        + ENNReal.ofReal (Real.exp (-(d * u ^ 2) / 8)) := add_le_add hA hB
    _ = ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 8)) := by
        rw [← ENNReal.ofReal_add hpos hpos, two_mul]


end

end B301
