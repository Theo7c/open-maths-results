/- B3-01 probability half: Parts 0 to 3: model, registry law, invertibility, tails -/
import OMAStatements.S_mo_485413_large_power
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301

noncomputable section

open OMA.S_mo_485413_large_power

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

/-! ## Part 1 (a). Normalised Gaussian columns have the registry law. BOTH ROUTES -/

/-- Direction of a vector, with a fallback `e` at the origin. Taking `e : UnitSphere d` as an
argument encodes `d ≥ 1` (the sphere is empty for `d = 0`). -/
def dir {d : ℕ} (e : UnitSphere d) (x : E d) : UnitSphere d :=
  if h : x = 0 then e
  else ⟨‖x‖⁻¹ • x, by
    have hx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp [norm_smul, hx]⟩

theorem measurable_dir {d : ℕ} (e : UnitSphere d) : Measurable (dir e) := by
  have hval : Measurable (fun x : E d => if x = 0 then (e : E d) else ‖x‖⁻¹ • x) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have hmem : ∀ x : E d, (if x = 0 then (e : E d) else ‖x‖⁻¹ • x) ∈ Metric.sphere (0 : E d) 1 := by
    intro x
    have h := (dir e x).2
    unfold dir at h
    split_ifs at h ⊢ <;> simpa using h
  have hdir : dir e = fun x => ⟨_, hmem x⟩ := by
    funext x
    apply Subtype.ext
    unfold dir
    split_ifs <;> rfl
  rw [hdir]
  exact hval.subtype_mk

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

/-- The radial integral; its value is never needed, only that it is a constant in `s`. -/
def radialMass (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ r : Set.Ioi (0 : ℝ), radialPDF d r ∂Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1)

/-- `dir` and the norm are the two polar coordinates of a non-zero vector. -/
theorem pl_dir_eq_fst {d : ℕ} (e : UnitSphere d) (x : ({0}ᶜ : Set (E d))) :
    dir e (x : E d) = (homeomorphUnitSphereProd (E d) x).1 := by
  have hx : (x : E d) ≠ 0 := x.2
  apply Subtype.ext
  have h1 : ((dir e (x : E d) : UnitSphere d) : E d) = ‖(x : E d)‖⁻¹ • (x : E d) := by
    simp only [dir, dif_neg hx]
  have h2 : ((homeomorphUnitSphereProd (E d) x).1 : E d) = ‖(x : E d)‖⁻¹ • (x : E d) := by
    simp
  exact h1.trans h2.symm

theorem pl_norm_eq_snd {d : ℕ} (x : ({0}ᶜ : Set (E d))) :
    ((homeomorphUnitSphereProd (E d) x).2 : ℝ) = ‖(x : E d)‖ := by
  simp

/-- Polar coordinates: the direction law is a multiple of `toSphere`. -/
theorem map_dir_apply {d : ℕ} (e : UnitSphere d) {s : Set (UnitSphere d)} (hs : MeasurableSet s) :
    (stdGaussian (E d)).map (dir e) s
      = (volume : Measure (E d)).toSphere s * radialMass d := by
  haveI : Nontrivial (E d) := by
    refine ⟨⟨(e : E d), 0, fun h => ?_⟩⟩
    have h1 : ‖(e : E d)‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hpre : MeasurableSet (dir e ⁻¹' s) := measurable_dir e hs
  have hcompl : MeasurableSet ({0}ᶜ : Set (E d)) := (measurableSet_singleton 0).compl
  have hS : Measurable (s.indicator fun _ : UnitSphere d => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hs
  have hr : Measurable fun r : Set.Ioi (0 : ℝ) => radialPDF d (r : ℝ) :=
    (pl_measurable_radialPDF d).comp measurable_subtype_coe
  have hH : Measurable fun p : UnitSphere d × Set.Ioi (0 : ℝ) =>
      s.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * radialPDF d (p.2 : ℝ) :=
    (hS.comp measurable_fst).mul (hr.comp measurable_snd)
  have hpt : ∀ x : ({0}ᶜ : Set (E d)),
      (dir e ⁻¹' s).indicator (fun y : E d => radialPDF d ‖y‖) (x : E d)
        = s.indicator (fun _ => (1 : ℝ≥0∞)) (homeomorphUnitSphereProd (E d) x).1
          * radialPDF d ((homeomorphUnitSphereProd (E d) x).2 : ℝ) := by
    intro x
    rw [← pl_dir_eq_fst e x, pl_norm_eq_snd x]
    by_cases hxs : dir e (x : E d) ∈ s
    · have hxs' : (x : E d) ∈ dir e ⁻¹' s := hxs
      rw [Set.indicator_of_mem hxs', Set.indicator_of_mem hxs, one_mul]
    · have hxs' : (x : E d) ∉ dir e ⁻¹' s := hxs
      rw [Set.indicator_of_notMem hxs', Set.indicator_of_notMem hxs, zero_mul]
  have hmp := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
  calc (stdGaussian (E d)).map (dir e) s
      = ∫⁻ x in dir e ⁻¹' s, radialPDF d ‖x‖ := by
        rw [Measure.map_apply (measurable_dir e) hs, stdGaussian_eq_withDensity,
          withDensity_apply _ hpre]
    _ = ∫⁻ x : E d, (dir e ⁻¹' s).indicator (fun y : E d => radialPDF d ‖y‖) x :=
        (lintegral_indicator hpre _).symm
    _ = ∫⁻ x in ({0}ᶜ : Set (E d)),
          (dir e ⁻¹' s).indicator (fun y : E d => radialPDF d ‖y‖) x := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set (E d)),
          (dir e ⁻¹' s).indicator (fun y : E d => radialPDF d ‖y‖) (x : E d)
          ∂((volume : Measure (E d)).comap Subtype.val) :=
        (lintegral_subtype_comap hcompl _).symm
    _ = ∫⁻ x : ({0}ᶜ : Set (E d)),
          s.indicator (fun _ => (1 : ℝ≥0∞)) (homeomorphUnitSphereProd (E d) x).1
            * radialPDF d ((homeomorphUnitSphereProd (E d) x).2 : ℝ)
          ∂((volume : Measure (E d)).comap Subtype.val) := lintegral_congr hpt
    _ = ∫⁻ p : UnitSphere d × Set.Ioi (0 : ℝ),
          s.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * radialPDF d (p.2 : ℝ)
          ∂((volume : Measure (E d)).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1))) :=
        hmp.lintegral_comp hH
    _ = (∫⁻ y : UnitSphere d, s.indicator (fun _ => (1 : ℝ≥0∞)) y
            ∂(volume : Measure (E d)).toSphere) * radialMass d :=
        lintegral_prod_mul (f := s.indicator fun _ : UnitSphere d => (1 : ℝ≥0∞))
          (g := fun r : Set.Ioi (0 : ℝ) => radialPDF d (r : ℝ))
          hS.aemeasurable hr.aemeasurable
    _ = (volume : Measure (E d)).toSphere s * radialMass d := by
        rw [lintegral_indicator_const hs, one_mul]

/-- A probability measure that is a multiple of `ν` is `ν` divided by its total mass. This is the
"total mass constant" step: no value for the sphere's area is required. -/
theorem eq_normalised {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    (C : ℝ≥0∞) (h : ∀ s, MeasurableSet s → μ s = ν s * C) :
    μ = (ν Set.univ)⁻¹ • ν := by
  have h1 : C * ν Set.univ = 1 := by
    rw [mul_comm, ← h _ MeasurableSet.univ, measure_univ]
  have hC : C = (ν Set.univ)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left h1
  ext s hs
  rw [h s hs, hC, Measure.smul_apply, smul_eq_mul, mul_comm]

/-- One normalised Gaussian vector is exactly `uniformSphere d`, for every `d ≥ 1`
(including `d = 1`, two points). -/
theorem map_dir_eq_uniformSphere {d : ℕ} (e : UnitSphere d) :
    (stdGaussian (E d)).map (dir e) = uniformSphere d := by
  haveI : IsProbabilityMeasure ((stdGaussian (E d)).map (dir e)) :=
    Measure.isProbabilityMeasure_map (measurable_dir e).aemeasurable
  exact eq_normalised _ _ (radialMass d) fun s hs => map_dir_apply e hs

/-- **(a)** The registry law is the pushforward of independent Gaussian columns. -/
theorem law_eq_map_gaussCols {d : ℕ} (e : UnitSphere d) :
    law d = (gaussCols d).map (fun x j => dir e (x j)) := by
  haveI : ∀ _ : Fin d, SigmaFinite ((stdGaussian (E d)).map (dir e)) := fun _ => by
    haveI : IsProbabilityMeasure ((stdGaussian (E d)).map (dir e)) :=
      Measure.isProbabilityMeasure_map (measurable_dir e).aemeasurable
    infer_instance
  unfold law gaussCols
  rw [Measure.pi_map_pi fun _ => (measurable_dir e).aemeasurable]
  simp only [map_dir_eq_uniformSphere]

/-- Transfer of a probability bound. `s` is the registry failure set in the application; it is
measurable because it is cut out by polynomials in the entries. -/
theorem law_apply {d : ℕ} (e : UnitSphere d) {s : Set (Fin d → UnitSphere d)}
    (hs : MeasurableSet s) : law d s = gaussCols d {x | (fun j => dir e (x j)) ∈ s} := by
  rw [law_eq_map_gaussCols e, Measure.map_apply _ hs]
  · rfl
  · exact measurable_pi_lambda _ fun j => (measurable_dir e).comp (measurable_pi_apply j)

/-! ## Part 2 (b). Almost-sure invertibility. BOTH ROUTES -/

theorem gaussCols_ac_volume (d : ℕ) : gaussCols d ≪ (volume : Measure (Cols d)) :=
  pi_absolutelyContinuous _ _ (stdGaussian_ac_volume d) d

/-- `X + t I` is singular for finitely many `t` only. -/
theorem finite_singular_shift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    {t : ℝ | (A + Matrix.scalar (Fin d) t).det = 0}.Finite := by
  have h := Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-A)).ne_zero
  refine h.subset fun t ht => ?_
  simpa [Polynomial.IsRoot, Matrix.eval_charpoly, sub_neg_eq_add, add_comm] using ht

theorem pl_continuous_det (d : ℕ) : Continuous fun x : Cols d => (colMat x).det := by
  have h : Continuous fun x : Cols d => colMat x :=
    continuous_matrix fun i j => pl_continuous_entry i j
  exact h.matrix_det

/-- Moving the columns along the diagonal direction adds a scalar matrix. -/
theorem pl_colMat_shift {d : ℕ} (y : Cols d) (t : ℝ) :
    colMat (y + t • fun j : Fin d => (EuclideanSpace.single j (1 : ℝ) : E d))
      = colMat y + Matrix.scalar (Fin d) t := by
  ext i j
  change y j i + t * (EuclideanSpace.single j (1 : ℝ) : E d) i
    = y j i + Matrix.diagonal (fun _ : Fin d => t) i j
  rw [PiLp.single_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, mul_one]
  · rw [if_neg hij, if_neg hij, mul_zero]

/-- Lebesgue-almost every matrix is invertible. Fubini along the line `t ↦ X + t I`; no induction
over minors and no polynomial-zero-set theorem is needed. -/
theorem volume_ae_det_ne_zero (d : ℕ) :
    ∀ᵐ x ∂(volume : Measure (Cols d)), (colMat x).det ≠ 0 := by
  have hs : MeasurableSet {x : Cols d | (colMat x).det ≠ 0} :=
    (isOpen_ne_fun (pl_continuous_det d) continuous_const).measurableSet
  refine ae_mem_of_ae_add_linearMap_mem
    (LinearMap.toSpanSingleton ℝ (Cols d)
      fun j : Fin d => (EuclideanSpace.single j (1 : ℝ) : E d))
    (volume : Measure ℝ) (volume : Measure (Cols d)) hs fun y => ?_
  have hz : (volume : Measure ℝ)
      {t : ℝ | (colMat y + Matrix.scalar (Fin d) t).det = 0} = 0 :=
    (finite_singular_shift (colMat y)).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hz] with t ht
  change (colMat (y + t • fun j : Fin d => (EuclideanSpace.single j (1 : ℝ) : E d))).det ≠ 0
  rw [pl_colMat_shift]
  exact ht

/-- **(b)** -/
theorem gaussCols_ae_det_ne_zero (d : ℕ) : ∀ᵐ x ∂gaussCols d, (colMat x).det ≠ 0 :=
  (gaussCols_ac_volume d).ae_le (volume_ae_det_ne_zero d)

theorem linearIndependent_iff_det {d : ℕ} (x : Cols d) :
    LinearIndependent ℝ x ↔ (colMat x).det ≠ 0 := by
  have h1 : LinearIndependent ℝ (colMat x).col ↔ LinearIndependent ℝ x :=
    LinearMap.linearIndependent_iff (v := x)
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap (LinearEquiv.ker _)
  rw [← h1, Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

theorem gaussCols_ae_posDef (d : ℕ) : ∀ᵐ x ∂gaussCols d, (gramM x).PosDef := by
  filter_upwards [gaussCols_ae_det_ne_zero d] with x hx
  exact Matrix.posDef_gram_of_linearIndependent ((linearIndependent_iff_det x).mpr hx)

/-! ## Part 3 (c). Projections, small balls, tails and union bounds. BOTH ROUTES -/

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

/-- `Pr(|b₁| < t |b₀|) ≤ t`. Replaces the arcsine/Cauchy computation. -/
theorem gaussian_ratio {t : ℝ} (ht : 0 ≤ t) :
    (γ.prod γ) {p : ℝ × ℝ | |p.2| < t * |p.1|} ≤ ENNReal.ofReal t := by
  have hm : MeasurableSet {p : ℝ × ℝ | |p.2| < t * |p.1|} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  rw [Measure.prod_apply hm]
  calc ∫⁻ z, γ (Prod.mk z ⁻¹' {p : ℝ × ℝ | |p.2| < t * |p.1|}) ∂γ
      ≤ ∫⁻ z, ENNReal.ofReal t * ENNReal.ofReal |z| ∂γ := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul ht]
        exact gaussian_small_ball (by positivity)
    _ = ENNReal.ofReal t * ∫⁻ z, ENNReal.ofReal |z| ∂γ :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal t := by
        calc _ ≤ ENNReal.ofReal t * 1 := by gcongr; exact lintegral_abs_gaussian_le
          _ = _ := mul_one _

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

/-- `rho → 0`: all diagonal entries of `W` are near 1. -/
theorem diag_union {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    gaussCols d {x | ∃ j, u ≤ |‖x j‖ ^ 2 / d - 1|}
      ≤ ENNReal.ofReal (2 * d * Real.exp (-(d * u ^ 2) / 8)) := by
  have hS : MeasurableSet {y : E d | u ≤ |‖y‖ ^ 2 / d - 1|} :=
    measurableSet_le measurable_const (Continuous.measurable (by fun_prop))
  have hcol : ∀ j : Fin d, gaussCols d {x | u ≤ |‖x j‖ ^ 2 / d - 1|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 8)) := by
    intro j
    have h : gaussCols d {x | u ≤ |‖x j‖ ^ 2 / d - 1|}
        = stdGaussian (E d) {y | u ≤ |‖y‖ ^ 2 / d - 1|} :=
      (measurePreserving_eval (fun _ : Fin d => stdGaussian (E d)) j).measure_preimage
        hS.nullMeasurableSet
    rw [h]
    exact chiSquare_tail hd hu hu1
  have hset : {x : Cols d | ∃ j, u ≤ |‖x j‖ ^ 2 / d - 1|}
      = ⋃ j, {x : Cols d | u ≤ |‖x j‖ ^ 2 / d - 1|} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  rw [hset]
  calc gaussCols d (⋃ j, {x : Cols d | u ≤ |‖x j‖ ^ 2 / d - 1|})
      ≤ ∑ j, gaussCols d {x : Cols d | u ≤ |‖x j‖ ^ 2 / d - 1|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin d, ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 8)) :=
        Finset.sum_le_sum fun j _ => hcol j
    _ = ENNReal.ofReal (2 * d * Real.exp (-(d * u ^ 2) / 8)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
        congr 1
        ring

theorem pl_tendsto_nat_mul_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℕ => (d : ℝ) * Real.exp (-(c * d))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun d : ℕ => c * (d : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin).const_mul c⁻¹
  rw [mul_zero] at h
  refine h.congr fun d => ?_
  change c⁻¹ * ((c * (d : ℝ)) ^ 1 * Real.exp (-(c * d))) = d * Real.exp (-(c * d))
  rw [pow_one, mul_assoc, inv_mul_cancel_left₀ hc.ne']

theorem diag_tendsto {u : ℝ} (hu : 0 < u) :
    Tendsto (fun d : ℕ => gaussCols d {x | ∃ j, u ≤ |‖x j‖ ^ 2 / d - 1|}) atTop (𝓝 0) := by
  have hv : 0 < min u 1 := lt_min hu one_pos
  have hv1 : min u 1 ≤ 1 := min_le_right u 1
  have hreal : Tendsto
      (fun d : ℕ => 2 * (d : ℝ) * Real.exp (-(d * (min u 1) ^ 2) / 8)) atTop (𝓝 0) := by
    have hc : 0 < (min u 1) ^ 2 / 8 := div_pos (pow_pos hv 2) (by norm_num)
    have h := (pl_tendsto_nat_mul_exp hc).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun d => ?_
    have he : -((min u 1) ^ 2 / 8 * (d : ℝ)) = -(d * (min u 1) ^ 2) / 8 := by ring
    change 2 * ((d : ℝ) * Real.exp (-((min u 1) ^ 2 / 8 * (d : ℝ))))
      = 2 * (d : ℝ) * Real.exp (-(d * (min u 1) ^ 2) / 8)
    rw [he, mul_assoc]
  have hlim := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun d => by simp) ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  refine le_trans (measure_mono ?_) (diag_union hd hv hv1)
  rintro x ⟨j, hj⟩
  exact ⟨j, (min_le_left u 1).trans hj⟩

/-- The bound of `inner_tail` for one fixed value `y` of the first column. -/
theorem pl_inner_tail_slice {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) (y : E d) :
    stdGaussian (E d) {z | u ≤ |⟪y, z⟫| / d ∧ ‖y‖ ^ 2 ≤ 2 * d}
      ≤ ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 4)) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hy : ‖y‖ ^ 2 ≤ 2 * d
  swap
  · have h0 : {z : E d | u ≤ |⟪y, z⟫| / d ∧ ‖y‖ ^ 2 ≤ 2 * d} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => hy hz.2
    rw [h0, measure_empty]
    simp
  by_cases hy0 : y = 0
  · rcases hu.eq_or_lt with hu0 | hu0
    · refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
      rw [← hu0]
      norm_num
    · have h0 : {z : E d | u ≤ |⟪y, z⟫| / d ∧ ‖y‖ ^ 2 ≤ 2 * d} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
        have h1 : u ≤ |⟪y, z⟫| / d := hz.1
        rw [hy0, inner_zero_left, abs_zero, zero_div] at h1
        linarith
      rw [h0, measure_empty]
      simp
  · have hn : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy0) 2
    have hv : (‖y‖₊ ^ 2 : ℝ≥0) ≠ 0 := pow_ne_zero 2 (nnnorm_ne_zero_iff.mpr hy0)
    have hcast : ((‖y‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖y‖ ^ 2 := by
      rw [NNReal.coe_pow, coe_nnnorm]
    have hm : Measurable fun z : E d => ⟪y, z⟫ := Continuous.measurable (by fun_prop)
    have hW : MeasurableSet {w : ℝ | u * d ≤ |w|} :=
      measurableSet_le measurable_const (Continuous.measurable (by fun_prop))
    have hexp : -(u * d) ^ 2 / (2 * ‖y‖ ^ 2) ≤ -(d * u ^ 2) / 4 := by
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by linarith)]
      have h1 : 2 * (d * u ^ 2) * ‖y‖ ^ 2 ≤ 2 * (d * u ^ 2) * (2 * d) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      calc (d : ℝ) * u ^ 2 * (2 * ‖y‖ ^ 2) = 2 * (d * u ^ 2) * ‖y‖ ^ 2 := by ring
        _ ≤ 2 * (d * u ^ 2) * (2 * d) := h1
        _ = (u * d) ^ 2 * 4 := by ring
    have htail := gaussian_tail (‖y‖₊ ^ 2) hv (mul_nonneg hu hd'.le)
    rw [hcast, ← map_inner_stdGaussian y, Measure.map_apply hm hW] at htail
    calc stdGaussian (E d) {z | u ≤ |⟪y, z⟫| / d ∧ ‖y‖ ^ 2 ≤ 2 * d}
        ≤ stdGaussian (E d) ((fun z : E d => ⟪y, z⟫) ⁻¹' {w : ℝ | u * d ≤ |w|}) :=
          measure_mono fun z hz => (le_div_iff₀ hd').mp hz.1
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(u * d) ^ 2 / (2 * ‖y‖ ^ 2))) := htail
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 4)) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num))

/-- One off-diagonal pair, conditioning on `x a`. -/
theorem inner_tail {d : ℕ} (hd : 0 < d) {a b : Fin d} (hab : a ≠ b) {u : ℝ} (hu : 0 ≤ u) :
    gaussCols d {x | u ≤ |⟪x a, x b⟫| / d ∧ ‖x a‖ ^ 2 ≤ 2 * d}
      ≤ ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 4)) := by
  have hT : MeasurableSet
      {p : E d × E d | u ≤ |⟪p.1, p.2⟫| / d ∧ ‖p.1‖ ^ 2 ≤ 2 * d} := by
    have h1 : MeasurableSet {p : E d × E d | u ≤ |⟪p.1, p.2⟫| / d} :=
      measurableSet_le measurable_const (Continuous.measurable (by fun_prop))
    have h2 : MeasurableSet {p : E d × E d | ‖p.1‖ ^ 2 ≤ 2 * d} :=
      measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const
    exact h1.inter h2
  have hm : Measurable fun x : Cols d => (x a, x b) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hjoint : (gaussCols d).map (fun x : Cols d => (x a, x b))
      = (stdGaussian (E d)).prod (stdGaussian (E d)) :=
    pl_map_eval_pair (stdGaussian (E d)) hab
  calc gaussCols d {x | u ≤ |⟪x a, x b⟫| / d ∧ ‖x a‖ ^ 2 ≤ 2 * d}
      = (gaussCols d).map (fun x : Cols d => (x a, x b))
          {p : E d × E d | u ≤ |⟪p.1, p.2⟫| / d ∧ ‖p.1‖ ^ 2 ≤ 2 * d} :=
        (Measure.map_apply hm hT).symm
    _ = ∫⁻ y, stdGaussian (E d) (Prod.mk y ⁻¹'
          {p : E d × E d | u ≤ |⟪p.1, p.2⟫| / d ∧ ‖p.1‖ ^ 2 ≤ 2 * d}) ∂stdGaussian (E d) := by
        rw [hjoint, Measure.prod_apply hT]
    _ ≤ ∫⁻ _y, ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 4)) ∂stdGaussian (E d) :=
        lintegral_mono fun y => pl_inner_tail_slice hd hu y
    _ = ENNReal.ofReal (2 * Real.exp (-(d * u ^ 2) / 4)) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- The level used in `offDiag_tendsto`, for which `d u² = 12 log d`. -/
def pl_level (d : ℕ) : ℝ := √(12 * Real.log d / d)

/-- `d²` pairs, each failing with probability at most `2 d⁻³`. -/
theorem pl_pairs_bound {d : ℕ} (hd : 0 < d) :
    gaussCols d (⋃ p : Fin d × Fin d, {x : Cols d | p.1 ≠ p.2 ∧
        pl_level d ≤ |⟪x p.1, x p.2⟫| / d ∧ ‖x p.1‖ ^ 2 ≤ 2 * d})
      ≤ ENNReal.ofReal (2 / d) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hu : 0 ≤ pl_level d := Real.sqrt_nonneg _
  have husq : pl_level d ^ 2 = 12 * Real.log d / d :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hlog) hd'.le)
  have hcancel : (d : ℝ) * (12 * Real.log d / d) = 12 * Real.log d := by
    have hd0 : (d : ℝ) ≠ 0 := hd'.ne'
    field_simp
  have hexp : Real.exp (-(d * pl_level d ^ 2) / 4) = ((d : ℝ) ^ 3)⁻¹ := by
    have h1 : -(d * pl_level d ^ 2) / 4
        = -(Real.log d + Real.log d + Real.log d) := by
      rw [husq, hcancel]
      ring
    rw [h1, Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log hd']
    congr 1
    ring
  have hp : ∀ p : Fin d × Fin d, gaussCols d {x : Cols d | p.1 ≠ p.2 ∧
        pl_level d ≤ |⟪x p.1, x p.2⟫| / d ∧ ‖x p.1‖ ^ 2 ≤ 2 * d}
      ≤ ENNReal.ofReal (2 * ((d : ℝ) ^ 3)⁻¹) := by
    intro p
    by_cases hne : p.1 = p.2
    · have h0 : {x : Cols d | p.1 ≠ p.2 ∧
          pl_level d ≤ |⟪x p.1, x p.2⟫| / d ∧ ‖x p.1‖ ^ 2 ≤ 2 * d} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx.1 hne
      rw [h0, measure_empty]
      simp
    · have h := inner_tail hd hne hu
      rw [hexp] at h
      exact (measure_mono fun x hx => hx.2).trans h
  calc gaussCols d (⋃ p : Fin d × Fin d, {x : Cols d | p.1 ≠ p.2 ∧
        pl_level d ≤ |⟪x p.1, x p.2⟫| / d ∧ ‖x p.1‖ ^ 2 ≤ 2 * d})
      ≤ ∑ p : Fin d × Fin d, gaussCols d {x : Cols d | p.1 ≠ p.2 ∧
        pl_level d ≤ |⟪x p.1, x p.2⟫| / d ∧ ‖x p.1‖ ^ 2 ≤ 2 * d} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin d × Fin d, ENNReal.ofReal (2 * ((d : ℝ) ^ 3)⁻¹) :=
        Finset.sum_le_sum fun p _ => hp p
    _ = ENNReal.ofReal (2 / d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast (d * d),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg (d * d)), Nat.cast_mul]
        congr 1
        have hd0 : (d : ℝ) ≠ 0 := hd'.ne'
        field_simp

/-- If no diagonal entry is off by `1`, a large off-diagonal entry lies in the pair event. -/
theorem pl_offDiag_subset {d : ℕ} (hd : 0 < d) :
    {x : Cols d | ∃ a b, a ≠ b ∧ 12 * Real.log d / d < (⟪x a, x b⟫ / d) ^ 2}
      ⊆ {x : Cols d | ∃ j, 1 ≤ |‖x j‖ ^ 2 / d - 1|}
        ∪ ⋃ p : Fin d × Fin d, {x : Cols d | p.1 ≠ p.2 ∧
          pl_level d ≤ |⟪x p.1, x p.2⟫| / d ∧ ‖x p.1‖ ^ 2 ≤ 2 * d} := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rintro x ⟨a, b, hab, hlt⟩
  by_cases h : ∃ j, 1 ≤ |‖x j‖ ^ 2 / d - 1|
  · exact Or.inl h
  · refine Or.inr ?_
    have h1 : |‖x a‖ ^ 2 / d - 1| < 1 := not_le.mp fun hh => h ⟨a, hh⟩
    have h2 : ‖x a‖ ^ 2 / d < 2 := by linarith [(abs_lt.mp h1).2]
    have h3 : ‖x a‖ ^ 2 < 2 * d := (div_lt_iff₀ hd').mp h2
    have h4 : pl_level d ≤ |⟪x a, x b⟫| / d := by
      have h5 : pl_level d ≤ √((⟪x a, x b⟫ / d) ^ 2) := Real.sqrt_le_sqrt hlt.le
      rwa [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hd'] at h5
    exact Set.mem_iUnion.mpr ⟨(a, b), hab, h4, h3.le⟩

/-- `max_{a≠b} U_ab² = O(log d / d)` in probability. The union bound gives failure probability at
most `2/d + 2 d exp(-d/8)`. -/
theorem offDiag_tendsto :
    Tendsto (fun d : ℕ => gaussCols d
      {x | ∃ a b, a ≠ b ∧ 12 * Real.log d / d < (⟪x a, x b⟫ / d) ^ 2}) atTop (𝓝 0) := by
  have h2 := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  rw [ENNReal.ofReal_zero] at h2
  have hlim := (diag_tendsto (u := 1) one_pos).add h2
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun d => by simp) ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (measure_mono (pl_offDiag_subset hd)).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (pl_pairs_bound hd)))

end

end B301
