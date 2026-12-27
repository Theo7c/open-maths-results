/- PORT to Lean 4.34.1 of the part of `B301/ProbLaw.lean` (public package `lean-sharp-rate`, commit
3dbe196; AI-assisted, Apache-2.0) that `../../lean-m3/port/B301/ProbLaw.lean` leaves out: normalised
Gaussian columns have the registry law. Statements
unchanged; three proof terms changed because Mathlib changed. -/
import OMAStatements.S_mo_485413_large_power
import B301.ProbLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301

noncomputable section

open OMA.S_mo_485413_large_power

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
    inferInstance
  exact eq_normalised _ _ (radialMass d) fun s hs => map_dir_apply e hs

/-- **(a)** The registry law is the pushforward of independent Gaussian columns. -/
theorem law_eq_map_gaussCols {d : ℕ} (e : UnitSphere d) :
    law d = (gaussCols d).map (fun x j => dir e (x j)) := by
  haveI : ∀ _ : Fin d, SigmaFinite ((stdGaussian (E d)).map (dir e)) := fun _ => by
    haveI : IsProbabilityMeasure ((stdGaussian (E d)).map (dir e)) :=
      inferInstance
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
  · exact Measurable.of_eval fun j => (measurable_dir e).comp (measurable_pi_apply j)

end

end B301
