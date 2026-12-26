/- Bridge E3. On `N_d` the angle of the dominant pair has an absolutely continuous law; hence
its Fourier coefficients along the integers tend to 0. No hypothesis on `d`. -/
import B301Angle.Slices
import B301Angle.Line
import B301Angle.Domin

open MeasureTheory Set Filter Topology Polynomial Matrix
open OMA.S_mo_485413_large_power B301

namespace B301Angle

/-- Eigenvalues other than 0 are roots of the reduced pencil of the unnormalised columns. -/
lemma redDet_of_root {m : ℕ} (e : UnitSphere (m + 1)) {x : Cols (m + 1)} (hx : ∀ j, x j ≠ 0)
    {z : ℂ} (hz : (cpoly fun j => dir e (x j)).IsRoot z) (hz0 : z ≠ 0) :
    redDet (toC (gr fun i k => x i k)) z = 0 := by
  have h1 : z ∈ spectrum ℂ (cx (matA fun j => dir e (x j))) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    have : (cx (matA fun j => dir e (x j))).charpoly = cpoly fun j => dir e (x j) :=
      Matrix.charpoly_map _ _
    rw [this]
    exact hz
  rw [mem_spectrum_matA_iff _ _ _ (fin_hasDirections e hx)] at h1
  have h2 := Matrix.exists_mulVec_eq_zero_iff.1 h1
  have hd : (((m + 1 : ℕ) : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))
  have h3 : (z - 1) • cx (low (wish fun i j => x i j)) + cx (wish fun i j => x i j) =
      (((m + 1 : ℕ) : ℂ))⁻¹ • pen (toC (gr fun i k => x i k)) z := by
    ext i j
    have hw : wish (fun i j => x i j) i j =
        ((m + 1 : ℕ) : ℝ)⁻¹ * gr (fun i k => x i k) i j := rfl
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cx_apply, det_low_apply, hw,
      pen, Matrix.of_apply, toC, Matrix.map_apply, Complex.coe_algebraMap]
    split_ifs <;> push_cast <;> ring
  rw [h3, Matrix.det_smul, det_pen] at h2
  exact ((mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hd))).resolve_left hz0)

lemma two_le_of_mem {d : ℕ} {v : Fin d → UnitSphere d} (h : v ∈ NonrealSet d) : 2 ≤ d := by
  by_contra hd
  have hs := domRoot_spec h
  set z := domRoot v
  have hne : z ≠ (starRingEnd ℂ) z := by
    intro h1
    have h2 := congrArg Complex.im h1
    rw [Complex.conj_im] at h2
    linarith [hs.1]
  have hdeg : (cpoly v).natDegree = d := by
    rw [cpoly, (Matrix.charpoly_monic (matA v)).natDegree_map, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hconj : (cpoly v).eval ((starRingEnd ℂ) z) = 0 :=
    ((mult_one_iff v _).1 (mult_conj v z hs.2.1)).1
  refine cpoly_ne_zero v (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    {z, (starRingEnd ℂ) z} ?_ ?_)
  · intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hs.isRoot
    · rw [Finset.mem_singleton.1 hi]
      exact hconj
  · rw [Finset.card_pair hne, hdeg]
    omega

/-- **E3.** The law of the angle `θ` on `N_d` is absolutely continuous. -/
theorem angle_ac (d : ℕ) :
    ((law d).restrict (NonrealSet d)).map domAngle ≪ (volume : Measure ℝ) := by
  refine Measure.AbsolutelyContinuous.mk fun Z hZm hZ => ?_
  have hTm : MeasurableSet ((domAngle : (Fin d → UnitSphere d) → ℝ) ⁻¹' Z) :=
    measurable_domAngle d hZm
  rw [Measure.map_apply (measurable_domAngle d) hZm, Measure.restrict_apply hTm]
  by_cases hd : 2 ≤ d
  swap
  · have : (domAngle : (Fin d → UnitSphere d) → ℝ) ⁻¹' Z ∩ NonrealSet d = ∅ :=
      eq_empty_of_forall_notMem fun v hv => hd (two_le_of_mem hv.2)
    rw [this, measure_empty]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : m ≠ 0 := by omega
  have : Nontrivial (E (m + 1)) := inferInstance
  obtain ⟨e₀, he₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E (m + 1)))).mpr zero_le_one
  let e : UnitSphere (m + 1) := ⟨e₀, he₀⟩
  have hTm' := hTm.inter (measurableSet_nonrealSet (m + 1))
  refine law_null_of_cols (Nat.succ_pos m) e hTm' ?_
  obtain ⟨b, -, hsup, hlast, f, hf, hfr⟩ := exists_base m
  have hdirm : Measurable fun (x : Cols (m + 1)) (j : Fin (m + 1)) => dir e (x j) :=
    measurable_pi_lambda _ fun j => (measurable_dir e).comp (measurable_pi_apply j)
  have hnz : MeasurableSet {x : Cols (m + 1) | ∀ j, x j ≠ 0} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j =>
      ((measurable_pi_apply j) (measurableSet_singleton 0)).compl
  refine null_of_lines (volume : Measure (Cols (m + 1))) (hnz.inter (hdirm hTm'))
    (fun i => WithLp.toLp 2 (b i)) fun u => ?_
  refine measure_mono_null ?_ (line_null hm (redDet_zero_ne _ hsup hlast) hf hfr
    (fun i k => u i k) (Z := Z ∩ Ioo 0 Real.pi) (measure_mono_null inter_subset_left hZ)
    inter_subset_right)
  rintro t ⟨hx, hθ, hN⟩
  have hs := domRoot_spec hN
  let v : Fin (m + 1) → UnitSphere (m + 1) := fun j =>
    dir e (((fun i => WithLp.toLp 2 (b i)) + t • u : Cols (m + 1)) j)
  refine ⟨domAngle v, ⟨hθ, domAngle_mem hN⟩, ‖domRoot v‖, ?_⟩
  rw [domAngle, Complex.norm_mul_exp_arg_mul_I]
  have h1 := redDet_of_root e hx hs.isRoot (fun h0 => by
    have := hs.1
    rw [h0] at this
    simp at this)
  exact h1

/-- Riemann–Lebesgue for a finite absolutely continuous measure on `ℝ`, along the integers. -/
lemma fourier_tendsto_zero (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν ≪ volume) :
    Tendsto (fun s : ℕ => ∫ x, Complex.exp (((s : ℝ) * x : ℝ) * Complex.I) ∂ν) atTop (𝓝 0) := by
  have h := Real.tendsto_integral_exp_smul_cocompact
    (fun x : ℝ => (((ν.rnDeriv volume x).toReal : ℝ) : ℂ))
  have hw : Tendsto (fun s : ℕ => -(s : ℝ) / (2 * Real.pi)) atTop (cocompact ℝ) := by
    refine Tendsto.mono_right ?_ atBot_le_cocompact
    exact (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const
      (by positivity)
  refine (h.comp hw).congr fun s => ?_
  rw [← integral_rnDeriv_smul hν]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2 : 2 * Real.pi * -(x * (-(s : ℝ) / (2 * Real.pi))) = s * x := by field_simp
  simp only [Circle.smul_def, Real.fourierChar_apply, h2, smul_eq_mul, Complex.real_smul]
  ring

/-- **The form E4 needs.** `∫_{N_d} e^{isθ} → 0` along the integers `s`. -/
theorem angle_fourier (d : ℕ) :
    Tendsto (fun s : ℕ => ∫ v in NonrealSet d,
      Complex.exp (((s : ℝ) * domAngle v : ℝ) * Complex.I) ∂law d) atTop (𝓝 0) := by
  have : IsFiniteMeasure (((law d).restrict (NonrealSet d)).map domAngle) :=
    Measure.isFiniteMeasure_map _ _
  refine (fourier_tendsto_zero _ (angle_ac d)).congr fun s => ?_
  rw [integral_map (measurable_domAngle d).aemeasurable]
  exact (Continuous.aestronglyMeasurable (by fun_prop))

end B301Angle

#print axioms B301Angle.measurableSet_nonrealSet
#print axioms B301Angle.measurable_domAngle
#print axioms B301Angle.angle_ac
#print axioms B301Angle.angle_fourier
