/- Bridge E1. A measurable set that every line through one fixed point meets in a null set is
null; hence the zero set of a nonzero polynomial in finitely many real variables is null, also
for the registry's `law`. -/
import B301.ProbLaw

open MeasureTheory Set Filter Topology
open OMA.S_mo_485413_large_power B301

namespace B301Angle

/-- Lines through ONE point suffice. -/
theorem null_of_lines {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {S : Set V} (hS : MeasurableSet S) (p : V)
    (h : ∀ u : V, volume {t : ℝ | p + t • u ∈ S} = 0) : μ S = 0 := by
  set ν : Measure ℝ := volume.restrict (Ioo 1 2) with hν
  set T : Set (ℝ × V) := {q | p + q.1 • q.2 ∈ S} with hT
  have hcont : Continuous fun q : ℝ × V => p + q.1 • q.2 := by fun_prop
  have hTm : MeasurableSet T := hcont.measurable hS
  have h0 : (ν.prod μ) T = 0 := by
    rw [Measure.prod_apply_symm hTm]
    refine (lintegral_congr fun u => ?_).trans lintegral_zero
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (h u).le) zero_le
  have h1 := Measure.measure_ae_null_of_prod_null h0
  have : (ae ν).NeBot := by
    rw [ae_neBot, hν, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    norm_num
  obtain ⟨t, ht, htm⟩ := (h1.and (ae_restrict_mem (μ := volume) measurableSet_Ioo)).exists
  have ht0 : t ≠ 0 := (zero_lt_one.trans htm.1).ne'
  have h2 : μ ((t • ·) ⁻¹' ((p + ·) ⁻¹' S)) = 0 := ht
  rw [Measure.addHaar_preimage_smul μ ht0, measure_preimage_add, mul_eq_zero] at h2
  refine h2.resolve_left ?_
  rw [ENNReal.ofReal_eq_zero, not_le]
  positivity

/-- A function that is polynomial on every line through a point where it is nonzero has a null
zero set. -/
theorem null_of_poly_lines {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {g : V → ℝ} (hg : Measurable g) (p : V) (hp : g p ≠ 0)
    (h : ∀ u : V, ∃ P : Polynomial ℝ, ∀ t : ℝ, g (p + t • u) = P.eval t) :
    μ {x | g x = 0} = 0 := by
  refine null_of_lines μ (hg (measurableSet_singleton 0)) p fun u => ?_
  obtain ⟨P, hP⟩ := h u
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply hp
    have := hP 0
    simpa using this
  refine Set.Finite.measure_zero ?_ _
  refine (P.roots.toFinset.finite_toSet).subset fun t ht => ?_
  have ht' : g (p + t • u) = 0 := ht
  rw [hP t] at ht'
  simp [hP0, ht']

lemma eval_line {ι : Type*} (f : MvPolynomial ι ℝ) (a b : ι → ℝ) (t : ℝ) :
    (MvPolynomial.aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) f
      : Polynomial ℝ).eval t = MvPolynomial.eval (fun i => a i + t * b i) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, Polynomial.eval_mul, hf, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]

/-- **E1.** The zero set of a nonzero real polynomial in finitely many variables is null. -/
theorem mvPolynomial_zeros_null {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℝ) (hf : f ≠ 0) :
    volume {x : ι → ℝ | MvPolynomial.eval x f = 0} = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : ι → ℝ, MvPolynomial.eval p f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  exact null_of_poly_lines volume (MvPolynomial.continuous_eval f).measurable p hp
    fun u => ⟨_, fun t => (eval_line f p u t).symm⟩

theorem gaussCols_ac (d : ℕ) : gaussCols d ≪ (volume : Measure (Cols d)) :=
  pi_absolutelyContinuous _ _ (stdGaussian_ac_volume d) d

/-- Null sets of the registry law, tested on unnormalised columns. -/
theorem law_null_of_cols {d : ℕ} (hd : 0 < d) (e : UnitSphere d) {T : Set (Fin d → UnitSphere d)}
    (hT : MeasurableSet T)
    (h : volume {x : Cols d | (∀ j, x j ≠ 0) ∧ (fun j => dir e (x j)) ∈ T} = 0) :
    law d T = 0 := by
  have hm : Measurable fun (x : Cols d) (j : Fin d) => dir e (x j) :=
    measurable_pi_lambda _ fun j => (measurable_dir e).comp (measurable_pi_apply j)
  rw [law_eq_map_gaussCols e, Measure.map_apply hm hT]
  have h1 := gaussCols_ac d h
  refine measure_mono_null_ae ?_ h1
  filter_upwards [gaussCols_ne_zero hd] with x hx hxT
  exact ⟨hx, hxT⟩

/-- **E1 for the registry law.** If membership of the directions in `T` forces a nonzero
polynomial in the entries of the unnormalised columns to vanish, then `T` is null. -/
theorem law_null_of_mvPolynomial {d : ℕ} (hd : 0 < d) (e : UnitSphere d)
    {T : Set (Fin d → UnitSphere d)} (hT : MeasurableSet T)
    (f : MvPolynomial (Fin d × Fin d) ℝ) (hf : f ≠ 0)
    (h : ∀ x : Cols d, (∀ j, x j ≠ 0) → (fun j => dir e (x j)) ∈ T →
      MvPolynomial.eval (fun q => x q.1 q.2) f = 0) : law d T = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : Fin d × Fin d → ℝ, MvPolynomial.eval p f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  have hc : Continuous fun x : Cols d => MvPolynomial.eval (fun q : Fin d × Fin d => x q.1 q.2) f :=
    (MvPolynomial.continuous_eval f).comp
      (continuous_pi fun q => pl_continuous_entry q.2 q.1)
  have h0 := null_of_poly_lines (volume : Measure (Cols d)) hc.measurable
    (fun i => WithLp.toLp 2 fun j => p (i, j)) (by simpa using hp)
    fun u => ⟨_, fun t => by
      rw [eval_line f (fun q => p q) (fun q => u q.1 q.2) t]
      simp⟩
  exact law_null_of_cols hd e hT (measure_mono_null (fun x hx => h x hx.1 hx.2) h0)

end B301Angle

#print axioms B301Angle.mvPolynomial_zeros_null
#print axioms B301Angle.law_null_of_mvPolynomial
