/-
The step of (E2) valid for every `k`: rotate the columns by a random sign direction. The price
per step is the absolute factor 12 instead of a union over `d` columns.
-/
import Mathlib
import Signs
import Rotation
import Greedy

set_option autoImplicit false

namespace B301

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

variable {d n : ℕ}

/-- `|∑ u_i x_i|² ≤ σ|u|²` on some subspace of dimension at least `l + r`. -/
def Slow (σ : ℝ) (r l n : ℕ) : Set (Fin n → Fin d → ℝ) :=
  {x | ∃ E : Submodule ℝ (Eu n), l + r ≤ Module.finrank ℝ E ∧
    ∀ u ∈ E, (∑ i, u i • x i) ⬝ᵥ (∑ i, u i • x i) ≤ σ * ‖u‖ ^ 2}

/-- The reflection exchanging `e_0` and the normalised sign vector. -/
noncomputable def signRot (s : Fin (n + 1) → Bool) : Eu (n + 1) ≃ₗᵢ[ℝ] Eu (n + 1) :=
  (ℝ ∙ (EuclideanSpace.single 0 1 - (√(n + 1 : ℝ))⁻¹ • sv s))ᗮ.reflection

lemma signRot_single (s : Fin (n + 1) → Bool) :
    signRot s (EuclideanSpace.single 0 1) = (√(n + 1 : ℝ))⁻¹ • sv s := by
  refine Submodule.reflection_sub ?_
  have h : ‖sv s‖ = √(n + 1 : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg (sv s)), sv_norm]; push_cast; rfl
  have h0 : √(n + 1 : ℝ) ≠ 0 := by positivity
  rw [norm_smul, h, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀ h0]
  simp

lemma signRot_self (s : Fin (n + 1) → Bool) (u : Eu (n + 1)) : signRot s (signRot s u) = u :=
  Submodule.reflection_reflection _ u

/-- After rotating by `s`: the first column is near the span of the others, which are again
slow. `M` is any set containing `Slow σ r l n`. -/
def StepSet (ρ : ℝ) (M : Set (Fin n → Fin d → ℝ)) (s : Fin (n + 1) → Bool) :
    Set (Fin (n + 1) → Fin d → ℝ) :=
  {x | Near ρ (rotCols (signRot s) x 0) (fun i => rotCols (signRot s) x ((0 : Fin (n + 1)).succAbove i))
    ∧ (fun i => rotCols (signRot s) x ((0 : Fin (n + 1)).succAbove i)) ∈ M}

lemma step_of_sign {σ ρ N : ℝ} {r l : ℕ} (hσ : 0 ≤ σ) (hρ : σ * (2 * N / (r + 1)) < ρ)
    (hN : (n : ℝ) + 1 ≤ N) (x : Fin (n + 1) → Fin d → ℝ) (E : Submodule ℝ (Eu (n + 1)))
    (hdim : l + 1 + r ≤ Module.finrank ℝ E)
    (hE : ∀ u ∈ E, (∑ i, u i • x i) ⬝ᵥ (∑ i, u i • x i) ≤ σ * ‖u‖ ^ 2) (s : Fin (n + 1) → Bool)
    (hs : ∃ u ∈ E, ⟪u, sv s⟫ = ‖u‖ ^ 2 ∧ (Module.finrank ℝ E : ℝ) / 2 ≤ ‖u‖ ^ 2) :
    x ∈ StepSet ρ (Slow σ r l n) s := by
  obtain ⟨u, hu, hu1, hu2⟩ := hs
  set R := signRot s
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hZ : ((r : ℝ) + 1) / 2 ≤ ‖u‖ ^ 2 := by
    have : ((r : ℝ) + 1) ≤ Module.finrank ℝ E := by exact_mod_cast (by omega)
    linarith
  set Z := ‖u‖ ^ 2
  have hZ0 : 0 < Z := by linarith
  have hN0 : 0 ≤ N := hn.le.trans hN
  constructor
  · set w := R u
    have hw : ∑ i, w i • rotCols R x i = ∑ i, u i • x i := by
      rw [rotCols_comb, signRot_self]
    have hw0 : w 0 = (√(n + 1 : ℝ))⁻¹ * Z := by
      have : w 0 = ⟪EuclideanSpace.single 0 (1 : ℝ), w⟫ := by
        simp [EuclideanSpace.inner_single_left]
      rw [this, ← R.inner_map_map, signRot_self, signRot_single, real_inner_smul_left,
        real_inner_comm, hu1]
    have hw1 : 0 < w 0 := by rw [hw0]; positivity
    refine ⟨fun i => -((w 0)⁻¹ * w ((0 : Fin (n + 1)).succAbove i)), ?_⟩
    have e : rotCols R x 0 - ∑ i, -((w 0)⁻¹ * w ((0 : Fin (n + 1)).succAbove i))
        • rotCols R x ((0 : Fin (n + 1)).succAbove i) = (w 0)⁻¹ • ∑ i, u i • x i := by
      rw [← hw, Fin.sum_univ_succAbove _ 0, smul_add, smul_smul, inv_mul_cancel₀ hw1.ne', one_smul,
        Finset.smul_sum]
      simp only [neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add, smul_smul]
    rw [e, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have e2 : (w 0)⁻¹ * (w 0)⁻¹ = (n + 1) / Z ^ 2 := by
      rw [hw0, ← sq, inv_pow, mul_pow, inv_pow, Real.sq_sqrt hn.le]
      field_simp
    rw [e2]
    calc _ ≤ ((n : ℝ) + 1) / Z ^ 2 * (σ * Z) := by gcongr; exact hE u hu
      _ = σ * ((n + 1) / Z) := by field_simp
      _ ≤ σ * (N / ((r + 1) / 2)) := by gcongr
      _ = σ * (2 * N / (r + 1)) := by field_simp
      _ < ρ := hρ
  · let E1 : Submodule ℝ (Eu (n + 1)) := E.map (R.toLinearEquiv : Eu (n + 1) →ₗ[ℝ] Eu (n + 1))
    have h1 : Module.finrank ℝ E1 = Module.finrank ℝ E := LinearEquiv.finrank_map_eq _ E
    refine ⟨E1.comap (insertZero 0), ?_, fun v hv => ?_⟩
    · have := finrank_comap_insertZero 0 E1
      omega
    · obtain ⟨u', hu', he⟩ := hv
      have he' : R u' = insertZero 0 v := he
      have h2 : ∑ i, v i • rotCols R x ((0 : Fin (n + 1)).succAbove i) = ∑ i, u' i • x i := by
        have h3 := rotCols_comb R x (insertZero 0 v)
        rw [← he', signRot_self, he', Fin.sum_univ_succAbove _ 0] at h3
        simpa [insertZero] using h3
      rw [h2, ← insertZero_norm 0 v, ← he', R.norm_map]
      exact hE u' hu'

/-- **Cascade bound with absolute constants.** -/
theorem slow_prob {σ ρ L : ℝ} {r : ℕ} (hσ : 0 ≤ σ) (hL : 0 ≤ L)
    (hρ : σ * (2 * d / (r + 1)) < ρ) : ∀ l n q : ℕ, n + q = d →
    (Measure.pi fun _ : Fin n => gv d) (Slow σ r l n)
      ≤ ex (l * (Real.log 12 + (Real.exp (2 * L) - 1) / 2 * ρ) - L * l * q - L * l * (l + 1) / 2)
  | 0, n, q, _ => by simpa [ex_zero] using prob_le_one
  | l + 1, 0, q, _ => by
    refine (measure_mono_null (fun x hx => ?_) measure_empty).le.trans zero_le
    obtain ⟨E, h, _⟩ := hx
    have : Module.finrank ℝ E ≤ 0 := by simpa using Submodule.finrank_le E
    omega
  | l + 1, n + 1, q, h => by
    classical
    have ih := slow_prob hσ hL hρ l n (q + 1) (by omega)
    set θ := (Real.exp (2 * L) - 1) / 2
    set μ : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ => gv d
    set ν : Measure (Fin (n + 1) → Fin d → ℝ) := Measure.pi fun _ => gv d
    set M := toMeasurable μ (Slow σ r l n)
    have hM : MeasurableSet M := measurableSet_toMeasurable _ _
    have hMμ : μ M = μ (Slow σ r l n) := measure_toMeasurable _
    set b : ℝ≥0∞ := ex (θ * ρ - L * (q + 1 : ℕ)) * μ M
    have hstep : ∀ s, MeasurableSet (StepSet ρ M s) ∧ ν (StepSet ρ M s) ≤ b := by
      intro s
      set A : Set ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) := {p | Near ρ p.1 p.2 ∧ p.2 ∈ M}
      have hA : MeasurableSet A := (isOpen_near ρ).measurableSet.inter (measurable_snd hM)
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gv d) 0).comp
        (rot_law (d := d) (signRot s))
      have e := hmp.measure_preimage hA.nullMeasurableSet
      refine ⟨hmp.measurable hA, ?_⟩
      calc ν (StepSet ρ M s) = ((gv d).prod μ) A := e
        _ = ∫⁻ y, gv d ((fun z => (z, y)) ⁻¹' A) ∂μ := Measure.prod_apply_symm hA
        _ ≤ ∫⁻ y, M.indicator (fun _ => ex (θ * ρ - L * (q + 1 : ℕ))) y ∂μ := by
            refine lintegral_mono fun y => ?_
            by_cases hy : y ∈ M
            · rw [Set.indicator_of_mem hy]
              refine (measure_mono fun z hz => ?_).trans
                (near_prob_gen y (m := q + 1) (by omega) ρ hL)
              exact hz.1
            · rw [Set.indicator_of_notMem hy]
              refine (measure_mono_null (fun z hz => ?_) measure_empty).le
              exact hy hz.2
        _ = b := lintegral_indicator_const hM _
    -- average over the sign vectors
    set c : ℝ≥0∞ := ENNReal.ofReal (12 / 2 ^ (n + 1))
    let F : (Fin (n + 1) → Fin d → ℝ) → ℝ≥0∞ := fun x =>
      ∑ s : Fin (n + 1) → Bool, (StepSet ρ M s).indicator (fun _ => c) x
    have hFm : Measurable F :=
      Finset.measurable_sum _ fun s _ => measurable_const.indicator (hstep s).1
    have hsub : Slow σ r (l + 1) (n + 1) ⊆ {x : Fin (n + 1) → Fin d → ℝ | 1 ≤ F x} := by
      rintro x ⟨E, hdim, hE⟩
      have hN : (n : ℝ) + 1 ≤ d := by exact_mod_cast (by omega : n + 1 ≤ d)
      have hc := many_good_signs E (by omega)
      set G := Finset.univ.filter fun s : Fin (n + 1) → Bool =>
        ∃ u ∈ E, ⟪u, sv s⟫ = ‖u‖ ^ 2 ∧ (Module.finrank ℝ E : ℝ) / 2 ≤ ‖u‖ ^ 2
      have hc' : (2 : ℝ) ^ (n + 1) ≤ 12 * G.card := by convert hc
      change (1 : ℝ≥0∞) ≤ F x
      calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (G.card * (12 / 2 ^ (n + 1))) := by
            rw [ENNReal.one_le_ofReal, mul_div_assoc', le_div_iff₀ (by positivity)]
            linarith
        _ = ∑ _s ∈ G, c := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast]
        _ = ∑ s ∈ G, (StepSet ρ M s).indicator (fun _ => c) x := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have h1 := step_of_sign hσ hρ hN x E hdim hE s (Finset.mem_filter.1 hs).2
            have h2 : x ∈ StepSet ρ M s := ⟨h1.1, subset_toMeasurable _ _ h1.2⟩
            rw [Set.indicator_of_mem h2]
        _ ≤ F x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hF : ∫⁻ x, F x ∂ν ≤ 12 * b := by
      simp only [F]
      rw [lintegral_finsetSum _ fun s _ => measurable_const.indicator (hstep s).1]
      calc _ ≤ ∑ _s : Fin (n + 1) → Bool, c * b := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [lintegral_indicator_const (hstep s).1]
            gcongr
            exact (hstep s).2
        _ = (ENNReal.ofReal (2 ^ (n + 1)) * c) * b := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
            congr 2
            rw [ENNReal.ofReal_pow (by norm_num)]
            simp
        _ = 12 * b := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity)]
            simp
    calc ν (Slow σ r (l + 1) (n + 1)) ≤ ν {x | 1 ≤ F x} := measure_mono hsub
      _ ≤ ∫⁻ x, F x ∂ν := by simpa using mul_meas_ge_le_lintegral hFm 1
      _ ≤ 12 * b := hF
      _ ≤ ex (Real.log 12) * (ex (θ * ρ - L * (q + 1 : ℕ))
            * ex (l * (Real.log 12 + θ * ρ) - L * l * (q + 1 : ℕ) - L * l * (l + 1) / 2)) := by
          have : (12 : ℝ≥0∞) = ex (Real.log 12) := by
            rw [ex, Real.exp_log (by norm_num)]; simp
          rw [← this]
          simp only [b, hMμ]
          gcongr
      _ = _ := by
          rw [← ex_add, ← ex_add]; congr 1; push_cast; ring

end B301

#print axioms B301.slow_prob
