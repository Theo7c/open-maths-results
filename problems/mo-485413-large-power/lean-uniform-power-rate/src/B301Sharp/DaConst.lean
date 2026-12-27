/- PORT to Lean 4.34.1 of `B301Sharp/DaConst.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- The value of the Dixon-Anderson constant: `daConst k * Γ((k+1)/2) = √π^(k+1)`. -/
import B301Sharp.DixonAnderson
import B301Sharp.SquareLaw

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace B301Sharp

lemma lintegral_gamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r * t))) =
      ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have h2 : 0 < (1 / r) ^ a * Real.Gamma a :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos ha)
  have h3 : IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at h1
    exact h2.ne h1
  rw [← h1, ofReal_integral_eq_lintegral_ofReal h3]
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le

lemma inv_sqrt_pow {S : ℝ} (hS : 0 < S) (n : ℕ) : (√S)⁻¹ ^ n = (1 / S) ^ ((n : ℝ) / 2) := by
  rw [← Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    one_div]
  congr 1 <;> ring

/-- **Value of the constant.** -/
theorem daConst_mul (k : ℕ) :
    daConst k * ENNReal.ofReal (Real.Gamma (((k : ℝ) + 1) / 2)) =
      ENNReal.ofReal (√Real.pi ^ (k + 1)) := by
  set A : ℝ := ((k : ℝ) + 1) / 2 with hA
  have hA0 : 0 < A := by positivity
  have hG : 0 < Real.Gamma A := Real.Gamma_pos_of_pos hA0
  have hO : {z : Fin k → ℝ | ∀ i, 0 < z i} = Set.univ.pi fun _ => Ioi 0 := by
    ext z
    simp
  have hOm : MeasurableSet {z : Fin k → ℝ | ∀ i, 0 < z i} := by
    rw [hO]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  let H : (Fin k → ℝ) → ℝ → ℝ≥0∞ := fun z t =>
    ENNReal.ofReal (t ^ (A - 1) * Real.exp (-(1 * t))) *
      ∏ i, ENNReal.ofReal ((√(z i))⁻¹ * Real.exp (-(t * z i)))
  have hHm : Measurable (Function.uncurry H) := by
    refine Measurable.mul (by fun_prop) (Finset.measurable_fun_prod _ fun i _ => ?_)
    fun_prop
  -- write the power of `1 + Σ z` as a Gamma integral
  have h1 : ∀ z ∈ {z : Fin k → ℝ | ∀ i, 0 < z i},
      ENNReal.ofReal ((∏ i, (√(z i))⁻¹) * (√(1 + ∑ i, z i))⁻¹ ^ (k + 1)) *
        ENNReal.ofReal (Real.Gamma A) = ∫⁻ t in Ioi (0 : ℝ), H z t := by
    intro z hz
    have hS : 0 < 1 + ∑ i, z i :=
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hz i).le)
    have hP : 0 ≤ ∏ i, (√(z i))⁻¹ := Finset.prod_nonneg fun i _ => by positivity
    have h2 : ((k + 1 : ℕ) : ℝ) / 2 = A := by
      rw [hA]
      push_cast
      ring
    rw [inv_sqrt_pow hS, h2, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      ENNReal.ofReal_mul hP, ← lintegral_gamma hA0 hS,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t ^ (A - 1) := Real.rpow_nonneg (le_of_lt ht) _
    change _ = ENNReal.ofReal _ * ∏ i, ENNReal.ofReal _
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity, ← ENNReal.ofReal_mul hP,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    have h3 : Real.exp (-((1 + ∑ i, z i) * t)) =
        Real.exp (-(1 * t)) * Real.exp (∑ i, -(t * z i)) := by
      rw [← Real.exp_add, Finset.sum_neg_distrib, ← Finset.mul_sum]
      congr 1
      ring
    rw [h3]
    ring
  -- for fixed `t` the integral over `z` is a product
  have h4 : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ z in {z : Fin k → ℝ | ∀ i, 0 < z i}, H z t =
      ENNReal.ofReal (√Real.pi ^ k) *
        ENNReal.ofReal (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * t))) := by
    intro t ht
    have ht0 : 0 < t := ht
    have h5 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((√s)⁻¹ * Real.exp (-(t * s))) =
        ENNReal.ofReal ((√t)⁻¹ * √Real.pi) := by
      have h6 := lintegral_gamma (a := 1 / 2) (by norm_num) ht0
      rw [Real.Gamma_one_half_eq, one_div t, ← Real.sqrt_eq_rpow, Real.sqrt_inv] at h6
      rw [← h6]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have h7 : (√s)⁻¹ = s ^ ((1 / 2 : ℝ) - 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hs)]
        norm_num
      simp only [h7]
    change ∫⁻ z : Fin k → ℝ in _, _ * ∏ i, ENNReal.ofReal ((√(z i))⁻¹ * Real.exp (-(t * z i))) = _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hO, volume_pi, Measure.restrict_pi_pi,
      lintegral_pi_prod _ (f := fun _ s => ENNReal.ofReal ((√s)⁻¹ * Real.exp (-(t * s))))
        (fun _ => by fun_prop)]
    simp only [h5]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h8 : t ^ (A - 1) * (√t)⁻¹ ^ k = t ^ ((1 / 2 : ℝ) - 1) := by
      rw [inv_sqrt_pow ht0, one_div, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le,
        ← Real.rpow_add ht0]
      congr 1
      rw [hA]
      ring
    rw [mul_pow, ← h8]
    ring
  rw [daConst, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, setLIntegral_congr_fun hOm h1,
    lintegral_lintegral_swap hHm.aemeasurable, setLIntegral_congr_fun measurableSet_Ioi h4,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gamma (by norm_num) one_pos,
    Real.Gamma_one_half_eq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [one_div_one, Real.one_rpow, one_mul, pow_succ]

theorem daConst_pos (k : ℕ) : daConst k ≠ 0 := by
  intro h
  have h1 := daConst_mul k
  rw [h, zero_mul] at h1
  exact (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < √Real.pi ^ (k + 1))).ne h1

theorem daConst_ne_top (k : ℕ) : daConst k ≠ ⊤ := by
  intro h
  have h1 := daConst_mul k
  have h2 : ENNReal.ofReal (Real.Gamma (((k : ℝ) + 1) / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.Gamma_pos_of_pos (by positivity))).ne'
  rw [h, ENNReal.top_mul h2] at h1
  exact ENNReal.ofReal_ne_top h1.symm

end B301Sharp

#print axioms B301Sharp.daConst_mul
#print axioms B301Sharp.daConst_ne_top
