import AIM397.Assembly
import NonrealZero.Kernel

/-!
# AIM 397, Section 4: basic facts on the coordinate model of `X`

The behaviour of `p ∈ X` near `0`, and `T_B` on bounded functions.
-/

open MeasureTheory Set Filter Topology

namespace AIM397.BridgeS4

open AIM397.Assembly

open NonrealZero (alpha c d b N_B)

/-! ## Size near `0` -/

/-- `|p(t) - p(0)| ≤ C t^{1/2-δ}` for `p ∈ X`. -/
lemma toFun_sub_bound {δ : ℝ} (h1 : δ < 1 / 2) (x : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, |toFun δ x t - x.1| ≤ C * t ^ (1 / 2 - δ) := by
  have hg := Lp.memLp x.2
  have hg2 : IntegrableOn (fun s => ‖x.2 s‖ ^ (2 : ℝ)) (Ioo 0 1) := by
    have := hg.integrable_norm_rpow (by norm_num) (by norm_num)
    rwa [show (2 : ENNReal).toReal = 2 by norm_num] at this
  set N := ∫ s in Ioo (0 : ℝ) 1, ‖x.2 s‖ ^ (2 : ℝ) with hN
  have hN0 : 0 ≤ N := setIntegral_nonneg measurableSet_Ioo fun s _ => by positivity
  refine ⟨(1 / (1 - 2 * δ)) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ),
    mul_nonneg (Real.rpow_nonneg (by apply one_div_nonneg.2; linarith) _)
      (Real.rpow_nonneg hN0 _), fun t ht => ?_⟩
  have hsub : Ioo (0 : ℝ) t ⊆ Ioo 0 1 := Ioo_subset_Ioo_right ht.2
  have hμ : volume.restrict (Ioo (0 : ℝ) t) ≤ volume.restrict (Ioo (0 : ℝ) 1) :=
    Measure.restrict_mono hsub le_rfl
  have hE : (toFun δ x t - x.1) = ∫ s in Ioo (0 : ℝ) t, s ^ (-δ) * x.2 s := by
    rw [toFun, add_sub_cancel_left, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo]
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hH := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Ioo (0 : ℝ) t))
    (f := fun s : ℝ => s ^ (-δ)) (g := fun s => x.2 s) (p := 2) (q := 2)
    (Real.HolderConjugate.two_two) (by rw [h2]; exact (memLp_weight h1).mono_measure hμ)
    (by rw [h2]; exact hg.mono_measure hμ)
  have hw : ∫ s in Ioo (0 : ℝ) t, ‖s ^ (-δ)‖ ^ (2 : ℝ) = t ^ (1 - 2 * δ) / (1 - 2 * δ) := by
    have e : ∫ s in Ioo (0 : ℝ) t, ‖s ^ (-δ)‖ ^ (2 : ℝ) = ∫ s in Ioo (0 : ℝ) t, s ^ (-2 * δ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have := Real.rpow_nonneg hs.1.le (-δ)
      simp only [Real.norm_of_nonneg this]
      rw [← Real.rpow_mul hs.1.le]; congr 1; ring
    rw [e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith)]
    rw [show -2 * δ + 1 = 1 - 2 * δ by ring, sub_zero]
  have hle : ∫ s in Ioo (0 : ℝ) t, ‖x.2 s‖ ^ (2 : ℝ) ≤ N :=
    setIntegral_mono_set hg2 (.of_forall fun s => by positivity) hsub.eventuallyLE
  rw [hE, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  refine hH.trans ?_
  rw [hw, div_eq_mul_one_div, Real.mul_rpow (Real.rpow_nonneg ht.1 _)
    (by apply one_div_nonneg.2; linarith), ← Real.rpow_mul ht.1,
    show (1 - 2 * δ) * (1 / 2) = 1 / 2 - δ by ring]
  have h3 : (∫ s in Ioo (0 : ℝ) t, ‖x.2 s‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ N ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (integral_nonneg fun s => by positivity) hle (by norm_num)
  have h4 : 0 ≤ t ^ (1 / 2 - δ) := Real.rpow_nonneg ht.1 _
  have h5 : 0 ≤ (1 / (1 - 2 * δ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (by apply one_div_nonneg.2; linarith) _
  calc _ ≤ t ^ (1 / 2 - δ) * (1 / (1 - 2 * δ)) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by ring

/-! ## `T_B` on bounded functions -/

lemma b_div_integrable : IntegrableOn (fun r => b r / (1 + r)) (Ioi 0) := by
  refine Integrable.mono' NonrealZero.b_integrable ?_ ?_
  · refine (NonrealZero.b_integrable.1).mul (f := b) (g := fun r => (1 + r)⁻¹) ?_ |>.congr ?_
    · exact (Measurable.aestronglyMeasurable (by fun_prop))
    · exact .of_forall fun r => (div_eq_mul_inv _ _).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr : (0 : ℝ) < r := hr
    have := NonrealZero.b_nonneg hr.le
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self this (by linarith)

lemma TB_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun r => f (v / (1 + r)) * (b r / (1 + r))) (Ioi 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine b_div_integrable.bdd_mul (c := M) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine hf.comp ?_ fun r hr => quot_mem hv hr
    exact continuousOn_const.div (by fun_prop) fun r (hr : 0 < r) => by linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hM _ (quot_mem hv hr)

lemma TB_add {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : TB (fun t => f t + g t) v = TB f v + TB g v := by
  rw [TB, TB, TB, ← integral_add (TB_integrable hf hv) (TB_integrable hg hv)]
  simp only [add_mul]

lemma TB_const_mul (c : ℝ) (f : ℝ → ℝ) (v : ℝ) : TB (fun t => c * f t) v = c * TB f v := by
  rw [TB, TB, ← integral_const_mul]; simp only [mul_assoc]

end AIM397.BridgeS4
