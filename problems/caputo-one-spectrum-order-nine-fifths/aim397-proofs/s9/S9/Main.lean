import AIM397.Assembly
import S9.Compare

/-! # Section 9: Proposition 9.1

`Sec1Series` and `Sec5` imply `Sec9`.  AIM397 is NOT CERTIFIED. -/

open MeasureTheory Set Filter Topology

namespace AIM397.S9

open AIM397.NonrealZero AIM397.Assembly

/-- The norm of `X` controls the supremum on `[0,1]`. -/
lemma toFun_le {δ : ℝ} (hδ : δ < 1 / 2) : ∃ C : ℝ, 0 < C ∧ ∀ x : X, ∀ t ∈ Icc (0 : ℝ) 1,
    |toFun δ x t| ≤ C * ‖x‖ := by
  set W := (memLp_weight hδ).toLp with hW
  refine ⟨1 + ‖W‖, by positivity, fun x t ht => ?_⟩
  have hi := integrable_weight hδ (Lp.memLp x.2)
  have h1 : |∫ s in (0 : ℝ)..t, s ^ (-δ) * x.2 s| ≤ ‖W‖ * ‖x.2‖ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    have e : ∫ s in Ioo (0 : ℝ) 1, |s ^ (-δ) * x.2 s| = inner ℝ W |x.2| := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_weight hδ).coeFn_toLp, Lp.coeFn_abs x.2,
        ae_restrict_mem measurableSet_Ioo] with s h1 h2 hs
      rw [h1, h2, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      simp [mul_comm]
    calc _ ≤ ∫ s in Ioo (0 : ℝ) t, |s ^ (-δ) * x.2 s| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioo (0 : ℝ) 1, |s ^ (-δ) * x.2 s| :=
          setIntegral_mono_set hi.abs (Eventually.of_forall fun _ => abs_nonneg _)
            (Ioo_subset_Ioo_right ht.2).eventuallyLE
      _ = inner ℝ W |x.2| := e
      _ ≤ ‖W‖ * ‖|x.2|‖ := real_inner_le_norm _ _
      _ = _ := by rw [norm_abs_eq_norm]
  have h2 : |x.1| ≤ ‖x‖ := norm_fst_le x
  have h3 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
  calc |toFun δ x t| ≤ |x.1| + |∫ s in (0 : ℝ)..t, s ^ (-δ) * x.2 s| := abs_add_le _ _
    _ ≤ ‖x‖ + ‖W‖ * ‖x‖ := add_le_add h2 (h1.trans (by gcongr))
    _ = _ := by ring

/-- **Proposition 9.1**, from the series of Lemma 1.1 and Section 5. -/
theorem sec9 (h1 : Sec1Series) (h5 : Sec5) : Sec9 := by
  intro δ hδ
  obtain ⟨η, hη, hcmp⟩ := compare h1 h5
  obtain ⟨C, hC, hle⟩ := toFun_le hδ.2.1
  refine ⟨η / C, by positivity, fun x hx hΦ D hD => ?_⟩
  have hc := toFun_continuousOn hδ.2.1 x
  have hmean : |mean (toFun δ x)| < η := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
      (f := toFun δ x) (C := C * ‖x‖) (by simp) fun t ht => hle x t (Ioo_subset_Icc_self ht)
    have h' : |mean (toFun δ x)| ≤ C * ‖x‖ := by simpa [mean] using h
    rw [lt_div_iff₀ hC] at hx
    linarith
  obtain ⟨E, hE, -⟩ := AIM397.Foundations.theorem_A' (9 / 5) (by norm_num) (by norm_num) _ (Foundations.isPotential_of_continuousOn hc)
  rw [← hcmp _ hc hmean hΦ E D hE hD]
  exact hE

end AIM397.S9
