import S78.Ell
import S78.Fred

/-!
# The operator `A₀` of (6.1), as a norm-convergent integral of rank-one operators

`A₀ x = (N_A(1)/N_B(1)) x(1) · 1 + ∫_0^1 s^{δ-3/2} (x(1-s) - x(1)) (0, lam ℓ s) ds`.
The integral converges in operator norm, so `A₀` is a norm limit of finite rank operators, and
`T_B A₀ x = T_A J x`.
-/

open MeasureTheory Set Filter Topology

namespace AIM397.S78

open AIM397.Assembly
open AIM397.NonrealZero (alpha c d b N_B)

variable {δ : ℝ}

/-- The rank-one integrand. -/
noncomputable def rankOne (h : δ < 1 / 2) (l : Lp ℂ 2 (volume : Measure ℝ)) (s : ℝ) : X →L[ℝ] X :=
  s ^ (δ - 3 / 2) • (ev h (1 - s) - ev h 1).smulRight ((0, lam l s) : X)

lemma rankOne_integrable (h0 : 0 < δ) (h : δ < 1 / 2) (l : Lp ℂ 2 (volume : Measure ℝ)) :
    IntegrableOn (rankOne h l) (Ioo 0 1) := by
  have hc : ContinuousOn (rankOne h l) (Ioo 0 1) := by
    refine ContinuousOn.smul (fun s hs =>
      (Real.continuousAt_rpow_const _ _ (Or.inl hs.1.ne')).continuousWithinAt) ?_
    have c1 : ContinuousOn (fun s => ev h (1 - s) - ev h 1) (Ioo 0 1) :=
      ((continuousOn_ev h).comp (by fun_prop : ContinuousOn (fun s : ℝ => 1 - s) (Ioo 0 1))
        (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)).sub continuousOn_const
    have c2 : ContinuousOn (fun s => ((0, lam l s) : X)) (Ioo 0 1) :=
      continuousOn_const.prodMk ((continuousOn_lam l).mono fun s hs => hs.1)
    exact isBoundedBilinearMap_smulRight.continuous.comp_continuousOn (c1.prodMk c2)
  refine Integrable.mono' (g := fun s => (1 - 2 * δ)⁻¹ ^ (1 / 2 : ℝ) * ‖l‖ * s ^ (δ - 1))
    (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)).const_mul _)
    (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have e1 : ‖((0, lam l s) : X)‖ ≤ ‖l‖ := by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact norm_lam_le l s
  have e2 := norm_ev_one_sub h0 h (Ioo_subset_Icc_self hs)
  have e3 : s ^ (δ - 1) = s ^ (δ - 3 / 2) * s ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hs.1]; congr 1; ring
  have hp : 0 ≤ s ^ (δ - 3 / 2) := Real.rpow_nonneg hs.1.le _
  rw [rankOne, norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg hp, e3]
  calc _ ≤ s ^ (δ - 3 / 2) * (((1 - 2 * δ)⁻¹ ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) * ‖l‖) := by
        gcongr
        exact (norm_nonneg _).trans e2
    _ = _ := by ring

/-- The operator of (6.1). -/
noncomputable def Azero (h : δ < 1 / 2) (l : Lp ℂ 2 (volume : Measure ℝ)) : X →L[ℝ] X :=
  (symR a 0 / symR b 0) • (ev h 1).smulRight ((1, 0) : X) + ∫ s in Ioo (0 : ℝ) 1, rankOne h l s

theorem approx_Azero (h0 : 0 < δ) (h : δ < 1 / 2) (l : Lp ℂ 2 (volume : Measure ℝ)) :
    Approx (Azero h l) := by
  have hP : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  refine Submodule.add_mem _ (Submodule.le_topologicalClosure _
    (Submodule.smul_mem _ _ (smulRight_mem _ _))) ?_
  exact (finRank X X).topologicalClosure.convex.integral_mem
    (Submodule.isClosed_topologicalClosure _)
    (.of_forall fun s => Submodule.le_topologicalClosure _
      (Submodule.smul_mem _ _ (smulRight_mem _ _))) (rankOne_integrable h0 h l)

lemma TB_zero (f : ℝ → ℝ) : TB f 0 = f 0 * symR b 0 := by
  rw [TB, symR, ← integral_const_mul]
  simp

lemma TA_J_zero (f : ℝ → ℝ) : TA (J f) 0 = f 1 * symR a 0 := by
  rw [TA, symR, ← integral_const_mul]
  simp [J]

/-- `T_B A₀ = T_A J` on `[0,1]`. -/
theorem T_Azero (h1 : Sec1Kernels) (h3 : Sec3) (hδ : Admissible δ)
    (hm : MemLp (fun ξ => (line δ ξ - 1) * Kl δ ξ) 2) {T : X →L[ℝ] X} (hT : RepTB δ T) (x : X)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ev hδ.2.1 v (T (Azero hδ.2.1 (ell hm) x)) = TA (J (toFun δ x)) v := by
  have h := hδ.2.1
  obtain ⟨⟨ha, hb, -, -⟩, -, -, -, -, h13⟩ := id h1
  have hb0 : symR b 0 ≠ 0 := by
    obtain ⟨-, -, h3, h4⟩ := h13 (((0 : ℕ) : ℝ) + 1) (by norm_num)
    rw [N_A, sym_eq, Complex.ofReal_re] at h3 h4
    rw [N_B, sym_eq, Complex.ofReal_re] at h4
    exact (h3.trans h4).ne'
  have hI := rankOne_integrable hδ.1 h (ell hm)
  have eA : Azero h (ell hm) x = (symR a 0 / symR b 0 * toFun δ x 1) • ((1, 0) : X) +
      ∫ s in Ioo (0 : ℝ) 1, rankOne h (ell hm) s x := by
    rw [Azero, ContinuousLinearMap.add_apply, ContinuousLinearMap.integral_apply hI,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      ev_apply h (by simp), smul_smul]
  have hIx : IntegrableOn (fun s => rankOne h (ell hm) s x) (Ioo 0 1) :=
    hI.apply_continuousLinearMap x
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · rw [ev_apply h hv, hT _ hv, TB_zero, TA_J_zero, ← ev_apply h hv, eA, map_add]
    have e1 : ev h 0 (∫ s in Ioo (0 : ℝ) 1, rankOne h (ell hm) s x) = 0 := by
      rw [← ContinuousLinearMap.integral_comp_comm _ hIx]
      refine (integral_congr_ae (.of_forall fun s => ?_)).trans (integral_zero _ _)
      beta_reduce
      rw [ev_apply h hv]
      simp [toFun, rankOne]
    rw [e1, ev_apply h hv]
    simp only [toFun, intervalIntegral.integral_same, add_zero, Prod.smul_mk, smul_eq_mul, mul_one]
    field_simp
  · have hv' : v ∈ Ioc (0 : ℝ) 1 := ⟨hv0, hv.2⟩
    set p := toFun δ x with hp
    -- the constant part
    have e1 : ev h v (T ((1, 0) : X)) = symR b 0 := by
      rw [ev_apply h hv, hT _ hv]
      have : EqOn (toFun δ ((1, 0) : X)) (fun t => t ^ 0) (Icc 0 1) := fun t ht => by
        rw [← ev_apply h ht]; simp [ev]
      rw [TB_congr this hv, TB_pow, pow_zero, mul_one]
    -- the integrand
    let g : ℝ → ℝ := fun s => s⁻¹ * (p (1 - s) - p 1) * ap (v / s - 1)
    have e2 : ∀ s ∈ Ioo (0 : ℝ) 1, ev h v (T (rankOne h (ell hm) s x)) = g s := by
      intro s hs
      have e3 : ev h v (T ((0, lam (ell hm) s) : X)) = s ^ (1 / 2 - δ) * ap (v / s - 1) := by
        rw [ev_apply h hv, hT _ hv, TB_lam h1 h3 hδ hm hs.1 hv']
      have e4 : s ^ (δ - 3 / 2) * s ^ (1 / 2 - δ) = s⁻¹ := by
        rw [← Real.rpow_add hs.1, ← Real.rpow_neg_one]; congr 1; ring
      rw [rankOne, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        map_smul, map_smul, map_smul, map_smul, e3, ContinuousLinearMap.sub_apply,
        ev_apply h ⟨by linarith [hs.2], by linarith [hs.1]⟩, ev_apply h (by simp), smul_eq_mul,
        smul_eq_mul]
      simp only [g]
      rw [← e4]; ring
    have hg1 : IntegrableOn g (Ioo 0 1) :=
      IntegrableOn.congr_fun (((ev h v).comp T).integrable_comp hIx) e2 measurableSet_Ioo
    have hgv : IntegrableOn g (Ioo 0 v) := hg1.mono_set (Ioo_subset_Ioo_right hv.2)
    have e5 : ev h v (T (∫ s in Ioo (0 : ℝ) 1, rankOne h (ell hm) s x)) = ∫ s in Ioo 0 v, g s := by
      have := ContinuousLinearMap.integral_comp_comm ((ev h v).comp T) hIx
      simp only [ContinuousLinearMap.comp_apply] at this
      rw [← this, setIntegral_congr_fun measurableSet_Ioo e2]
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (Ioo_subset_Ioo_right hv.2) fun s hs => ?_)
      have hs0 : 0 < s := hs.1.1
      have : v ≤ s := by by_contra! hh; exact hs.2 ⟨hs0, hh⟩
      simp only [g]
      rw [ap_of_nonpos (by rw [sub_nonpos]; exact (div_le_one hs0).2 this), mul_zero]
    have e6 : ∀ r ∈ Ioi (0 : ℝ), (v / (1 + r) ^ 2) • g (v / (1 + r)) =
        (J p (v / (1 + r)) - p 1) * (a r / (1 + r)) := by
      intro r (hr : 0 < r)
      have hr1 : 1 + r ≠ 0 := by positivity
      have : v / (v / (1 + r)) - 1 = r := by field_simp; ring
      simp only [g, J]
      rw [this, ap_of_pos hr, smul_eq_mul]
      field_simp
    have hg2 := (integrableOn_dil hv0 g).1 hgv
    have hg3 : IntegrableOn (fun r => (J p (v / (1 + r)) - p 1) * (a r / (1 + r))) (Ioi 0) :=
      hg2.congr_fun e6 measurableSet_Ioi
    have hc : IntegrableOn (fun r => p 1 * (a r / (1 + r) ^ (0 + 1))) (Ioi 0) :=
      (symR_integrable ha 0).const_mul _
    rw [eA, map_add, map_add, e5, integral_dil hv0, setIntegral_congr_fun measurableSet_Ioi e6,
      map_smul, map_smul, e1, TA]
    have e7 : ∫ r in Ioi (0 : ℝ), J p (v / (1 + r)) * (a r / (1 + r)) =
        (∫ r in Ioi (0 : ℝ), p 1 * (a r / (1 + r) ^ (0 + 1))) +
          ∫ r in Ioi (0 : ℝ), (J p (v / (1 + r)) - p 1) * (a r / (1 + r)) := by
      rw [← integral_add hc hg3]
      refine integral_congr_ae (.of_forall fun r => ?_)
      beta_reduce
      rw [zero_add, pow_one]; ring
    rw [e7, integral_const_mul]
    congr 1
    change symR a 0 / symR b 0 * p 1 * symR b 0 = p 1 * symR a 0
    field_simp

end AIM397.S78
