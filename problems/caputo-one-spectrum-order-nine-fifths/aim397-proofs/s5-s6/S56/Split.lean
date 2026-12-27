import S56.Polar

/-!
# AIM 397, Lemma 5.1(3): the splitting as an equality of measures, and `∫_Σ ∏ p(x_h) = m^n/n!`
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly

variable {N : ℕ}

/-- `Λ` for general weights. -/
noncomputable def lam (S : Finset (Fin N)) (w θ : Fin N → ℝ) : ℝ := ∑ i ∈ S, w i * θ i

/-- The Jacobian. -/
noncomputable def jac (S S' : Finset (Fin N)) (w θ : Fin N → ℝ) (v : ℝ) : ℝ :=
  if v * lam S w θ < 1 then
    (∏ i ∈ S, w i) * (v ^ (S.card - 1) * (1 - v * lam S w θ) ^ (S'.card - 1)) else 0

lemma measurable_lam (S : Finset (Fin N)) :
    Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => lam S z.1 z.2 := by
  unfold lam; fun_prop

lemma measurable_jac (S S' : Finset (Fin N)) :
    Measurable fun z : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ => jac S S' z.1.1 z.1.2 z.2 := by
  have h1 : Measurable fun z : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ => z.2 * lam S z.1.1 z.1.2 := by
    unfold lam; fun_prop
  unfold jac
  refine Measurable.ite (measurableSet_lt h1 measurable_const) ?_ measurable_const
  exact (by fun_prop : Measurable fun z : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ =>
    ∏ i ∈ S, z.1.1 i).mul ((measurable_snd.pow_const _).mul ((measurable_const.sub h1).pow_const _))

lemma measurable_splitPt (S : Finset (Fin N)) :
    Measurable fun z : (((Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ)) × ℝ =>
      splitPt S z.1.1.1 z.1.1.2 z.1.2 z.2 := by
  unfold splitPt
  exact (measurable_piecewise S).comp (Measurable.prodMk (by fun_prop) (by fun_prop))

theorem lintegral_simplex_split' {S S' : Finset (Fin N)} (hS : S.Nonempty) (hS' : S'.Nonempty)
    (h : Disjoint S S') {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    {G : (Fin N → ℝ) → ENNReal} (hG : Measurable G) :
    ∫⁻ x, G x ∂simplex (S ∪ S') = ∫⁻ θ, ∫⁻ φ, (∫⁻ v in Ioi (0 : ℝ),
      ENNReal.ofReal (jac S S' w θ v) * G (splitPt S w θ φ v)) ∂simplex S' ∂simplex S := by
  rw [lintegral_simplex_split hS hS' h hw hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun φ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  by_cases hv : v * ∑ i ∈ S, w i * θ i < 1
  · rw [indicator_of_mem (show v ∈ {v | v * ∑ i ∈ S, w i * θ i < 1} from hv), jac,
      if_pos (show v * lam S w θ < 1 from hv)]
    change _ = ENNReal.ofReal (_ * (v ^ _ * (1 - v * ∑ i ∈ S, w i * θ i) ^ _)) * _
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (hw i).le), mul_assoc]
  · rw [indicator_of_notMem (show v ∉ {v | v * ∑ i ∈ S, w i * θ i < 1} from hv), jac,
      if_neg (show ¬ v * lam S w θ < 1 from hv)]
    simp

/-- Bochner form for fixed weights. -/
theorem integral_simplex_split {S S' : Finset (Fin N)} (hS : S.Nonempty) (hS' : S'.Nonempty)
    (h : Disjoint S S') {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    {G : (Fin N → ℝ) → ℝ} (hG : Measurable G) :
    ∫ x, G x ∂simplex (S ∪ S') =
      ∫ z : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ, max (jac S S' w z.1.1 z.2) 0 *
        G (splitPt S w z.1.1 z.1.2 z.2)
        ∂(((simplex S).prod (simplex S')).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hj : Measurable fun z : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ =>
      ENNReal.ofReal (jac S S' w z.1.1 z.2) :=
    ((measurable_jac S S').comp (by fun_prop :
      Measurable fun z : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ => ((w, z.1.1), z.2))).ennreal_ofReal
  have hp : Measurable fun z : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ =>
      splitPt S w z.1.1 z.1.2 z.2 := (measurable_splitPt S).comp (by fun_prop :
    Measurable fun z : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ => (((w, z.1.1), z.1.2), z.2))
  have e : simplex (S ∪ S') = ((((simplex S).prod (simplex S')).prod
      (volume.restrict (Ioi (0 : ℝ)))).withDensity
        fun z => ENNReal.ofReal (jac S S' w z.1.1 z.2)).map
          fun z => splitPt S w z.1.1 z.1.2 z.2 := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hFp : Measurable fun z : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ =>
      F (splitPt S w z.1.1 z.1.2 z.2) := hF.comp hp
    rw [lintegral_map hF hp, lintegral_withDensity_eq_lintegral_mul _ hj hFp,
      lintegral_simplex_split' hS hS' h hw hF]
    have hm := hj.mul hFp
    rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
    rfl
  rw [e, integral_map hp.aemeasurable hG.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hj (by simp)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-- `∏_{h > i} p(T x_h)`, `x_h = Σ_{j ≥ h} l_j`. -/
noncomputable def chainProd (p : ℝ → ℝ) (i : Fin N) (T : ℝ) (l : Fin N → ℝ) : ℝ :=
  ∏ h ∈ Finset.Ioi i, p (T * ∑ j ∈ Finset.Ici h, l j)

lemma measurable_chainProd {p : ℝ → ℝ} (hp : Continuous p) (i : Fin N) (T : ℝ) :
    Measurable (chainProd p i T) := by
  unfold chainProd
  exact Finset.measurable_prod _ fun h _ =>
    hp.measurable.comp ((measurable_sum _).const_mul T)

lemma chainProd_bound {p : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |p t| ≤ M) (i : Fin N) (T : ℝ)
    (l : Fin N → ℝ) : |chainProd p i T l| ≤ M ^ (Finset.Ioi i).card := by
  rw [chainProd, Finset.abs_prod]
  exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans (by simp)

theorem chain {n : ℕ} {p : ℝ → ℝ} (hp : Continuous p) {M : ℝ} (hM : ∀ t, |p t| ≤ M)
    (i : Fin (n + 1)) (T : ℝ) :
    T ^ (Finset.Ioi i).card * ∫ l, chainProd p i T l ∂simplex (Finset.Ici i) =
      (∫ t in (0 : ℝ)..T, p t) ^ (Finset.Ioi i).card / (Finset.Ioi i).card.factorial := by
  induction i using Fin.reverseInduction generalizing T with
  | last =>
    have h1 : Finset.Ioi (Fin.last n) = ∅ := by ext j; simp [Fin.le_last]
    have h2 : Finset.Ici (Fin.last n) = {Fin.last n} := by
      ext j; simp [Fin.last_le_iff]
    simp [chainProd, h1, h2, simplex_singleton]
  | cast i ih =>
    have hIoi : Finset.Ioi i.castSucc = Finset.Ici i.succ := by
      ext j; simp [Fin.castSucc_lt_iff_succ_le]
    have hIci : Finset.Ici i.castSucc = {i.castSucc} ∪ Finset.Ici i.succ := by
      ext j; simp [← hIoi, le_iff_eq_or_lt, eq_comm]
    have hins : Finset.Ici i.succ = insert i.succ (Finset.Ioi i.succ) :=
      (Finset.Ioi_insert _).symm
    have hdis : Disjoint {i.castSucc} (Finset.Ici i.succ) := by simp [← hIoi]
    set m := (Finset.Ioi i.succ).card with hm
    have hcard : (Finset.Ici i.succ).card = m + 1 := by
      rw [hins, Finset.card_insert_of_notMem (by simp)]
    have hne : (Finset.Ici i.succ).Nonempty := ⟨i.succ, by simp⟩
    rw [hIoi, hcard, hIci, integral_simplex_split (Finset.singleton_nonempty _) hne hdis
      (w := fun _ => 1) (fun _ => one_pos) (measurable_chainProd hp _ T)]
    -- pointwise form of the integrand
    have key : ∀ᵐ z ∂((simplex {i.castSucc}).prod (simplex (Finset.Ici i.succ))).prod
        (volume.restrict (Ioi (0 : ℝ))),
        max (jac {i.castSucc} (Finset.Ici i.succ) (fun _ => 1) z.1.1 z.2) 0 *
          chainProd p i.castSucc T (splitPt {i.castSucc} (fun _ => 1) z.1.1 z.1.2 z.2) =
        (Ioo (0 : ℝ) 1).indicator (fun v => (1 - v) ^ m * p (T * (1 - v)) *
          chainProd p i.succ (T * (1 - v)) z.1.2) z.2 := by
      have a1 := (Measure.quasiMeasurePreserving_fst (μ := simplex {i.castSucc})
        (ν := simplex (Finset.Ici i.succ))).ae (simplex_ae (Finset.singleton_nonempty _))
      have a2 := (Measure.quasiMeasurePreserving_snd (μ := simplex {i.castSucc})
        (ν := simplex (Finset.Ici i.succ))).ae (simplex_ae hne)
      have a3 := (Measure.quasiMeasurePreserving_fst (μ := (simplex {i.castSucc}).prod
        (simplex (Finset.Ici i.succ))) (ν := volume.restrict (Ioi (0 : ℝ)))).ae (a1.and a2)
      have a4 := (Measure.quasiMeasurePreserving_snd (μ := (simplex {i.castSucc}).prod
        (simplex (Finset.Ici i.succ))) (ν := volume.restrict (Ioi (0 : ℝ)))).ae
          (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [a3, a4] with z hz hv
      obtain ⟨⟨-, -, hθ⟩, ⟨-, -, hφ⟩⟩ := hz
      have hv : 0 < z.2 := hv
      have hL : lam {i.castSucc} (fun _ => (1 : ℝ)) z.1.1 = 1 := by simpa [lam] using hθ
      by_cases h1 : z.2 < 1
      · rw [indicator_of_mem (show z.2 ∈ Ioo (0 : ℝ) 1 from ⟨hv, h1⟩)]
        have h1' : 0 ≤ 1 - z.2 := by linarith
        simp only [jac, hL, mul_one, h1, if_true, Finset.card_singleton, Finset.prod_const_one,
          one_mul, hcard, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
        rw [max_eq_left (pow_nonneg h1' _), mul_assoc]
        congr 1
        have hs : ∀ h ∈ Finset.Ici i.succ, ∑ j ∈ Finset.Ici h,
            splitPt {i.castSucc} (fun _ => 1) z.1.1 z.1.2 z.2 j =
            (1 - z.2) * ∑ j ∈ Finset.Ici h, z.1.2 j := by
          intro h hh
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j ∉ ({i.castSucc} : Finset (Fin (n + 1))) := by
            have := (Finset.mem_Ici.1 hh).trans (Finset.mem_Ici.1 hj)
            have := Fin.castSucc_lt_iff_succ_le.2 this
            simp [this.ne']
          have hL' : ∑ i ∈ ({i.castSucc} : Finset (Fin (n + 1))), (1 : ℝ) * z.1.1 i = 1 := hL
          rw [splitPt, Finset.piecewise_eq_of_notMem _ _ _ hj', hL', mul_one]
        rw [chainProd, hIoi, Finset.prod_congr rfl fun h hh => by rw [hs h hh, ← mul_assoc], hins,
          Finset.prod_insert (by simp), hφ, mul_one]
        rfl
      · rw [indicator_of_notMem fun h => h1 h.2]
        simp [jac, hL, h1]
    rw [integral_congr_ae key]
    have hmeas : Measurable fun z : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ => (Ioo (0 : ℝ) 1).indicator
        (fun v => (1 - v) ^ m * p (T * (1 - v)) * chainProd p i.succ (T * (1 - v)) z.1.2) z.2 := by
      have : Measurable fun z : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ =>
          (1 - z.2) ^ m * p (T * (1 - z.2)) * chainProd p i.succ (T * (1 - z.2)) z.1.2 := by
        have hp' := hp.measurable
        unfold chainProd; fun_prop
      exact this.indicator (measurable_snd measurableSet_Ioo)
    have hint : Integrable (fun z : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ => (Ioo (0 : ℝ) 1).indicator
        (fun v => (1 - v) ^ m * p (T * (1 - v)) * chainProd p i.succ (T * (1 - v)) z.1.2) z.2)
        (((simplex {i.castSucc}).prod (simplex (Finset.Ici i.succ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hb : Integrable (fun z : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ =>
          (1 : ℝ) * (Ioo (0 : ℝ) 1).indicator (fun _ => M * M ^ m) z.2)
          (((simplex {i.castSucc}).prod (simplex (Finset.Ici i.succ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        refine (integrable_const (1 : ℝ)).mul_prod ?_
        rw [integrable_indicator_iff measurableSet_Ioo]
        refine integrableOn_const ?_
        exact ((Measure.restrict_apply_le _ _).trans_lt (by simp)).ne
      refine hb.mono' hmeas.aestronglyMeasurable (.of_forall fun z => ?_)
      rw [one_mul]
      by_cases hz : z.2 ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hz, indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |(1 - z.2) ^ m| ≤ 1 := by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩)
        have h2 := hM (T * (1 - z.2))
        have h3 := chainProd_bound hM i.succ (T * (1 - z.2)) z.1.2
        have hM0 : 0 ≤ M := (abs_nonneg _).trans h2
        calc _ ≤ 1 * M * M ^ m := by gcongr
          _ = _ := by ring
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, norm_zero]
    rw [integral_prod_symm _ hint]
    have hprob : (simplex ({i.castSucc} : Finset (Fin (n + 1)))).real univ = 1 := by
      rw [simplex_singleton]; simp
    have e1 : ∀ v : ℝ, ∫ x : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ), (Ioo (0 : ℝ) 1).indicator
        (fun v => (1 - v) ^ m * p (T * (1 - v)) * chainProd p i.succ (T * (1 - v)) x.2) v
          ∂(simplex {i.castSucc}).prod (simplex (Finset.Ici i.succ)) =
        (Ioo (0 : ℝ) 1).indicator (fun v => (1 - v) ^ m * p (T * (1 - v)) *
          ∫ l, chainProd p i.succ (T * (1 - v)) l ∂simplex (Finset.Ici i.succ)) v := by
      intro v
      by_cases hv : v ∈ Ioo (0 : ℝ) 1
      · simp only [indicator_of_mem hv]
        rw [integral_const_mul, integral_fun_snd (fun l => chainProd p i.succ (T * (1 - v)) l),
          hprob, one_smul]
      · simp only [indicator_of_notMem hv, integral_zero]
    simp only [e1]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 fun v hv => hv.1,
      ← integral_const_mul]
    set P : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, p t with hP
    have hPd : ∀ x, HasDerivAt P (p x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
        (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt
    have hPc : Continuous P := continuous_iff_continuousAt.2 fun x => (hPd x).continuousAt
    have e2 : ∀ v : ℝ, T ^ (m + 1) * ((1 - v) ^ m * p (T * (1 - v)) *
        ∫ l, chainProd p i.succ (T * (1 - v)) l ∂simplex (Finset.Ici i.succ)) =
        T * p (T * (1 - v)) * (P (T * (1 - v)) ^ m / m.factorial) := by
      intro v
      rw [hP, ← ih (T * (1 - v)), mul_pow]; ring
    simp only [e2]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun v => -(P (T * (1 - v)) ^ (m + 1) / (m + 1).factorial))
        (T * p (T * (1 - v)) * (P (T * (1 - v)) ^ m / m.factorial)) v := by
      intro v _
      have h1 : HasDerivAt (fun v : ℝ => T * (1 - v)) (T * (0 - 1)) v :=
        ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).const_mul T
      have h2 := ((((hPd _).comp v h1).pow (m + 1)).div_const ((m + 1).factorial : ℝ)).neg
      refine h2.congr_deriv ?_
      have : (m.factorial : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ]; push_cast
      simp only [Function.comp, Nat.add_sub_cancel]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [hP]

end AIM397.S56
