import S56.Joint

/-!
# AIM 397, Lemma 5.1(3): the density `D_{n,S}` of the image measures
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly
open NonrealZero (alpha c d b N_B)

variable {n : ℕ} {S : Finset (Fin (n + 1))}

/-- `∏_{h=1}^n p(x_h)`. -/
def gfun (p : ℝ → ℝ) (l : Fin (n + 1) → ℝ) : ℝ := ∏ h : Fin n, p (tail l h)

/-- `v = Σ_{i∈S} l_i (1 + r_i)`. -/
noncomputable def Vfun (S : Finset (Fin (n + 1)))
    (x : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : ℝ := ∑ i ∈ S, x.1 i * (1 + x.2 i)

lemma measurable_Vfun : Measurable (Vfun S) := by unfold Vfun; fun_prop

lemma measurable_gfun {p : ℝ → ℝ} (hp : Continuous p) : Measurable (gfun (n := n) p) := by
  unfold gfun
  exact Finset.measurable_prod _ fun h _ => hp.measurable.comp (measurable_sum _)

lemma gfun_bound {p : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |p t| ≤ M) (l : Fin (n + 1) → ℝ) :
    |gfun p l| ≤ M ^ n := by
  rw [gfun, Finset.abs_prod]
  exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans (by simp)

/-- The integrand of `D_{n,S}(v)`. -/
noncomputable def Kfun (p : ℝ → ℝ) (S : Finset (Fin (n + 1)))
    (z : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ) : ℝ :=
  z.2 ^ (S.card - 1) * (1 - z.2 * Lam S z.1.1 z.1.2.2) ^ (Sᶜ.card - 1) *
    gfun p (cutLen S z.1.1 z.1.2.1 z.1.2.2 z.2)

lemma Dens_eq (p : ℝ → ℝ) (S : Finset (Fin (n + 1))) (v : ℝ) :
    Dens p n S v = c ^ S.card * ∫ z, Kfun p S (z, v) ∂zeta S := by
  unfold Dens Kfun gfun
  simp only [mul_assoc]
  rw [integral_const_mul]

lemma measurable_Lam : Measurable fun z :
    ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ =>
      Lam S z.1.1 z.1.2.2 := by unfold Lam; fun_prop

lemma measurable_cutLen : Measurable fun z :
    ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ =>
      cutLen S z.1.1 z.1.2.1 z.1.2.2 z.2 := by
  have hL := measurable_Lam (S := S)
  refine measurable_pi_lambda _ fun i => ?_
  unfold cutLen
  split_ifs <;> fun_prop

lemma measurable_Kfun {p : ℝ → ℝ} (hp : Continuous p) : Measurable (Kfun (n := n) p S) := by
  have hL := measurable_Lam (S := S)
  have h2 := (measurable_gfun (n := n) hp).comp (measurable_cutLen (S := S))
  unfold Kfun
  exact ((measurable_snd.pow_const _).mul ((measurable_const.sub
    (measurable_snd.mul hL)).pow_const _)).mul h2

lemma Kfun_bound {p : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |p t| ≤ M)
    {z : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ}
    (hz : Good S z.1.1 z.1.2.1 z.1.2.2) (hv : z.2 ∈ Icc (0 : ℝ) 1) : |Kfun p S z| ≤ M ^ n := by
  have h1 := hz.one_sub hv
  rw [Kfun, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hv.1 _),
    abs_of_nonneg (pow_nonneg h1.1 _)]
  calc _ ≤ 1 * 1 * M ^ n := by
        gcongr
        · exact pow_nonneg h1.1 _
        · exact pow_le_one₀ hv.1 hv.2
        · exact pow_le_one₀ h1.1 h1.2
        · exact gfun_bound hM _
    _ = _ := by ring

/-- Almost everywhere on the product the point is good. -/
lemma Ker.good_prod (h : Ker) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (μ : Measure ℝ) [SFinite μ] :
    ∀ᵐ z ∂(zeta S).prod μ, Good S z.1.1 z.1.2.1 z.1.2.2 := by
  have := h.finCut S
  exact (Measure.quasiMeasurePreserving_fst (μ := zeta S) (ν := μ)).ae (h.good hS hS')

lemma Ker.integrable_Kfun (h : Ker) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) {p : ℝ → ℝ}
    (hp : Continuous p) {M : ℝ} (hM : ∀ t, |p t| ≤ M) :
    Integrable (Kfun p S) ((zeta S).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have := h.finCut S
  refine (integrable_const (M ^ n)).mono' (measurable_Kfun hp).aestronglyMeasurable ?_
  filter_upwards [h.good_prod hS hS' (volume.restrict (Ioo (0 : ℝ) 1)),
    (Measure.quasiMeasurePreserving_snd (μ := zeta S)
      (ν := volume.restrict (Ioo (0 : ℝ) 1))).ae (ae_restrict_mem measurableSet_Ioo)] with z hz hv
  exact Kfun_bound hM hz (Ioo_subset_Icc_self hv)

lemma Ker.integrable_Dens (h : Ker) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) {p : ℝ → ℝ}
    (hp : Continuous p) {M : ℝ} (hM : ∀ t, |p t| ≤ M) :
    IntegrableOn (Dens p n S) (Ioo 0 1) := by
  have := h.finCut S
  have := ((h.integrable_Kfun hS hS' hp hM).integral_prod_right).const_mul (c ^ S.card)
  refine this.congr (.of_forall fun v => ?_)
  rw [Dens_eq]

/-- On `[0,1)` the image of `c^k g dl ⊗ ∏ a_i dr_i` under `V` has density `D_{n,S}`. -/
theorem Ker.density (h : Ker) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) {p : ℝ → ℝ}
    (hp : Continuous p) {M : ℝ} (hM : ∀ t, |p t| ≤ M) {s : Set ℝ} (hs : MeasurableSet s)
    (hs1 : s ⊆ Ico 0 1) :
    c ^ S.card * ∫ x, s.indicator (fun _ => (1 : ℝ)) (Vfun S x) * gfun p x.1
        ∂(simplex Finset.univ).prod (ray S) = ∫ v in s, Dens p n S v := by
  have := h.finCut S
  have hF : Measurable fun x : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      s.indicator (fun _ => (1 : ℝ)) (Vfun S x) * gfun p x.1 :=
    ((measurable_const.indicator hs).comp measurable_Vfun).mul
      ((measurable_gfun hp).comp measurable_fst)
  rw [h.joint hS hS', integral_map (measurable_psi S).aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_jacz S) (by simp)]
  set t := s ∩ Ioo (0 : ℝ) 1 with ht
  have htm : MeasurableSet t := hs.inter measurableSet_Ioo
  have key : ∀ᵐ z ∂(zeta S).prod (volume.restrict (Ioi (0 : ℝ))),
      (ENNReal.ofReal (jac1 S (wgt z.1.2.2) z.1.1 z.2)).toReal •
        (s.indicator (fun _ => (1 : ℝ)) (Vfun S (psi S z)) * gfun p (psi S z).1) =
      t.indicator (fun v => Kfun p S (z.1, v)) z.2 := by
    filter_upwards [h.good_prod hS hS' (volume.restrict (Ioi (0 : ℝ))),
      (Measure.quasiMeasurePreserving_snd (μ := zeta S)
        (ν := volume.restrict (Ioi (0 : ℝ)))).ae (ae_restrict_mem measurableSet_Ioi)] with z hz hv
    have hv : 0 < z.2 := hv
    have e1 : (psi S z).1 = cutLen S z.1.1 z.1.2.1 z.1.2.2 z.2 := hz.splitPt_eq z.2
    have e2 : Vfun S (psi S z) = z.2 := by
      rw [Vfun, e1]
      have : ∑ i ∈ S, z.2 * z.1.1 i = z.2 := by rw [← Finset.mul_sum, hz.θS, mul_one]
      refine Eq.trans ?_ this
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hz.r0 i hi
      have e : (psi S z).2 i = z.1.2.2 i := rfl
      rw [e, cutLen, if_pos hi]
      field_simp
    rw [e1, e2]
    by_cases hvs : z.2 ∈ s
    · have h1 : z.2 < 1 := (hs1 hvs).2
      have hvt : z.2 ∈ t := ⟨hvs, hv, h1⟩
      rw [indicator_of_mem hvs, indicator_of_mem hvt, one_mul, jac1, hz.lam_eq]
      have h2 : z.2 * Lam S z.1.1 z.1.2.2 < 1 := by
        nlinarith [hz.Lam_le, hz.Lam_nonneg]
      have h3 := (hz.one_sub ⟨hv.le, h1.le⟩).1
      rw [if_pos h2, ENNReal.toReal_ofReal (by positivity)]
      rfl
    · rw [indicator_of_notMem hvs, indicator_of_notMem fun h => hvs h.1, zero_mul, smul_zero]
  rw [integral_congr_ae key]
  have hint : Integrable (fun z : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ
      => t.indicator (fun v => Kfun p S (z.1, v)) z.2)
      ((zeta S).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have e : (fun z : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ
      => t.indicator (fun v => Kfun p S (z.1, v)) z.2) = (univ ×ˢ t).indicator (Kfun p S) := by
      ext z; by_cases hz : z.2 ∈ t <;> simp [indicator, hz]
    rw [e, integrable_indicator_iff (MeasurableSet.univ.prod htm), IntegrableOn,
      ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict htm]
    refine (h.integrable_Kfun hS hS' hp hM).mono_measure ?_
    exact Measure.prod_mono le_rfl
      (Measure.restrict_mono (fun v hv => hv.1.2) le_rfl)
  rw [integral_prod_symm _ hint, ← integral_const_mul]
  have e3 : ∀ v : ℝ, c ^ S.card * ∫ z, t.indicator (fun v => Kfun p S (z, v)) v ∂zeta S =
      t.indicator (Dens p n S) v := by
    intro v
    by_cases hv : v ∈ t
    · simp only [indicator_of_mem hv, Dens_eq]
    · simp only [indicator_of_notMem hv, integral_zero, mul_zero]
  simp only [e3]
  rw [setIntegral_indicator htm, inter_eq_right.2 fun v hv => hv.2.1]
  refine setIntegral_congr_set ?_
  have hn : ∀ᵐ v : ℝ, v ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hn] with v hv
  refine propext ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_ne (hs1 h).1 hv.symm, (hs1 h).2⟩⟩

end AIM397.S56
