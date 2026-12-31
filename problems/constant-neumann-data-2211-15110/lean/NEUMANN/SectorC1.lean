import NEUMANN.Bounds
import NEUMANN.Trial
import NEUMANN.AlgMin
/-! The sector in the `C¹` setting: `14.44 ≤ μ₂ < 14.5 ≤ m`, `κ₁ = μ₂`, `F(μ₂) < 8.3`. -/
open MeasureTheory Set
open scoped Real
namespace Neumann

/-- The abstract system of the sector. -/
noncomputable abbrev SS : Sys C1 := sys symm_S

lemma SS_even {z : C1} (h : SS.V z) : (∀ x, z.1 (Complex.conjLIE x) = z.1 x) ∧ ∫ x in S, z.1 x = 0 :=
  ⟨(sys_even symm_S z).1 h.1, by rw [← sysMe symm_S]; exact h.2⟩
lemma SS_A : SS.M SS.e SS.e = 16/27 := by rw [sysA, area_S]
lemma SS_P : SS.l SS.e = 86/27 := by rw [sysP, perim_S]

/-- `P²/(A c₁)`, `c₁ = 29/2`. -/
noncomputable def KK : ℝ := (86/27)^2/(16/27) / (29/2)

lemma SS_low (z : C1) (h : SS.V z) : -KK ≤ SS.Ph (29/2) z := by
  have := even_lower (cd z) (SS_even h).1 (SS_even h).2
  change 0 ≤ (86/27)^2/(16/27) + 29/2 * (SS.Ph (29/2) z) at this
  rw [KK]; norm_num at this ⊢; linarith

lemma SS_coer (z : C1) (h : SS.V z) : 29/2 * SS.M z z ≤ SS.D z z := by
  by_contra hc
  push Not at hc
  set a := SS.B (29/2) z z with ha
  have a0 : a < 0 := by rw [ha, Sys.B]; linarith
  have key : ∀ t : ℝ, -KK ≤ t^2 * a := fun t => by
    have h1 := SS_low _ (Sys.V_comb h Sys.V_zero t 0)
    have h2 := SS_low _ (Sys.V_comb h Sys.V_zero (-t) 0)
    rw [Sys.Ph_comb] at h1 h2
    linarith
  have hK : 0 < KK := by norm_num [KK]
  have := key (Real.sqrt ((KK + 1)/(-a)))
  rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith))] at this
  have e : (KK+1)/(-a) * a = -(KK+1) := by rw [div_neg, neg_mul, div_mul_cancel₀ _ a0.ne]
  linarith

lemma mass_pos_S {u : ℂ → ℝ} (hu : Continuous u) {z : ℂ} (hz : z ∈ S) (h : u z ≠ 0) : 0 < mass S u u := by
  refine (integral_nonneg fun z => mul_self_nonneg (u z)).lt_of_ne fun h0 => h ?_
  have hi : IntegrableOn (fun z => u z * u z) S := intOn S_bdd (hu.mul hu)
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun z => mul_self_nonneg (u z)) hi).1 h0.symm
  have h2 := Measure.eqOn_open_of_ae_eq h1 S_open (hu.mul hu).continuousOn continuousOn_const
  exact mul_self_eq_zero.1 (h2 hz)

lemma ue_pos : 0 < mass S ue ue := by
  refine mass_pos_S ue_cd.continuous S_ne ?_
  rw [ue_E, qe]; norm_num
lemma uo_pos : 0 < mass S uo uo := by
  have h := uo_lt
  have : 0 ≤ dir S uo uo := integral_nonneg fun z => real_inner_self_nonneg
  linarith
lemma uo_mean : ∫ z in S, uo z = 0 := by
  have h := vol_inv symm_S uo
  simp_rw [uo_odd] at h
  rw [integral_neg] at h; linarith

/-- For mean zero `C¹` functions the Rayleigh quotient is at least `361/25`. -/
lemma low_all {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (h0 : ∫ z in S, u z = 0) : 361/25 * mass S u u ≤ dir S u u := by
  obtain ⟨o, v, huv, ho, hv⟩ := SS.split ⟨u, hu⟩
  obtain ⟨c1, c2, -⟩ := SS.cross ho hv
  have c4 := (SS.cross ho SS.se).2.1
  have hm : SS.M (⟨u, hu⟩ : C1) SS.e = 0 := by rw [sysMe]; exact h0
  have hv0 : SS.M v SS.e = 0 := by rw [huv] at hm; simpa [c4] using hm
  have h1 : 361/25 * SS.M o o ≤ SS.D o o :=
    odd_lower (cd o) fun z => congrFun (congrArg Subtype.val ho) z
  have h2 := SS_coer v ⟨hv, hv0⟩
  have h3 := SS.M0 v
  change 361/25 * SS.M (⟨u, hu⟩ : C1) ⟨u, hu⟩ ≤ SS.D (⟨u, hu⟩ : C1) ⟨u, hu⟩
  rw [huv]
  simp only [map_add, LinearMap.add_apply, SS.Dc v o, SS.Mc v o, c1, c2]
  linarith

theorem mu_lo : 361/25 ≤ muTwo S := by
  refine le_csInf ⟨_, uo, uo_cd, uo_mean, uo_pos, rfl⟩ ?_
  rintro q ⟨u, hu, h0, hp, rfl⟩
  exact (le_div_iff₀ hp).2 (low_all hu h0)
theorem mu_hi : muTwo S < 29/2 := by
  refine lt_of_le_of_lt (csInf_le ⟨0, ?_⟩ ⟨uo, uo_cd, uo_mean, uo_pos, rfl⟩) ((div_lt_iff₀ uo_pos).2 uo_lt)
  rintro q ⟨u, -, -, hp, rfl⟩
  exact div_nonneg (integral_nonneg fun z => real_inner_self_nonneg) hp.le
theorem even_lo : 29/2 ≤ muEven S Complex.conjLIE := by
  refine le_csInf ⟨_, ue, ue_cd, ue_even, ue_mean, ue_pos, rfl⟩ ?_
  rintro q ⟨u, hu, hs, h0, hp, rfl⟩
  refine (le_div_iff₀ hp).2 (SS_coer ⟨u, hu⟩ ⟨(sys_even symm_S _).2 hs, ?_⟩)
  rw [sysMe]; exact h0

/-- `g(c) ≥ -P²/(A c₁)` for `c ≤ c₁`. -/
lemma SS_lowc {c : ℝ} (hc : c ≤ 29/2) (z : C1) (h : SS.V z) : -KK ≤ SS.Ph c z :=
  (SS_low z h).trans (Sys.Ph_anti hc z)

/-- The value `P²/A + c g(c)` as a real number. -/
noncomputable def FR (c : ℝ) : ℝ := (86/27)^2/(16/27) + c * SS.gR c

lemma FR_nonneg {c : ℝ} (h0 : 0 < c) (hc : c ≤ 29/2) : 0 ≤ FR c := by
  have h := mul_le_mul_of_nonneg_left (Sys.le_gR (SS_lowc hc)) h0.le
  have hK : 0 < KK := by norm_num [KK]
  have h2 := mul_le_mul_of_nonneg_right hc hK.le
  have e : 29/2 * KK = (86/27)^2/(16/27) := by norm_num [KK]
  rw [FR]; linarith
lemma FR_lt {c : ℝ} (h0 : 361/25 ≤ c) (hc : c ≤ 29/2) : FR c < 83/10 := by
  let z : C1 := ⟨ue, ue_cd⟩
  have hz : SS.V z := ⟨(sys_even symm_S _).2 ue_even, by rw [sysMe]; exact ue_mean⟩
  have h1 := (Sys.gR_le (SS_lowc hc) hz).trans (Sys.Ph_anti h0 z)
  have h2 := ue_val
  change (86/27)^2/(16/27) + 361/25 * SS.Ph (361/25) z < 83/10 at h2
  have h3 : SS.Ph (361/25) z ≤ 0 := by norm_num at h2 ⊢; linarith
  rw [FR]
  nlinarith

/-- `κ₁ = μ₂` for the sector. -/
theorem ka_eq : kappaOne S = muTwo S := by
  have m0 : 0 < muTwo S := lt_of_lt_of_le (by norm_num) mu_lo
  refine (lemma2 S Complex.conjLIE symm_S (mu_hi.trans_le even_lo)).2 ?_
  rw [← EReal.coe_zero, le_F m0]
  intro z hz hs hz0
  · rw [perim_S, area_S]
    have hV : SS.V (⟨z, hz⟩ : C1) := ⟨(sys_even symm_S _).2 hs, by rw [sysMe]; exact hz0⟩
    have h1 := FR_nonneg m0 mu_hi.le
    have h2 := mul_le_mul_of_nonneg_left (Sys.gR_le (SS_lowc mu_hi.le) hV) m0.le
    change 0 ≤ (86/27)^2/(16/27) + muTwo S * SS.Ph (muTwo S) ⟨z, hz⟩
    rw [FR] at h1; linarith

/-- `8.3` is below `P²/(2A)`. -/
lemma target_lt : 83/10 < perimeter S^2 / (2 * area S) := by rw [perim_S, area_S]; norm_num

end Neumann
