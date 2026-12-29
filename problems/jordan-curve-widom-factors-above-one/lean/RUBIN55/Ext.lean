import RUBIN55.Green

/-! Outside a large circle a normalised `ψ` is a small perturbation of the identity. We extend it
from `|w| = R` to the disc by `w + k (conj w / R²)`, where `ψ w = w + k (1/w)`. The glued map is
identity plus a contraction, so it is onto (Banach), and no plane topology is needed. -/

open Set Filter Topology Bornology Metric

namespace RUBIN55

/-- `ψ w - w = k (1/w)` with `k` holomorphic on the unit disc, `k 0 = 0`. -/
lemma exists_k (ψ : ℂ → ℂ) (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖})
    (ht : Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0)) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 1) ∧ ∀ w : ℂ, w ≠ 0 → ψ w = w + k w⁻¹ := by
  classical
  refine ⟨Function.update (fun z => ψ z⁻¹ - z⁻¹) 0 0, ?_, fun w hw => ?_⟩
  · rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 one_pos)]
    constructor
    · have : DifferentiableOn ℂ (fun z => ψ z⁻¹ - z⁻¹) (ball 0 1 \ {0}) := by
        have hi : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (ball 0 1 \ {0}) :=
          fun z hz => (differentiableAt_inv hz.2).differentiableWithinAt
        refine (hd.comp hi ?_).sub hi
        intro z hz
        have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz.2
        have h1 : ‖z‖ < 1 := by simpa using hz.1
        simp only [mem_ofPred_eq, norm_inv]
        exact (one_lt_inv₀ h0).2 h1
      refine this.congr fun z hz => ?_
      rw [Function.update_of_ne hz.2]
    · rw [continuousAt_update_same]
      exact ht.comp tendsto_inv₀_nhdsNE_zero
  · rw [Function.update_of_ne (inv_ne_zero hw)]; simp

/-- Reflection of the inside of `|w| = R` composed with `1/w`. -/
noncomputable def refl (R : ℝ) (w : ℂ) : ℂ :=
  if ‖w‖ ≤ R then (starRingEnd ℂ) w / (R : ℂ) ^ 2 else w⁻¹

lemma refl_dist_aux {R : ℝ} (hR : 0 < R) {u v : ℂ} (hu : ‖u‖ ≤ R) (hv : R < ‖v‖) :
    ‖(starRingEnd ℂ) u / (R : ℂ) ^ 2 - v⁻¹‖ ≤ 3 / R ^ 2 * ‖u - v‖ := by
  have hv0 : 0 < ‖v‖ := hR.trans hv
  have e : (starRingEnd ℂ) u / (R : ℂ) ^ 2 - v⁻¹ = (starRingEnd ℂ) (u - v) / (R : ℂ) ^ 2
      + (starRingEnd ℂ) v * ((1 / R ^ 2 - 1 / ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, map_sub]
    push_cast; ring
  have hpos : 0 ≤ 1 / R ^ 2 - 1 / ‖v‖ ^ 2 := by
    rw [sub_nonneg]; gcongr
  have h1 : ‖v‖ - R ≤ ‖u - v‖ := by
    have := norm_sub_norm_le v u
    rw [norm_sub_rev] at this; linarith
  have h2 : ‖v‖ * (1 / R ^ 2 - 1 / ‖v‖ ^ 2) ≤ 2 / R ^ 2 * (‖v‖ - R) := by
    have : 2 / R ^ 2 * (‖v‖ - R) - ‖v‖ * (1 / R ^ 2 - 1 / ‖v‖ ^ 2)
        = (‖v‖ - R) ^ 2 / (R ^ 2 * ‖v‖) := by field_simp; ring
    have h3 : 0 ≤ (‖v‖ - R) ^ 2 / (R ^ 2 * ‖v‖) := by positivity
    linarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have n1 : ‖(starRingEnd ℂ) (u - v) / (R : ℂ) ^ 2‖ = 1 / R ^ 2 * ‖u - v‖ := by
    rw [norm_div, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have n2 : ‖(starRingEnd ℂ) v * ((1 / R ^ 2 - 1 / ‖v‖ ^ 2 : ℝ) : ℂ)‖
      = ‖v‖ * (1 / R ^ 2 - 1 / ‖v‖ ^ 2) := by
    rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  rw [n1, n2]
  have h4 : 2 / R ^ 2 * (‖v‖ - R) ≤ 2 / R ^ 2 * ‖u - v‖ := by gcongr
  have : 3 / R ^ 2 * ‖u - v‖ = 1 / R ^ 2 * ‖u - v‖ + 2 / R ^ 2 * ‖u - v‖ := by ring
  linarith

lemma refl_dist {R : ℝ} (hR : 0 < R) (u v : ℂ) :
    ‖refl R u - refl R v‖ ≤ 3 / R ^ 2 * ‖u - v‖ := by
  unfold refl
  split_ifs with hu hv hv
  · rw [← sub_div, ← map_sub, norm_div, Complex.norm_conj, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, div_mul_eq_mul_div]
    gcongr
    linarith [norm_nonneg (u - v)]
  · exact refl_dist_aux hR hu (not_le.1 hv)
  · rw [norm_sub_rev, norm_sub_rev u v]; exact refl_dist_aux hR hv (not_le.1 hu)
  · have hu' := not_le.1 hu
    have hv' := not_le.1 hv
    have u0 : u ≠ 0 := norm_pos_iff.1 (hR.trans hu')
    have v0 : v ≠ 0 := norm_pos_iff.1 (hR.trans hv')
    rw [inv_sub_inv u0 v0, norm_div, norm_mul, norm_sub_rev, div_mul_eq_mul_div]
    have : R ^ 2 ≤ ‖u‖ * ‖v‖ := by rw [sq]; gcongr
    gcongr
    linarith [norm_nonneg (u - v)]

lemma refl_norm {R : ℝ} (hR : 0 < R) (u : ℂ) : ‖refl R u‖ ≤ 1 / R := by
  unfold refl
  split_ifs with hu
  · rw [norm_div, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_le_div_iff₀ (by positivity) hR]
    nlinarith
  · rw [norm_inv, one_div]; gcongr; exact (not_le.1 hu).le

theorem exists_extension (ψ : ℂ → ℂ) {r : ℝ} (hr : 1 < r)
    (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖})
    (ht : Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0)) :
    ∃ (R : ℝ) (Ψ : ℂ → ℂ), r < R ∧ (∀ w, ‖w‖ = R → Ψ w = ψ w) ∧
      (∀ w, ‖w‖ ≤ R → ContDiffAt ℝ 2 Ψ w) ∧ InjOn Ψ {w | ‖w‖ ≤ R} ∧
      (∀ w, ‖w‖ ≤ R → 0 ≤ (fderiv ℝ Ψ w).det) ∧
      ∀ z, (∃ u, ‖u‖ < R ∧ Ψ u = z) ∨ ∃ u, R ≤ ‖u‖ ∧ ψ u = z := by
  obtain ⟨k, hk, hkψ⟩ := exists_k ψ hd ht
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    ((hk.deriv isOpen_ball).continuousOn.mono hsub)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have hlip : ∀ x ∈ closedBall (0 : ℂ) (1 / 2), ∀ y ∈ closedBall (0 : ℂ) (1 / 2),
      ‖k x - k y‖ ≤ C * ‖x - y‖ := fun x hx y hy =>
    (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hk.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) hC hy hx
  obtain ⟨R, hRdef⟩ : ∃ R, R = r + 2 + 6 * C := ⟨_, rfl⟩
  have hR2 : 2 ≤ R := by linarith
  have hR : 0 < R := by linarith
  have hR6 : 6 * C ≤ R ^ 2 := by nlinarith
  have hball : ∀ u, refl R u ∈ closedBall (0 : ℂ) (1 / 2) := fun u => by
    rw [mem_closedBall_zero_iff]
    exact (refl_norm hR u).trans (by gcongr)
  have hH : ∀ u v, ‖k (refl R u) - k (refl R v)‖ ≤ 1 / 2 * ‖u - v‖ := by
    intro u v
    refine (hlip _ (hball u) _ (hball v)).trans ?_
    calc C * ‖refl R u - refl R v‖ ≤ C * (3 / R ^ 2 * ‖u - v‖) := by gcongr; exact refl_dist hR u v
      _ = 3 * C / R ^ 2 * ‖u - v‖ := by ring
      _ ≤ 1 / 2 * ‖u - v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hin : ∀ w, ‖w‖ ≤ R → refl R w = (starRingEnd ℂ) w / (R : ℂ) ^ 2 := fun w hw => by
    simp [refl, hw]
  have hcirc : ∀ w, ‖w‖ = R → (starRingEnd ℂ) w / (R : ℂ) ^ 2 = w⁻¹ := fun w hw => by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hw]; push_cast; ring
  have hder : ∀ w, ‖w‖ ≤ R → HasFDerivAt (fun w => w + k ((starRingEnd ℂ) w / (R : ℂ) ^ 2))
      (ContinuousLinearMap.id ℝ ℂ + (deriv k ((starRingEnd ℂ) w / (R : ℂ) ^ 2) / (R : ℂ) ^ 2) •
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)) w := by
    intro w hw
    have hm := hsub (hball w); rw [hin w hw] at hm
    have h1 := (hk.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt
    have h2 : HasFDerivAt (fun w : ℂ => (starRingEnd ℂ) w / (R : ℂ) ^ 2)
        (((R : ℂ) ^ 2)⁻¹ • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) w := by
      have := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt (x := w) |>.const_smul (((R : ℂ) ^ 2)⁻¹)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      simp [div_eq_inv_mul]
    have h3 := (hasFDerivAt_id (𝕜 := ℝ) w).add (h1.comp_hasFDerivAt w h2)
    convert! h3 using 1
    ext v <;> simp [div_eq_mul_inv, mul_assoc]
  refine ⟨R, fun w => w + k ((starRingEnd ℂ) w / (R : ℂ) ^ 2), by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have w0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact hR)
    simp only [hkψ w w0, hcirc w hw]
  · intro w hw
    have hm := hsub (hball w); rw [hin w hw] at hm
    have h1 : ContDiffAt ℝ 2 k ((starRingEnd ℂ) w / (R : ℂ) ^ 2) :=
      ((hk.analyticAt (isOpen_ball.mem_nhds hm)).contDiffAt (n := 2)).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ 2 (fun w : ℂ => (starRingEnd ℂ) w / (R : ℂ) ^ 2) w :=
      (Complex.conjCLE.contDiff.div_const _).contDiffAt
    exact contDiffAt_id.add (h1.comp w h2)
  · intro u hu v hv huv
    have h := hH u v
    rw [hin u hu, hin v hv] at h
    have e : k ((starRingEnd ℂ) u / (R : ℂ) ^ 2) - k ((starRingEnd ℂ) v / (R : ℂ) ^ 2)
        = -(u - v) := by
      simp only at huv; linear_combination huv
    rw [e, norm_neg] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))
  · intro w hw
    rw [(hder w hw).fderiv, det_eq_om]
    have hm := hball w; rw [hin w hw] at hm
    set c := deriv k ((starRingEnd ℂ) w / (R : ℂ) ^ 2) / (R : ℂ) ^ 2 with hc
    have hc1 : ‖c‖ ≤ 1 := by
      rw [hc, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        div_le_one (by positivity)]
      linarith [hC _ hm]
    have hc2 : c.re ^ 2 + c.im ^ 2 ≤ 1 := by
      have := Complex.sq_norm c
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg c]
    simp [om]
    nlinarith
  · intro z
    have hcontr : ContractingWith (1 / 2) (fun u => z - k (refl R u)) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
      simpa using hH u v
    have hfix : z - k (refl R (hcontr.fixedPoint _)) = hcontr.fixedPoint _ :=
      hcontr.fixedPoint_isFixedPt
    set u := hcontr.fixedPoint _
    rcases lt_or_ge ‖u‖ R with hu | hu
    · left; refine ⟨u, hu, ?_⟩
      rw [hin u hu.le] at hfix
      simp only; linear_combination -hfix
    · right; refine ⟨u, hu, ?_⟩
      have u0 : u ≠ 0 := norm_pos_iff.1 (hR.trans_le hu)
      have : refl R u = u⁻¹ := by
        rcases hu.eq_or_lt with h | h
        · rw [hin u h.symm.le, hcirc u h.symm]
        · simp [refl, not_le.2 h]
      rw [this] at hfix
      rw [hkψ u u0]; linear_combination -hfix

end RUBIN55

#print axioms RUBIN55.exists_extension
