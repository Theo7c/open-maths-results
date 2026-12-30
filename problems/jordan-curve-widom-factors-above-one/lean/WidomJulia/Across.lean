import WidomJulia.Blow
import WidomJulia.Local

/-! The limit function of the blow-up continues the exterior map across an arc of the circle. -/

open Set Filter Polynomial Topology Metric Bornology

namespace WidomJulia

/-- A holomorphic function on a disc with positive real part is at least linear in the distance to
the boundary (a form of Harnack's inequality). -/
lemma harnack {f : ℂ → ℂ} {z0 : ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball z0 r))
    (hp : ∀ z ∈ ball z0 r, 0 < (f z).re) {z : ℂ} (hz : z ∈ ball z0 r) :
    (f z0).re / 4 * (1 - ‖z - z0‖ / r) ≤ (f z).re := by
  have h00 : z0 ∈ ball z0 r := mem_ball_self hr
  set a := f z0 with ha
  have ha0 : 0 < a.re := hp z0 h00
  have hne : ∀ w ∈ ball z0 r, f w + (starRingEnd ℂ) a ≠ 0 := fun w hw h => by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
    linarith [hp w hw]
  have hid : ∀ w : ℂ, ‖w + (starRingEnd ℂ) a‖ ^ 2 = ‖w - a‖ ^ 2 + 4 * w.re * a.re := fun w => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
    ring
  have hd : DifferentiableOn ℂ (fun w => (f w - a) / (f w + (starRingEnd ℂ) a)) (ball z0 r) :=
    (hf.sub_const a).div (hf.add_const _) hne
  have hm : MapsTo (fun w => (f w - a) / (f w + (starRingEnd ℂ) a)) (ball z0 r)
      (closedBall ((f z0 - a) / (f z0 + (starRingEnd ℂ) a)) 1) := fun w hw => by
    rw [mem_closedBall, ← ha, sub_self, zero_div, dist_zero_right, norm_div,
      div_le_one (norm_pos_iff.2 (hne w hw))]
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [hid]
    have := mul_pos (hp w hw) ha0
    linarith
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hz
  have hD : 0 < ‖f z + (starRingEnd ℂ) a‖ := norm_pos_iff.2 (hne z hz)
  rw [← ha, sub_self, zero_div, dist_zero_right, norm_div, dist_eq_norm, div_mul_eq_mul_div,
    one_mul] at h1
  set t := ‖z - z0‖ / r with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := (div_lt_one hr).2 (mem_ball_iff_norm.1 hz)
  have h2 : ‖f z - a‖ ≤ t * ‖f z + (starRingEnd ℂ) a‖ := (div_le_iff₀ hD).1 h1
  have h3 : ‖f z - a‖ ^ 2 ≤ t ^ 2 * ‖f z + (starRingEnd ℂ) a‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : a.re ≤ ‖f z + (starRingEnd ℂ) a‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.conj_re]; linarith [hp z hz]
  have h5 : a.re ^ 2 ≤ ‖f z + (starRingEnd ℂ) a‖ ^ 2 := pow_le_pow_left₀ ha0.le h4 2
  have h6 := hid (f z)
  have h7 : (1 - t ^ 2) * a.re ^ 2 ≤ 4 * (f z).re * a.re := by
    have : (1 - t ^ 2) * a.re ^ 2 ≤ (1 - t ^ 2) * ‖f z + (starRingEnd ℂ) a‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h5 (by nlinarith)
    nlinarith
  have h8 : (1 - t ^ 2) * a.re ≤ 4 * (f z).re := by
    refine le_of_mul_le_mul_right ?_ ha0
    calc (1 - t ^ 2) * a.re * a.re = (1 - t ^ 2) * a.re ^ 2 := by ring
      _ ≤ _ := h7
  have h9 : (1 - t) * a.re ≤ (1 - t ^ 2) * a.re := mul_le_mul_of_nonneg_right (by nlinarith) ha0.le
  linarith

/-- Outside `ψ {|w| ≥ ρ}` there is a neighbourhood of every point of the filled Julia set. -/
lemma Boett.level_near {P : ℂ[X]} {d : ℕ} {ψ : ℂ → ℂ} (h : Boett P d ψ) {y : ℂ}
    (hy : y ∈ filled P) {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ᶠ z in 𝓝 y, ∀ w : ℂ, 1 < ‖w‖ → ψ w = z → ‖w‖ < ρ := by
  obtain ⟨V, -, hV⟩ := h.exists_bound (‖y‖ + 1)
  have hc : IsCompact (ψ '' {w | ρ ≤ ‖w‖ ∧ ‖w‖ ≤ V}) := by
    refine IsCompact.image_of_continuousOn ?_ (h.diff.continuousOn.mono fun w hw =>
      show 1 < ‖w‖ from hρ.trans_le hw.1)
    refine (isCompact_closedBall (0 : ℂ) V).of_isClosed_subset ?_ fun w hw => by
      simpa using hw.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hyn : y ∉ ψ '' {w | ρ ≤ ‖w‖ ∧ ‖w‖ ≤ V} := by
    rintro ⟨w, hw, rfl⟩
    exact h.not_mem (hρ.trans_le hw.1) hy
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hyn, ball_mem_nhds y one_pos] with z hz hz1 w hw hwz
  by_contra hcon
  push Not at hcon
  refine hz ⟨w, ⟨hcon, hV w hw ?_⟩, hwz⟩
  rw [hwz]
  have h1 := norm_sub_norm_le z y
  have h2 := mem_ball_iff_norm.1 hz1
  linarith

/-- The logarithm of the exterior coordinate on a disc outside the filled Julia set. -/
lemma Boett.exists_logcoord {P : ℂ[X]} {d : ℕ} {ψ : ℂ → ℂ} (h : Boett P d ψ) {α : ℂ}
    (hα : ‖α‖ = 1) {t0 : ℂ} (ht0 : 0 < t0.re) {r : ℝ} (hr : 0 < r)
    (hB : ∀ z ∈ ball (ψ (α * Complex.exp t0)) r, z ∉ filled P) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball (ψ (α * Complex.exp t0)) r) ∧
      L (ψ (α * Complex.exp t0)) = t0 ∧
      ∀ z ∈ ball (ψ (α * Complex.exp t0)) r, 0 < (L z).re ∧ ψ (α * Complex.exp (L z)) = z := by
  obtain ⟨g, hg, hgi⟩ := exists_inverse (isOpen_ext 1) h.diff h.inj
  set z0 := ψ (α * Complex.exp t0) with hz0
  have hα0 : α ≠ 0 := norm_pos_iff.1 (by rw [hα]; exact one_pos)
  have hsub : ∀ z ∈ ball z0 r, 1 < ‖g z‖ ∧ ψ (g z) = z := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := h.exists_of_not_mem (hB z hz)
    have : g z = w := by rw [← hwz]; exact hgi w hw
    rw [this]; exact ⟨hw, hwz⟩
  obtain ⟨L, hL, hLe⟩ := exists_log hr (f := fun z => g z / α)
    ((hg.mono fun z hz => ⟨g z, (hsub z hz).1, (hsub z hz).2⟩).div_const α)
    fun z hz => div_ne_zero (norm_pos_iff.1 (by linarith [(hsub z hz).1])) hα0
  have hz0r : z0 ∈ ball z0 r := mem_ball_self hr
  have h1 : Complex.exp (L z0) = Complex.exp t0 := by
    rw [hLe z0 hz0r, hz0, hgi _ ((norm_exp_gt hα).2 ht0)]; field_simp
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have hexp : ∀ z, Complex.exp (L z - m * (2 * Real.pi * Complex.I)) = Complex.exp (L z) := fun z => by
    rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  refine ⟨fun z => L z - m * (2 * Real.pi * Complex.I), hL.sub_const _, by simp only [hm]; ring,
    fun z hz => ?_⟩
  have h2 : α * Complex.exp (L z - m * (2 * Real.pi * Complex.I)) = g z := by
    rw [hexp, hLe z hz]; field_simp
  refine ⟨?_, by rw [h2]; exact (hsub z hz).2⟩
  rw [← norm_exp_gt hα, h2]; exact (hsub z hz).1

/-- The exterior map continues holomorphically across an arc. -/
theorem across {P : ℂ[X]} {d : ℕ} {ψ : ℂ → ℂ} (h : Boett P d ψ) (hne : (filled P).Nonempty)
    (hyp : Disjoint (closure (postcrit P)) (julia P)) (hs : NearOne P) :
    ∃ (τ η : ℝ) (E : ℂ → ℂ), 0 < η ∧ DifferentiableOn ℂ E (ball (τ * Complex.I) η) ∧
      ∀ s ∈ ball (τ * Complex.I) η, 0 < s.re → E s = ψ (Complex.exp s) := by
  obtain ⟨α, β, x, δ, σ, F, hα, hβ, hx, hδ, hσ, hF, hd0, hid⟩ := blow h hne hyp hs
  set z0 := ψ (α * Complex.exp σ) with hz0
  have hσ' : 0 < (σ : ℂ).re := by simpa using hσ
  have hz0K : z0 ∉ filled P := h.not_mem ((norm_exp_gt hα).2 hσ')
  obtain ⟨y, hy, hyd⟩ := exists_nearest hne hz0K
  have hyK : y ∈ filled P := h.isClosed_filled.frontier_subset hy
  set r := dist z0 y with hr
  have hr0 : 0 < r := dist_pos.2 fun e => hz0K (e ▸ hyK)
  have hrδ : r < δ / 4 := hyd ▸ hd0
  have hBK : ∀ z ∈ ball z0 r, z ∉ filled P := fun z hz hzK => by
    have h1 := infDist_le_dist_of_mem (x := z0) hzK
    rw [hyd, dist_comm] at h1
    exact absurd hz (not_lt.2 h1)
  obtain ⟨L, hL, hL0, hLp⟩ := h.exists_logcoord hα hσ' hr0 hBK
  rw [← hz0] at hL hL0 hLp
  have hrsub : ball z0 r ⊆ ball z0 δ := ball_subset_ball (by linarith)
  have hz0r : z0 ∈ ball z0 r := mem_ball_self hr0
  have hβ0 : β ≠ 0 := norm_pos_iff.1 (by rw [hβ]; exact one_pos)
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  -- the identity on the disc
  have hFL : EqOn F (fun z => β * Complex.exp (x * L z)) (ball z0 r) := by
    have hd2 : DifferentiableOn ℂ (fun z => β * Complex.exp (x * L z)) (ball z0 r) :=
      ((hL.const_mul _).cexp).const_mul _
    refine ((hF.mono hrsub).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hd2.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hz0r ?_
    have hLc : ContinuousAt L z0 := (hL.differentiableAt (isOpen_ball.mem_nhds hz0r)).continuousAt
    rw [ContinuousAt, hL0] at hLc
    filter_upwards [hLc.eventually hid, isOpen_ball.mem_nhds hz0r] with z hz hzr
    rwa [(hLp z hzr).2] at hz
  have hnF : ∀ z ∈ ball z0 r, ‖F z‖ = Real.exp (x * (L z).re) := fun z hz => by
    rw [hFL hz]; simp only
    rw [norm_mul, hβ, one_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  -- the radius that ends at `y`
  let p : ℝ → ℂ := fun t => y + t * (z0 - y)
  have hn : ‖z0 - y‖ = r := by rw [hr, dist_eq_norm]
  have hpn : ∀ t : ℝ, 0 < t → t < 1 → ‖p t - z0‖ = (1 - t) * r := fun t h0 h1 => by
    have : p t - z0 = ((-(1 - t) : ℝ) : ℂ) * (z0 - y) := by simp only [p]; push_cast; ring
    rw [this, norm_mul, hn, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  have hpB : ∀ t : ℝ, 0 < t → t < 1 → p t ∈ ball z0 r := fun t h0 h1 => by
    rw [mem_ball_iff_norm, hpn t h0 h1]; nlinarith
  have hpt : Tendsto p (𝓝[>] 0) (𝓝 y) := by
    have : Continuous p := by fun_prop
    have h1 := this.tendsto 0
    simp only [p, Complex.ofReal_zero, zero_mul, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hev01 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 := Ioo_mem_nhdsGT one_pos
  have hLre : Tendsto (fun t => (L (p t)).re) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := hpt.eventually (h.level_near hyK (ρ := Real.exp ε) (Real.one_lt_exp_iff.2 hε))
    filter_upwards [h1, hev01] with t ht ht01
    obtain ⟨h2, h3⟩ := hLp _ (hpB t ht01.1 ht01.2)
    have h4 := ht _ ((norm_exp_gt hα).2 h2) h3
    rw [norm_mul, hα, one_mul, Complex.norm_exp, Real.exp_lt_exp] at h4
    rw [Real.dist_eq, sub_zero, abs_of_pos h2]; exact h4
  have hyδ : y ∈ ball z0 δ := by
    rw [mem_ball, dist_comm]; exact (hr ▸ hrδ).trans (by linarith)
  have hFa : AnalyticAt ℂ F y := hF.analyticAt (isOpen_ball.mem_nhds hyδ)
  have hFy1 : ‖F y‖ = 1 := by
    have h1 : Tendsto (fun t => ‖F (p t)‖) (𝓝[>] 0) (𝓝 ‖F y‖) :=
      (hFa.continuousAt.tendsto.comp hpt).norm
    have h2 : Tendsto (fun t => Real.exp (x * (L (p t)).re)) (𝓝[>] 0) (𝓝 1) := by
      have := (Real.continuous_exp.tendsto _).comp (hLre.const_mul x)
      rw [mul_zero, Real.exp_zero] at this
      exact this
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hev01] with t ht using (hnF _ (hpB t ht.1 ht.2)).symm
  have hF'y : deriv F y ≠ 0 := by
    intro h0
    have hdF : HasDerivAt F 0 y := h0 ▸ hFa.differentiableAt.hasDerivAt
    set c := x * (σ / 4) with hc
    have hc0 : 0 < c := by positivity
    have h1 := (hasDerivAt_iff_isLittleO.1 hdF).def (c := c / (2 * r)) (by positivity)
    obtain ⟨t, ht, ht01⟩ := ((hpt.eventually h1).and hev01).exists
    have h2 := harnack hr0 hL (fun z hz => (hLp z hz).1) (hpB t ht01.1 ht01.2)
    rw [hL0, hpn t ht01.1 ht01.2, mul_div_assoc, div_self hr0.ne', mul_one, Complex.ofReal_re] at h2
    have h3 : 1 + c * t ≤ ‖F (p t)‖ := by
      rw [hnF _ (hpB t ht01.1 ht01.2)]
      have h4 := Real.add_one_le_exp (x * (L (p t)).re)
      have h5 := mul_le_mul_of_nonneg_left h2 hx.le
      rw [hc]; nlinarith
    have h6 : ‖p t - y‖ = t * r := by
      simp only [p, add_sub_cancel_left]
      rw [norm_mul, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht01.1]
    simp only [smul_zero, sub_zero] at ht
    rw [h6] at ht
    have h7 : c / (2 * r) * (t * r) = c * t / 2 := by field_simp
    rw [h7] at ht
    have h8 := norm_sub_norm_le (F (p t)) (F y)
    rw [hFy1] at h8
    nlinarith [mul_pos hc0 ht01.1]
  -- a logarithm of `F` near `y`
  have hFy0 : F y ≠ 0 := norm_pos_iff.1 (by rw [hFy1]; exact one_pos)
  obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hFa.continuousAt.eventually_ne hFy0).and (isOpen_ball.mem_nhds hyδ))
  obtain ⟨L1, hL1, hL1e⟩ := exists_log he (hF.mono fun z hz => (heb z hz).2)
    fun z hz => (heb z hz).1
  have hyc : y ∈ ball y e := mem_ball_self he
  have hWo : IsOpen (ball z0 r ∩ ball y e) := isOpen_ball.inter isOpen_ball
  have hWev : ∀ᶠ t in 𝓝[>] 0, p t ∈ ball z0 r ∩ ball y e := by
    filter_upwards [hpt (ball_mem_nhds y he), hev01] with t ht ht01 using ⟨hpB t ht01.1 ht01.2, ht⟩
  obtain ⟨t1, ht1⟩ := hWev.exists
  set c0 := L1 (p t1) - x * L (p t1) with hc0
  have hconst : ∀ z ∈ ball z0 r ∩ ball y e, L1 z - x * L z = c0 := fun z hz =>
    const_of_exp (f := fun z => L1 z - x * L z) hWo ((convex_ball _ _).inter (convex_ball _ _))
      ((hL1.mono inter_subset_right).sub ((hL.mono inter_subset_left).const_mul _)) (b := β)
      (fun z hz => by
        rw [Complex.exp_sub, hL1e z hz.2, hFL hz.1, mul_div_assoc,
          div_self (Complex.exp_ne_zero _), mul_one]) hz ht1
  let l : ℂ → ℂ := fun z => (L1 z - c0) / x
  have hld : DifferentiableOn ℂ l (ball y e) := (hL1.sub_const _).div_const _
  have hlL : ∀ z ∈ ball z0 r ∩ ball y e, l z = L z := fun z hz => by
    simp only [l]; rw [← hconst z hz]; field_simp; ring
  have hla : AnalyticAt ℂ l y := hld.analyticAt (isOpen_ball.mem_nhds hyc)
  have hl' : deriv l y ≠ 0 := by
    intro h0
    have h1 : HasDerivAt l 0 y := h0 ▸ hla.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun z => Complex.exp (x * l z + c0)) 0 y := by
      have := ((h1.const_mul (x : ℂ)).add_const c0).cexp
      simpa using this
    refine hF'y ((h2.congr_of_eventuallyEq ?_).deriv)
    filter_upwards [isOpen_ball.mem_nhds hyc] with z hz
    rw [← hL1e z hz]; simp only [l]
    congr 1; field_simp; ring
  have hly : (l y).re = 0 := by
    have h1 : Tendsto (fun t => (l (p t)).re) (𝓝[>] 0) (𝓝 (l y).re) :=
      (Complex.continuous_re.tendsto _).comp (hla.continuousAt.tendsto.comp hpt)
    refine tendsto_nhds_unique h1 (hLre.congr' ?_)
    filter_upwards [hWev] with t ht using by rw [hlL _ ht]
  obtain ⟨E, η, hη, hE, hEb, hEl⟩ := local_inverse hla hl' (isOpen_ball.mem_nhds hyc)
  -- `E` is the exterior map in logarithmic coordinates
  have hQ : EqOn E (fun s => ψ (α * Complex.exp s)) (ball (l y) η ∩ {s | 0 < s.re}) := by
    have hQo : IsOpen (ball (l y) η ∩ {s : ℂ | 0 < s.re}) :=
      isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hQc : Convex ℝ (ball (l y) η ∩ {s : ℂ | 0 < s.re}) :=
      (convex_ball _ _).inter (convex_halfSpace_re_gt 0)
    have hψd : DifferentiableOn ℂ (fun s => ψ (α * Complex.exp s)) (ball (l y) η ∩ {s | 0 < s.re}) :=
      h.diff.comp (by fun_prop) fun s hs => (norm_exp_gt hα).2 hs.2
    have h1 : ∀ᶠ t in 𝓝[>] 0, l (p t) ∈ ball (l y) η :=
      (hla.continuousAt.tendsto.comp hpt) (ball_mem_nhds _ hη)
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h1.and hWev).and (hpt.eventually hEl)).exists
    have hreq : 0 < (l (p t)).re := by rw [hlL _ ht2]; exact (hLp _ ht2.1).1
    refine ((hE.mono inter_subset_left).analyticOnNhd hQo).eqOn_of_preconnected_of_eventuallyEq
      (hψd.analyticOnNhd hQo) hQc.isPreconnected ⟨ht1, hreq⟩ ?_
    have hEc : ContinuousAt E (l (p t)) :=
      (hE.differentiableAt (isOpen_ball.mem_nhds ht1)).continuousAt
    filter_upwards [hEc (by rw [ht3]; exact hWo.mem_nhds ht2), isOpen_ball.mem_nhds ht1] with s hs hsη
    have h2 : L (E s) = s := by rw [← hlL _ hs]; exact (hEb s hsη).2
    have h3 := (hLp _ hs.1).2
    rw [h2] at h3
    exact h3.symm
  -- remove the rotation
  obtain ⟨a, ha⟩ : ∃ a : ℝ, Complex.exp (a * Complex.I) = α := (Complex.norm_eq_one_iff α).1 hα
  have hcen : ∀ s, s - a * Complex.I ∈ ball (l y) η ↔ s ∈ ball ((((l y).im + a : ℝ) : ℂ) * Complex.I) η :=
    fun s => by
      rw [mem_ball_iff_norm, mem_ball_iff_norm]
      have : l y = ((l y).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hly]
      have e : s - a * Complex.I - l y = s - (((l y).im + a : ℝ) : ℂ) * Complex.I := by
        conv_lhs => rw [this]
        push_cast; ring
      rw [e]
  refine ⟨(l y).im + a, η, fun s => E (s - a * Complex.I), hη, ?_, fun s hs hsre => ?_⟩
  · exact hE.comp (by fun_prop) fun s hs => (hcen s).2 hs
  · have h1 := hQ ⟨(hcen s).2 hs, show 0 < (s - a * Complex.I).re by simpa using hsre⟩
    simp only at h1 ⊢
    rw [h1, ← ha, ← Complex.exp_add]
    congr 2; ring

end WidomJulia

#print axioms WidomJulia.across
