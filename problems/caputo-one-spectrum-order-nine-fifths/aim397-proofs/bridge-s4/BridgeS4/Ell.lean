import AIM397.Interface
import BridgeS4.Basics
import BridgeS4.TBounded
import Kernels.Symbols

/-!
# The composite kernel `ℓ`

NOT CERTIFIED.  In the variable `v = e^{-x}` the operator `T_B` is convolution with
`k(y) = b(e^y - 1)`, which is singular like `y^{-1/5}`.  Composing with the Abel kernel
`j(z) = e^{-z}(1-e^{-z})^{-4/5}` gives a kernel `ℓ` that is bounded, continuous at `0` with
`ℓ(0) > 0`, and has a bounded derivative on `(0,∞)`.
-/

open MeasureTheory Set Filter Topology
open AIM397.NonrealZero (b d alpha G N_B)

namespace AIM397.BridgeS4

/-! ## The weight -/

/-- `(1-s)^{-4/5} s^{-1/5}`. -/
noncomputable def wt (s : ℝ) : ℝ := (1 - s) ^ (-(4 / 5) : ℝ) * s ^ (-(1 / 5) : ℝ)

lemma wt_measurable : Measurable wt := by unfold wt; fun_prop

lemma wt_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < wt s :=
  mul_pos (Real.rpow_pos_of_pos (by linarith [hs.2]) _) (Real.rpow_pos_of_pos hs.1 _)

lemma wt_integrable : IntegrableOn wt (Ioo 0 1) := by
  have h := (Complex.betaIntegral_convergent (u := ((4 / 5 : ℝ) : ℂ)) (v := ((1 / 5 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; norm_num) (by rw [Complex.ofReal_re]; norm_num)).norm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  refine h.congr_fun (fun s hs => ?_) measurableSet_Ioo
  have e1 : (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
  simp only [norm_mul]
  rw [e1, Complex.norm_cpow_eq_rpow_re_of_pos hs.1,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hs.2]), wt, mul_comm]
  congr 2 <;> · rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re]; norm_num

/-! ## Bounds for `d` and its derivative -/

lemma d_continuous : Continuous d := by
  unfold d alpha
  exact ((Real.continuous_rpow_const (by norm_num)).sub
    ((Real.continuous_rpow_const (by norm_num)).const_mul _)).add_const 1

/-- `d'(ρ)`. -/
noncomputable def dd (ρ : ℝ) : ℝ :=
  2 * (9 / 5) * ρ ^ (2 * (9 / 5) - 1 : ℝ) - G * (9 / 5 * ρ ^ (9 / 5 - 1 : ℝ))

lemma d_hasDerivAt (ρ : ℝ) : HasDerivAt d (dd ρ) ρ := by
  unfold d alpha dd
  exact ((Real.hasDerivAt_rpow_const (Or.inr (by norm_num))).sub
    ((Real.hasDerivAt_rpow_const (Or.inr (by norm_num))).const_mul G)).add_const 1

lemma dd_measurable : Measurable dd := by unfold dd; fun_prop

lemma dd_bound {ρ : ℝ} (hρ : 0 ≤ ρ) : (1 + ρ) * |dd ρ| ≤ 1000 * d ρ ^ 2 := by
  set w := ρ ^ (9 / 5 : ℝ) with hw
  set v := ρ ^ (4 / 5 : ℝ) with hv
  have hw0 : 0 ≤ w := Real.rpow_nonneg hρ _
  have hv0 : 0 ≤ v := Real.rpow_nonneg hρ _
  have e1 : ρ ^ (2 * (9 / 5) - 1 : ℝ) = v * w := by
    rw [hv, hw, ← Real.rpow_add_of_nonneg hρ (by norm_num) (by norm_num)]; norm_num
  have e2 : ρ ^ (9 / 5 - 1 : ℝ) = v := by rw [hv]; norm_num
  have e3 : ρ * v = w := by
    rw [hv, hw]; nth_rewrite 1 [← Real.rpow_one ρ]
    rw [← Real.rpow_add_of_nonneg hρ (by norm_num) (by norm_num)]; norm_num
  have hvw : v ≤ 1 + w := by
    rcases le_total ρ 1 with h | h
    · have : v ≤ 1 := Real.rpow_le_one hρ h (by norm_num)
      linarith
    · have : v ≤ w := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
      linarith
  have hG := NonrealZero.G_bounds
  have hG0 : 0 < G := by
    have : 0 < Real.cos (Real.pi / 5) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    unfold G; linarith
  have hG2 : G ≤ 2 := by unfold G; linarith [Real.cos_le_one (Real.pi / 5)]
  have hdd : |dd ρ| ≤ 2 * v * (2 * w + 2) := by
    rw [dd, e1, e2]
    have h1 : 0 ≤ v * w := by positivity
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hG0.le hv0, mul_nonneg (sub_nonneg.2 hG2) hv0]
  have h1 : (1 + ρ) * |dd ρ| ≤ 2 * (1 + 2 * w) * (2 * w + 2) := by
    calc (1 + ρ) * |dd ρ| ≤ (1 + ρ) * (2 * v * (2 * w + 2)) := by gcongr
      _ = 2 * (v + ρ * v) * (2 * w + 2) := by ring
      _ ≤ _ := by
        rw [e3]
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h2 : 1 / 3 ≤ d ρ := NonrealZero.d_ge_one hρ
  have h3 : w ^ 2 / 3 ≤ d ρ := by
    have := NonrealZero.d_ge_pow hρ
    rwa [show ρ ^ (18 / 5 : ℝ) = w ^ 2 by
      rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hρ]; norm_num] at this
  nlinarith [sq_nonneg (w - 1)]

/-! ## `ℓ` and its derivative -/

/-- `e^{-y/5}/d(s(e^y-1))`. -/
noncomputable def gk (s y : ℝ) : ℝ := Real.exp (-(y / 5)) / d (s * (Real.exp y - 1))

/-- `∂_y` of `gk`. -/
noncomputable def gk' (s y : ℝ) : ℝ :=
  (Real.exp (-(y / 5)) * -(1 / 5) * d (s * (Real.exp y - 1)) -
    Real.exp (-(y / 5)) * (dd (s * (Real.exp y - 1)) * (s * Real.exp y))) /
      d (s * (Real.exp y - 1)) ^ 2

/-- `ℓ(y) = ∫_0^1 (1-s)^{-4/5} s^{-1/5} e^{-y/5}/d(s(e^y-1)) ds`. -/
noncomputable def ell (y : ℝ) : ℝ := ∫ s in Ioo (0 : ℝ) 1, wt s * gk s y

lemma arg_nonneg {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) : 0 ≤ s * (Real.exp y - 1) :=
  mul_nonneg hs (by linarith [Real.one_le_exp hy])

lemma gk_bound {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) : |gk s y| ≤ 3 := by
  have h := NonrealZero.d_ge_one (arg_nonneg hs hy)
  rw [gk, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
  have : Real.exp (-(y / 5)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

lemma gk_measurable (y : ℝ) : Measurable fun s => gk s y := by
  have := d_continuous.measurable
  unfold gk; fun_prop

lemma gk'_measurable (y : ℝ) : Measurable fun s => gk' s y := by
  have := d_continuous.measurable
  have := dd_measurable
  unfold gk'; fun_prop

lemma gk_hasDerivAt {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) :
    HasDerivAt (fun y => gk s y) (gk' s y) y := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-(y / 5))) (Real.exp (-(y / 5)) * -(1 / 5)) y :=
    ((hasDerivAt_id y).div_const 5).neg.exp
  have h2 : HasDerivAt (fun y : ℝ => s * (Real.exp y - 1)) (s * Real.exp y) y :=
    ((Real.hasDerivAt_exp y).sub_const 1).const_mul s
  exact h1.div ((d_hasDerivAt _).comp y h2) (NonrealZero.d_pos (arg_nonneg hs hy)).ne'

lemma gk'_bound {s y : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hy : 0 ≤ y) : |gk' s y| ≤ 1003 := by
  set ρ := s * (Real.exp y - 1) with hρ
  have hρ0 : 0 ≤ ρ := arg_nonneg hs.1.le hy
  have hd := NonrealZero.d_ge_one hρ0
  have hd2 : 0 < d ρ ^ 2 := by positivity
  have he : Real.exp (-(y / 5)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 := Real.exp_pos (-(y / 5))
  have hb := dd_bound hρ0
  have hse : s * Real.exp y = s + ρ := by rw [hρ]; ring
  rw [gk', ← hρ, abs_div, abs_of_pos hd2, div_le_iff₀ hd2, hse]
  have h1 : |dd ρ * (s + ρ)| ≤ 1000 * d ρ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith [hs.1] : 0 ≤ s + ρ), mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith [hs.2]) (abs_nonneg _)) hb
  calc |Real.exp (-(y / 5)) * -(1 / 5) * d ρ - Real.exp (-(y / 5)) * (dd ρ * (s + ρ))|
      = Real.exp (-(y / 5)) * |1 / 5 * d ρ + dd ρ * (s + ρ)| := by
        rw [← abs_of_pos he0, ← abs_mul, abs_of_pos he0, ← abs_neg]; congr 1; ring
    _ ≤ 1 * (1 / 5 * d ρ + 1000 * d ρ ^ 2) := by
        refine mul_le_mul he ((abs_add_le _ _).trans (add_le_add ?_ h1)) (abs_nonneg _) zero_le_one
        rw [abs_of_nonneg (by linarith)]
    _ ≤ _ := by nlinarith

lemma ell_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt ell (∫ s in Ioo (0 : ℝ) 1, wt s * gk' s y) y := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := fun y s => wt s * gk s y) (F' := fun y s => wt s * gk' s y)
    (bound := fun s => wt s * 1003) (Ioi_mem_nhds hy) ?_ ?_ ?_ ?_ (wt_integrable.mul_const _) ?_).2
  · exact .of_forall fun x => (wt_measurable.mul (gk_measurable x)).aestronglyMeasurable
  · refine Integrable.mono' (wt_integrable.mul_const 3)
      (wt_measurable.mul (gk_measurable y)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos hs)]
    exact mul_le_mul_of_nonneg_left (gk_bound hs.1.le hy.le) (wt_pos hs).le
  · exact (wt_measurable.mul (gk'_measurable y)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos hs)]
    exact mul_le_mul_of_nonneg_left (gk'_bound hs (le_of_lt hx)) (wt_pos hs).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs x hx
    exact (gk_hasDerivAt hs.1.le (le_of_lt hx)).const_mul _

/-- The mass of the weight. -/
noncomputable def wmass : ℝ := ∫ s in Ioo (0 : ℝ) 1, wt s

lemma wmass_nonneg : 0 ≤ wmass :=
  setIntegral_nonneg measurableSet_Ioo fun _ hs => (wt_pos hs).le

lemma ell_bound {y : ℝ} (hy : 0 ≤ y) : |ell y| ≤ wmass * 3 := by
  rw [wmass, ← integral_mul_const, ← Real.norm_eq_abs, ell]
  refine norm_integral_le_of_norm_le (wt_integrable.mul_const 3) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos hs)]
  exact mul_le_mul_of_nonneg_left (gk_bound hs.1.le hy) (wt_pos hs).le

lemma ell'_bound {y : ℝ} (hy : 0 < y) : |deriv ell y| ≤ wmass * 1003 := by
  rw [(ell_hasDerivAt hy).deriv, wmass, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (wt_integrable.mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos hs)]
  exact mul_le_mul_of_nonneg_left (gk'_bound hs hy.le) (wt_pos hs).le

lemma ell_tendsto : Tendsto ell (𝓝[>] 0) (𝓝 (ell 0)) := by
  refine continuousWithinAt_of_dominated (F := fun y s => wt s * gk s y)
    (bound := fun s => wt s * 3) ?_ ?_ (wt_integrable.mul_const _) ?_
  · exact .of_forall fun x => (wt_measurable.mul (gk_measurable x)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos hs)]
    exact mul_le_mul_of_nonneg_left (gk_bound hs.1.le (le_of_lt hx)) (wt_pos hs).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact ((gk_hasDerivAt hs.1.le le_rfl).const_mul _).continuousAt.continuousWithinAt

lemma ell_zero_pos : 0 < ell 0 := by
  have h0 : ∀ s, gk s 0 = 1 := fun s => by
    simp [gk, d, alpha]
  have e : ell 0 = ∫ s in (0 : ℝ)..1, wt s := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ell]
    simp only [h0, mul_one]
  rw [e]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 wt_integrable)
    (fun s hs => wt_pos hs) zero_lt_one

/-! ## `ℓ = j ⋆ k` -/

/-- The Abel kernel. -/
noncomputable def jk (z : ℝ) : ℝ := Real.exp (-z) * (1 - Real.exp (-z)) ^ (-(4 / 5) : ℝ)

/-- The kernel of `T_B`. -/
noncomputable def kk (y : ℝ) : ℝ := b (Real.exp y - 1)

lemma jk_measurable : Measurable jk := by unfold jk; fun_prop

lemma kk_measurable : Measurable kk := by
  have := measurable_b'
  unfold kk; fun_prop

lemma expneg_deriv (z : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
  simpa using (hasDerivAt_id z).neg.exp

lemma expneg_image : (fun z : ℝ => Real.exp (-z)) '' Ioi 0 = Ioo 0 1 := by
  ext t; constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 hz)⟩
  · intro ht
    refine ⟨-Real.log t, ?_, ?_⟩
    · exact mem_Ioi.2 (neg_pos.2 (Real.log_neg ht.1 ht.2))
    · simp only [neg_neg]; exact Real.exp_log ht.1

lemma expneg_inj (S : Set ℝ) : InjOn (fun z : ℝ => Real.exp (-z)) S := fun _ _ _ _ h =>
  neg_injective (Real.exp_injective h)

/-- Substitution `t = e^{-z}`. -/
lemma subst_expneg (g : ℝ → ℂ) :
    (IntegrableOn g (Ioo 0 1) ↔ IntegrableOn (fun z => Real.exp (-z) • g (Real.exp (-z))) (Ioi 0)) ∧
      ∫ t in Ioo (0 : ℝ) 1, g t = ∫ z in Ioi (0 : ℝ), Real.exp (-z) • g (Real.exp (-z)) := by
  have hd : ∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z))
    (Ioi 0) z := fun z _ => (expneg_deriv z).hasDerivWithinAt
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    (expneg_inj _) g
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd (expneg_inj _) g
  rw [expneg_image] at h1 h2
  simp only [abs_neg, abs_of_pos (Real.exp_pos _)] at h1 h2
  exact ⟨h1, h2⟩

/-- The symbol of `j` is a Beta function. -/
lemma jk_laplace {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun z : ℝ => (jk z : ℂ) * Complex.exp (-(s * z))) (Ioi 0) ∧
      ∫ z in Ioi (0 : ℝ), (jk z : ℂ) * Complex.exp (-(s * z)) =
        Complex.betaIntegral (s + 1) ((1 / 5 : ℝ) : ℂ) := by
  have h := subst_expneg fun x : ℝ =>
    (x : ℂ) ^ (s + 1 - 1) * (1 - (x : ℂ)) ^ (((1 / 5 : ℝ) : ℂ) - 1)
  have e : ∀ z ∈ Ioi (0 : ℝ), Real.exp (-z) • (((Real.exp (-z) : ℝ) : ℂ) ^ (s + 1 - 1) *
      (1 - ((Real.exp (-z) : ℝ) : ℂ)) ^ (((1 / 5 : ℝ) : ℂ) - 1)) =
        (jk z : ℂ) * Complex.exp (-(s * z)) := fun z hz => by
    have h1 : 0 ≤ 1 - Real.exp (-z) := by
      linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt hz))]
    rw [show (1 : ℂ) - ((Real.exp (-z) : ℝ) : ℂ) = ((1 - Real.exp (-z) : ℝ) : ℂ) by push_cast; ring,
      show (((1 / 5 : ℝ) : ℂ) - 1) = ((-(4 / 5) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow h1, add_sub_cancel_right,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, jk, Complex.real_smul,
      show ((-z : ℝ) : ℂ) * s = -(s * z) by push_cast; ring]
    push_cast; ring
  have hc := Complex.betaIntegral_convergent (u := s + 1) (v := ((1 / 5 : ℝ) : ℂ))
    (by simp; linarith) (by rw [Complex.ofReal_re]; norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hc
  refine ⟨(h.1.1 hc).congr_fun e measurableSet_Ioi, ?_⟩
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, h.2]
  exact (setIntegral_congr_fun measurableSet_Ioi e).symm

lemma jk_integrable : IntegrableOn jk (Ioi 0) := by
  have h := (jk_laplace (s := 0) (by simp)).1
  simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one] at h
  exact h.re

lemma kk_integrable : IntegrableOn kk (Ioi 0) := by
  have h := (Kernels.subst_exp fun r => ((b r / (1 + r) : ℝ) : ℂ)).1.1 b_div_integrable.ofReal
  have h2 := h.re
  refine IntegrableOn.congr_fun h2 (fun y _ => ?_) measurableSet_Ioi
  have : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  change (Real.exp y • ((b (Real.exp y - 1) / (1 + (Real.exp y - 1)) : ℝ) : ℂ)).re = _
  rw [Complex.smul_re, Complex.ofReal_re, kk, add_sub_cancel, smul_eq_mul]; field_simp

/-- `ℓ(u) = ∫_0^u j(z) k(u-z) dz`. -/
lemma ell_eq_conv {u : ℝ} (hu : 0 < u) : ell u = ∫ z in Ioo (0 : ℝ) u, jk z * kk (u - z) := by
  set E := 1 - Real.exp (-u) with hE
  have hE0 : 0 < E := by have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu); linarith
  set φ : ℝ → ℝ := fun z => (Real.exp (-z) - Real.exp (-u)) / E with hφ
  have hd : ∀ z ∈ Ioo (0 : ℝ) u, HasDerivWithinAt φ (-Real.exp (-z) / E) (Ioo 0 u) z :=
    fun z _ => (((expneg_deriv z).sub_const _).div_const E).hasDerivWithinAt
  have hinj : InjOn φ (Ioo 0 u) := fun x hx y hy h => by
    have h : (Real.exp (-x) - Real.exp (-u)) / E = (Real.exp (-y) - Real.exp (-u)) / E := h
    rw [div_left_inj' hE0.ne', sub_left_inj] at h
    exact expneg_inj _ hx hy h
  have him : φ '' Ioo 0 u = Ioo 0 1 := by
    ext s; constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : Real.exp (-u) < Real.exp (-z) := Real.exp_lt_exp.2 (by linarith [hz.2])
      have h2 : Real.exp (-z) < 1 := Real.exp_lt_one_iff.2 (by linarith [hz.1])
      exact ⟨div_pos (by linarith) hE0, (div_lt_one hE0).2 (by linarith)⟩
    · intro hs
      have hp : 0 < Real.exp (-u) + s * E := by have := Real.exp_pos (-u); have := hs.1; positivity
      refine ⟨-Real.log (Real.exp (-u) + s * E), ⟨?_, ?_⟩, ?_⟩
      · exact neg_pos.2 (Real.log_neg hp (by nlinarith [hs.2]))
      · rw [neg_lt, Real.lt_log_iff_exp_lt hp]; nlinarith [hs.1]
      · simp only [hφ, neg_neg]; rw [Real.exp_log hp]; field_simp; ring
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj
    (fun s => wt s * gk s u)
  rw [him] at h
  rw [ell, h]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have hr : 0 < Real.exp (u - z) - 1 := by
    have := Real.one_lt_exp_iff.2 (sub_pos.2 hz.2); linarith
  have ha : 0 < 1 - Real.exp (-z) := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hz.1); linarith
  have e1 : 1 - φ z = (1 - Real.exp (-z)) / E := by simp only [hφ]; field_simp; ring
  have e2 : φ z = Real.exp (-u) * (Real.exp (u - z) - 1) / E := by
    simp only [hφ]; rw [mul_sub, ← Real.exp_add]; congr 2 <;> ring_nf
  have e3 : φ z * (Real.exp u - 1) = Real.exp (u - z) - 1 := by
    have : Real.exp u - 1 = Real.exp u * E := by
      rw [hE, mul_sub, ← Real.exp_add]; simp
    rw [e2, this, show Real.exp (-u) * (Real.exp (u - z) - 1) / E * (Real.exp u * E) =
      (Real.exp (-u) * Real.exp u) * (Real.exp (u - z) - 1) * (E / E) by ring, ← Real.exp_add,
      div_self hE0.ne']; simp
  have e4 : E ^ (-(4 / 5) : ℝ) * E ^ (-(1 / 5) : ℝ) = E⁻¹ := by
    rw [← Real.rpow_add hE0, ← Real.rpow_neg_one]; norm_num
  have e5 : Real.exp (-u) ^ (-(1 / 5) : ℝ) * Real.exp (-(u / 5)) = 1 := by
    rw [← Real.exp_mul, ← Real.exp_add, show -u * -(1 / 5) + -(u / 5) = 0 by ring, Real.exp_zero]
  have p1 : E ^ (-(4 / 5) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hE0 _).ne'
  have p2 : E ^ (-(1 / 5) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hE0 _).ne'
  change |-Real.exp (-z) / E| • (wt (φ z) * gk (φ z) u) = jk z * kk (u - z)
  rw [abs_div, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hE0, smul_eq_mul, wt, gk, e3, e1, e2,
    Real.div_rpow ha.le hE0.le, Real.div_rpow (by positivity) hE0.le,
    Real.mul_rpow (Real.exp_pos _).le hr.le, jk, kk, b, alpha,
    show (9 / 5 - 2 : ℝ) = -(1 / 5) by norm_num]
  calc _ = Real.exp (-z) * (1 - Real.exp (-z)) ^ (-(4 / 5) : ℝ) *
        ((Real.exp (u - z) - 1) ^ (-(1 / 5) : ℝ) / d (Real.exp (u - z) - 1)) *
        (Real.exp (-u) ^ (-(1 / 5) : ℝ) * Real.exp (-(u / 5))) *
        (E⁻¹ / (E ^ (-(4 / 5) : ℝ) * E ^ (-(1 / 5) : ℝ))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [e5, e4, div_self (inv_ne_zero hE0.ne'), mul_one, mul_one]

/-- Pairing `ℓ` with a bounded function, by Fubini. -/
lemma ell_pair {q : ℝ → ℂ} (hq : Measurable q) {B : ℝ} (hB : ∀ u, ‖q u‖ ≤ B) :
    ∫ u in Ioi (0 : ℝ), (ell u : ℂ) * q u =
      ∫ z in Ioi (0 : ℝ), (jk z : ℂ) * ∫ y in Ioi (0 : ℝ), (kk y : ℂ) * q (z + y) := by
  set J : ℝ → ℝ := (Ioi (0 : ℝ)).indicator jk with hJ
  set K : ℝ → ℝ := (Ioi (0 : ℝ)).indicator kk with hK
  have hJi : Integrable J := (integrable_indicator_iff measurableSet_Ioi).2 jk_integrable
  have hKi : Integrable K := (integrable_indicator_iff measurableSet_Ioi).2 kk_integrable
  have hconv : Integrable (fun p : ℝ × ℝ => J p.2 * K (p.1 - p.2)) (volume.prod volume) :=
    hJi.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hKi
  have hI : Integrable (Function.uncurry fun u z : ℝ => ((J z * K (u - z) : ℝ) : ℂ) * q u)
      (volume.prod volume) :=
    hconv.ofReal.mul_bdd (c := B) (hq.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun p => hB p.1)
  have hswap := integral_integral_swap hI
  have hL : ∀ u : ℝ, ∫ z, ((J z * K (u - z) : ℝ) : ℂ) * q u =
      (Ioi (0 : ℝ)).indicator (fun u => (ell u : ℂ) * q u) u := fun u => by
    rw [integral_mul_const, integral_complex_ofReal]
    by_cases hu : 0 < u
    · rw [indicator_of_mem (mem_Ioi.2 hu), ell_eq_conv hu, ← integral_indicator measurableSet_Ioo]
      congr 3; ext z
      by_cases h1 : 0 < z <;> by_cases h2 : z < u <;> simp [hJ, hK, indicator, h1, h2]
    · rw [indicator_of_notMem (by simpa using hu)]
      have : ∀ z, J z * K (u - z) = 0 := fun z => by
        by_cases h1 : 0 < z
        · have h2 : ¬ z < u := by linarith
          simp [hK, h2]
        · simp [hJ, h1]
      simp [this]
  have hR : ∀ z : ℝ, ∫ u, ((J z * K (u - z) : ℝ) : ℂ) * q u =
      (Ioi (0 : ℝ)).indicator
        (fun z => (jk z : ℂ) * ∫ y in Ioi (0 : ℝ), (kk y : ℂ) * q (z + y)) z := fun z => by
    have e1 : ∫ u, ((J z * K (u - z) : ℝ) : ℂ) * q u = (J z : ℂ) * ∫ u, (K (u - z) : ℂ) * q u := by
      rw [← integral_const_mul]; congr 1; ext u; push_cast; ring
    have e2 : ∫ u, (K (u - z) : ℂ) * q u = ∫ y in Ioi (0 : ℝ), (kk y : ℂ) * q (z + y) := by
      rw [← integral_indicator measurableSet_Ioi,
        ← integral_sub_right_eq_self ((Ioi (0 : ℝ)).indicator _) z]
      congr 1; ext u
      by_cases h : z < u <;> simp [hK, indicator, h]
    rw [e1, e2]
    by_cases hz : 0 < z <;> simp [hJ, indicator, hz]
  simp only [hL, hR] at hswap
  rwa [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi] at hswap

/-- Integration by parts: `ℓ(0) Q(0) + ∫ ℓ' Q = ∫ j(z) ∫ k(y) q(z+y) dy dz` when `Q' = -q`. -/
lemma ell_parts {q Q : ℝ → ℂ} (hq : Measurable q) {B : ℝ} (hB : ∀ u, ‖q u‖ ≤ B)
    (hqi : IntegrableOn q (Ioi 0)) (hQi : IntegrableOn Q (Ioi 0))
    (hQ : ∀ u, 0 < u → HasDerivAt Q (-q u) u) {Q0 : ℂ} (h0 : Tendsto Q (𝓝[>] 0) (𝓝 Q0))
    (hinf : Tendsto Q atTop (𝓝 0)) :
    (ell 0 : ℂ) * Q0 + ∫ u in Ioi (0 : ℝ), ((deriv ell u : ℝ) : ℂ) * Q u =
      ∫ z in Ioi (0 : ℝ), (jk z : ℂ) * ∫ y in Ioi (0 : ℝ), (kk y : ℂ) * q (z + y) := by
  rw [← ell_pair hq hB]
  have hcont : ContinuousOn ell (Ioi 0) := fun u hu =>
    (ell_hasDerivAt hu).continuousAt.continuousWithinAt
  have hb1 : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖((ell u : ℝ) : ℂ)‖ ≤ wmass * 3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Complex.norm_real]; exact ell_bound (le_of_lt hu)
  have hb2 : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖((deriv ell u : ℝ) : ℂ)‖ ≤ wmass * 1003 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Complex.norm_real]; exact ell'_bound hu
  have m1 : AEStronglyMeasurable (fun u => ((ell u : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.comp_continuousOn hcont).aestronglyMeasurable measurableSet_Ioi
  have m2 : AEStronglyMeasurable (fun u => ((deriv ell u : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
    (Complex.measurable_ofReal.comp (measurable_deriv ell)).aestronglyMeasurable
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (u := fun u => ((ell u : ℝ) : ℂ))
    (u' := fun u => ((deriv ell u : ℝ) : ℂ)) (v := Q) (v' := fun u => -q u)
    (a' := (ell 0 : ℂ) * Q0) (b' := 0)
    (fun u hu => by
      have := ell_hasDerivAt hu
      rw [← this.deriv] at this
      exact this.ofReal_comp) (fun u hu => hQ u hu)
    (hqi.neg.bdd_mul m1 hb1) (hQi.bdd_mul m2 hb2)
    (((Complex.continuous_ofReal.tendsto _).comp ell_tendsto).mul h0)
    (by
      refine squeeze_zero_norm' (a := fun u => wmass * 3 * ‖Q u‖) ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with u hu
        rw [Pi.mul_apply, norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (ell_bound hu) (norm_nonneg _)
      · simpa using hinf.norm.const_mul (wmass * 3))
  simp only [mul_neg, integral_neg, zero_sub] at h
  linear_combination h

end AIM397.BridgeS4
