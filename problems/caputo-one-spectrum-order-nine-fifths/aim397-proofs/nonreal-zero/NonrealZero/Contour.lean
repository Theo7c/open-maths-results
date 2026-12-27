import NonrealZero.GammaLaplace
import NonrealZero.Rect
import NonrealZero.Strip

/-! Lemma 2.2: `N_B = M + R + ε` with an explicit bound for `ε`. -/

open MeasureTheory Set Filter Topology

namespace AIM397.NonrealZero

/-! ### The segment from `0` to `-iπ/2` -/

lemma sinc_half {s : ℝ} (h0 : 0 < s) (h1 : s ≤ Real.pi / 2) :
    0 < Real.sin (s / 2) / (s / 2) ∧ Real.sin (s / 2) / (s / 2) ≤ 1 ∧
      1 - s ^ 2 / 24 ≤ Real.sin (s / 2) / (s / 2) := by
  have hs : 0 < s / 2 := by linarith
  have hsin : 0 < Real.sin (s / 2) := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_pos])
  refine ⟨div_pos hsin hs, (div_le_one hs).2 (Real.sin_le hs.le), ?_⟩
  rw [le_div_iff₀ hs]
  have := Real.sin_gt_sub_cube hs
  nlinarith

lemma q_pow_bound {s : ℝ} (h0 : 0 < s) (h1 : s ≤ Real.pi / 2) :
    |(Real.sin (s / 2) / (s / 2)) ^ (-(1 / 5) : ℝ) - 1| ≤ s ^ 2 / 90 := by
  obtain ⟨hq0, hq1, hq⟩ := sinc_half h0 h1
  set q := Real.sin (s / 2) / (s / 2)
  have hs2 : s ^ 2 ≤ 2.4675 := by nlinarith [Real.pi_lt_d6]
  have hs0 : 0 < s ^ 2 := by positivity
  have h2 : 1 ≤ q ^ (-(1 / 5) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq0 hq1 (by norm_num)
  rw [abs_of_nonneg (by linarith)]
  suffices h : q ^ (-(1 / 5) : ℝ) ≤ 1 + s ^ 2 / 90 by linarith
  set t := s ^ 2
  have h3 : 1 ≤ q * (1 + t / 90) ^ 5 := by
    have h4 : (1 : ℝ) + 5 * (t / 90) ≤ (1 + t / 90) ^ 5 := by
      nlinarith [pow_pos hs0 2, pow_pos hs0 3, pow_pos hs0 4, pow_pos hs0 5]
    have h5 : 0 ≤ 1 - t / 24 := by linarith
    calc (1 : ℝ) ≤ (1 - t / 24) * (1 + 5 * (t / 90)) := by nlinarith
      _ ≤ q * (1 + t / 90) ^ 5 := by gcongr
  have h6 : (1 + t / 90) = ((1 + t / 90) ^ 5) ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [Real.rpow_neg hq0.le, ← Real.inv_rpow hq0.le, h6]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rwa [inv_le_iff_one_le_mul₀' hq0]

lemma rr_seg {s : ℝ} (h0 : 0 < s) : rr (((-s : ℝ) : ℂ) * Complex.I) / (((-s : ℝ) : ℂ) * Complex.I) =
    ((Real.sin (s / 2) / (s / 2) : ℝ) : ℂ) * Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I) := by
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have hI := Complex.I_ne_zero
  have h := Complex.two_sin ((s / 2 : ℝ) : ℂ)
  have e1 : Complex.exp (((-s : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I) * Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; push_cast; simp
  have e3 : Complex.exp (-((s / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
  rw [e3] at h
  rw [div_eq_iff (mul_ne_zero (by push_cast; exact neg_ne_zero.2 hs) hI), rr, e1,
    Complex.ofReal_div, Complex.ofReal_sin]
  have h' : Complex.sin ((s / 2 : ℝ) : ℂ) = (Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 := by
    rw [← h]; ring
  rw [h']
  generalize Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I) = A at e2 ⊢
  generalize Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I) = B at e2 ⊢
  push_cast
  field_simp
  linear_combination (A ^ 2 - A * B) * Complex.I_sq + e2

lemma seg_bound (P : ℂ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ Real.pi / 2) :
    ‖DD P (((-s : ℝ) : ℂ) * Complex.I)‖ ≤
      G * (s ^ (13 / 5 - 1 : ℝ) * Real.exp (-(P.im * s))) +
        (1 / 90) * (s ^ (14 / 5 - 1 : ℝ) * Real.exp (-(P.im * s))) := by
  have hπ := Real.pi_pos
  have hG := G_bounds
  obtain ⟨hq0, hq1, _⟩ := sinc_half h0 h1
  have hqb := q_pow_bound h0 h1
  have hrs := rr_seg h0
  set y : ℂ := ((-s : ℝ) : ℂ) * Complex.I with hy
  set q := Real.sin (s / 2) / (s / 2)
  have yre : y.re = 0 := by simp [hy]
  have yim : y.im = -s := by simp [hy]
  have ynorm : ‖y‖ = s := by rw [hy]; simp [abs_of_pos h0]
  have hst : Strip y := ⟨yre.ge, by rw [yim]; linarith, by rw [yim]; linarith, fun h => by
    rw [h] at ynorm; simp at ynorm; linarith⟩
  have hre : 0 < (rr y / y).re := by
    rw [hrs, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hq0 (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  -- `Q = q^{-1/5}`
  have hQ : QQ y = ((q ^ (-(1 / 5) : ℝ) : ℝ) : ℂ) := by
    have e15 : (-(1 / 5) : ℂ) = ((-(1 / 5) : ℝ) : ℂ) := by push_cast; rfl
    have hl : Complex.log (Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I)) =
        ((-(s / 2) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.log_exp] <;> simp <;> linarith
    rw [QQ, hrs, Complex.ofReal_cpow hq0.le, ← e15, Complex.cpow_def_of_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hq0.ne') (Complex.exp_ne_zero _)),
      Complex.log_ofReal_mul hq0 (Complex.exp_ne_zero _), hl,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hq0.ne'), ← Complex.exp_add,
      Complex.ofReal_log hq0.le, hy]
    congr 1; push_cast; ring
  -- `|r| ≤ s`
  have hrn : ‖rr y‖ ≤ s := by
    have : ‖rr y / y‖ = q := by
      rw [hrs, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hq0.le]
    rw [norm_div, ynorm, div_eq_iff h0.ne'] at this
    rw [this]; nlinarith
  have hsec : (ww y).re ≤ 0 := by
    have hsinpos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hcosn : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
    refine sector_re ?_ (rr_im_neg hst.2.1 (by rw [yim]; linarith)) ?_
    · rw [rr_re, yre, yim, Real.exp_zero, one_mul]; linarith [Real.cos_le_one (-s)]
    · rw [rr_re, rr_im, yre, yim, Real.exp_zero, one_mul, one_mul, Real.cos_neg, Real.sin_neg]
      nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_le_one s, Real.cos_le_one s]
  obtain ⟨p1, -, p3⟩ := quad_bounds hsec
  change 1 ≤ ‖phi y‖ at p1
  change ‖ww y - G‖ ≤ G * ‖phi y‖ at p3
  have hphi0 : phi y ≠ 0 := norm_pos_iff.1 (by linarith)
  have hwn : ‖ww y‖ ≤ s ^ (9 / 5 : ℝ) := by
    rw [norm_ww]; exact Real.rpow_le_rpow (norm_nonneg _) hrn (by norm_num)
  have hmain : ‖QQ y / phi y - 1‖ ≤ s ^ 2 / 90 + G * s ^ (9 / 5 : ℝ) := by
    have e : QQ y / phi y - 1 = ((QQ y - 1) - ww y * (ww y - G)) / phi y := by
      have : ww y * (ww y - G) = phi y - 1 := by rw [phi]; ring
      rw [this]; field_simp; ring
    rw [e, norm_div, div_le_iff₀ (by linarith)]
    have hQn : ‖QQ y - 1‖ ≤ s ^ 2 / 90 := by
      rw [hQ, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]; exact hqb
    calc _ ≤ ‖QQ y - 1‖ + ‖ww y * (ww y - G)‖ := norm_sub_le _ _
      _ ≤ s ^ 2 / 90 + s ^ (9 / 5 : ℝ) * (G * ‖phi y‖) := by
        rw [norm_mul]; gcongr
      _ ≤ s ^ 2 / 90 * ‖phi y‖ + s ^ (9 / 5 : ℝ) * (G * ‖phi y‖) := by
        gcongr; exact le_mul_of_one_le_right (by positivity) p1
      _ = _ := by ring
  rw [DD_factor P hst hre, norm_mul, norm_mdl, yre, yim, ynorm]
  have e1 : s ^ (13 / 5 - 1 : ℝ) = s ^ (-(1 / 5) : ℝ) * s ^ (9 / 5 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have e2 : s ^ (14 / 5 - 1 : ℝ) = s ^ (-(1 / 5) : ℝ) * s ^ 2 := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add h0]; norm_num
  rw [e1, e2, show -((P.re - 9 / 10) * 0 - P.im * -s) = -(P.im * s) by ring]
  calc _ ≤ Real.exp (-(P.im * s)) * s ^ (-(1 / 5) : ℝ) * (s ^ 2 / 90 + G * s ^ (9 / 5 : ℝ)) := by
        gcongr
    _ = _ := by ring

/-- The error coming from the segment. -/
noncomputable def segErr (τ : ℝ) : ℝ :=
  G * ((1 / τ) ^ (13 / 5 : ℝ) * Real.Gamma (13 / 5)) +
    (1 / 90) * ((1 / τ) ^ (14 / 5 : ℝ) * Real.Gamma (14 / 5))

lemma left_side (P : ℂ) (hτ : 0 < P.im) :
    ‖∫ y : ℝ in (-(Real.pi / 2))..0, DD P (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ segErr P.im := by
  have hπ := Real.pi_pos
  have hG := G_bounds
  have e : (∫ y : ℝ in (-(Real.pi / 2))..0, DD P (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ s : ℝ in (0 : ℝ)..(Real.pi / 2), DD P (((-s : ℝ) : ℂ) * Complex.I) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi / 2)
      (fun y : ℝ => DD P (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    rw [neg_zero] at this
    rw [← this]; simp
  set g : ℝ → ℝ := fun s => G * (s ^ (13 / 5 - 1 : ℝ) * Real.exp (-(P.im * s))) +
        (1 / 90) * (s ^ (14 / 5 - 1 : ℝ) * Real.exp (-(P.im * s))) with hg
  have i1 := (rpow_exp_integrable (s := 13 / 5 - 1) (by norm_num) hτ).const_mul G
  have i2 := (rpow_exp_integrable (s := 14 / 5 - 1) (by norm_num) hτ).const_mul (1 / 90)
  have hgi : IntegrableOn g (Ioi 0) := i1.add i2
  have hgI : ∫ s in Ioi (0 : ℝ), g s = segErr P.im := by
    rw [hg, integral_add i1 i2, integral_const_mul, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hτ,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hτ, segErr]
  rw [e, ← hgI, intervalIntegral.integral_of_le (by linarith)]
  refine (norm_integral_le_of_norm_le (hgi.mono_set Ioc_subset_Ioi_self) ?_).trans ?_
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_
    exact seg_bound P hs.1 hs.2
  · refine setIntegral_mono_set hgi ?_ Ioc_subset_Ioi_self.eventuallyLE
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    have hs : (0 : ℝ) < s := hs
    have : 0 < G := by linarith
    simp only [hg, Pi.zero_apply]; positivity

/-! ### The horizontal part `y = u - iπ/2` -/

lemma bottom_bound {P : ℂ} (hσ : 1 ≤ P.re) {u : ℝ} (hu : 0 ≤ u) :
    ‖DD P ((u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.exp (-(P.im * (Real.pi / 2))) *
        (Real.exp (-(19 / 5) * u) + Real.exp (-(P.re - 9 / 10) * u)) := by
  have hπ := Real.pi_gt_three
  set y : ℂ := (u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I with hy
  have yre : y.re = u := by simp [hy]
  have yim : y.im = -(Real.pi / 2) := by simp [hy]
  have hrre : (rr y).re = -1 := by rw [rr_re, yim]; simp
  have hrim : (rr y).im = -Real.exp u := by rw [rr_im, yim, yre]; simp
  have hrn : Real.exp u ≤ ‖rr y‖ := by
    have := Complex.abs_im_le_norm (rr y)
    rwa [hrim, abs_neg, abs_of_pos (Real.exp_pos u)] at this
  have hrpos : 0 < ‖rr y‖ := (Real.exp_pos u).trans_le hrn
  have hyn : 1 ≤ ‖y‖ := by
    have := Complex.abs_im_le_norm y
    rw [yim, abs_neg, abs_of_pos (by linarith)] at this
    linarith
  have hsec : (ww y).re ≤ 0 := by
    refine sector_re (by rw [hrre]; norm_num) (by rw [hrim]; linarith [Real.exp_pos u]) ?_
    rw [hrre, hrim]; linarith [Real.one_le_exp hu]
  obtain ⟨-, p2, -⟩ := quad_bounds hsec
  change ‖ww y‖ ^ 2 ≤ ‖phi y‖ at p2
  have hw2 : ‖ww y‖ ^ 2 = ‖rr y‖ ^ (18 / 5 : ℝ) := by
    rw [norm_ww, ← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]; norm_num
  rw [hw2] at p2
  have hp0 : 0 < ‖rr y‖ ^ (18 / 5 : ℝ) := Real.rpow_pos_of_pos hrpos _
  have b1 : ‖num P y / phi y‖ ≤ Real.exp (-(P.im * (Real.pi / 2))) * Real.exp (-(19 / 5) * u) := by
    rw [norm_div, norm_num, yre, yim]
    have c1 : Real.exp (-((P.re - 1) * u - P.im * -(Real.pi / 2))) ≤
        Real.exp (-(P.im * (Real.pi / 2))) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (by linarith : 0 ≤ P.re - 1) hu]
    have c2 : ‖rr y‖ ^ (-(1 / 5) : ℝ) / ‖phi y‖ ≤ Real.exp (-(19 / 5) * u) := by
      calc _ ≤ ‖rr y‖ ^ (-(1 / 5) : ℝ) / ‖rr y‖ ^ (18 / 5 : ℝ) := by gcongr
        _ = ‖rr y‖ ^ (-(19 / 5) : ℝ) := by rw [← Real.rpow_sub hrpos]; norm_num
        _ ≤ Real.exp u ^ (-(19 / 5) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos u) hrn (by norm_num)
        _ = _ := by rw [← Real.exp_mul]; congr 1; ring
    rw [mul_div_assoc]; gcongr
  have b2 : ‖mdl P y‖ ≤ Real.exp (-(P.im * (Real.pi / 2))) * Real.exp (-(P.re - 9 / 10) * u) := by
    rw [norm_mdl, yre, yim, ← Real.exp_add]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos hyn (by norm_num))).trans (le_of_eq ?_)
    congr 1; ring
  rw [DD, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add b1 b2)

lemma bottom_side {P : ℂ} (hσ : 1 ≤ P.re) {T : ℝ} (hT : 0 ≤ T) :
    ‖∫ x : ℝ in (0 : ℝ)..T, DD P ((x : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ≤
      (5 / 19 + 1 / (P.re - 9 / 10)) * Real.exp (-(P.im * (Real.pi / 2))) := by
  have a1 : (-(19 / 5) : ℝ) < 0 := by norm_num
  have a2 : -(P.re - 9 / 10) < 0 := by linarith
  have i1 := integrableOn_exp_mul_Ioi a1 0
  have i2 := integrableOn_exp_mul_Ioi a2 0
  have hgi : IntegrableOn (fun u : ℝ => Real.exp (-(P.im * (Real.pi / 2))) *
      (Real.exp (-(19 / 5) * u) + Real.exp (-(P.re - 9 / 10) * u))) (Ioi 0) :=
    (i1.add i2).const_mul (Real.exp (-(P.im * (Real.pi / 2))))
  have hgI : ∫ u in Ioi (0 : ℝ), Real.exp (-(P.im * (Real.pi / 2))) *
      (Real.exp (-(19 / 5) * u) + Real.exp (-(P.re - 9 / 10) * u)) =
      (5 / 19 + 1 / (P.re - 9 / 10)) * Real.exp (-(P.im * (Real.pi / 2))) := by
    rw [integral_const_mul, integral_add i1 i2, integral_exp_mul_Ioi a1, integral_exp_mul_Ioi a2]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    ring
  rw [← hgI, intervalIntegral.integral_of_le hT]
  refine (norm_integral_le_of_norm_le (hgi.mono_set Ioc_subset_Ioi_self) ?_).trans ?_
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_
    exact bottom_bound hσ hs.1.le
  · refine setIntegral_mono_set hgi ?_ Ioc_subset_Ioi_self.eventuallyLE
    refine Eventually.of_forall fun s => ?_
    simp only [Pi.zero_apply]; positivity

/-! ### The far vertical side -/

lemma right_bound {P : ℂ} (hσ : 1 ≤ P.re) (hτ : 0 < P.im) {T t : ℝ} (hT : 2 ≤ T)
    (h2 : t ≤ 0) :
    ‖DD P ((T : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 * T ^ (-(1 / 5) : ℝ) := by
  have hG := G_bounds
  set y : ℂ := (T : ℂ) + (t : ℂ) * Complex.I with hy
  have yre : y.re = T := by simp [hy]
  have yim : y.im = t := by simp [hy]
  have hT0 : 0 < T := by linarith
  have hrn : T ≤ ‖rr y‖ := by
    have := norm_sub_norm_le (Complex.exp y) 1
    rw [Complex.norm_exp, norm_one, yre] at this
    linarith [Real.add_one_le_exp T, show ‖Complex.exp y - 1‖ = ‖rr y‖ from rfl]
  have hyn : T ≤ ‖y‖ := by
    have := Complex.abs_re_le_norm y
    rwa [yre, abs_of_pos hT0] at this
  have hw : 3 ≤ ‖ww y‖ := by
    rw [norm_ww]
    calc (3 : ℝ) ≤ 2 ^ (9 / 5 : ℝ) := by
          have : (3 : ℝ) = (3 ^ 5) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [this, show (9 / 5 : ℝ) = (9 : ℕ) * (1 / 5) by norm_num, Real.rpow_mul (by norm_num),
            Real.rpow_natCast]
          exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hphi : 1 ≤ ‖phi y‖ := by
    have e : phi y = ww y * (ww y - G) + 1 := by rw [phi]; ring
    have h3 : ‖ww y‖ - G ≤ ‖ww y - G‖ := by
      have := norm_sub_norm_le (ww y) (G : ℂ)
      rwa [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    have h4 : ‖ww y * (ww y - G)‖ - 1 ≤ ‖phi y‖ := by
      have := norm_sub_norm_le (ww y * (ww y - G)) (-1)
      rwa [sub_neg_eq_add, ← e, norm_neg, norm_one] at this
    rw [norm_mul] at h4
    nlinarith
  have b1 : ‖num P y / phi y‖ ≤ T ^ (-(1 / 5) : ℝ) := by
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) hphi).trans ?_
    rw [norm_num, yre, yim]
    calc _ ≤ 1 * ‖rr y‖ ^ (-(1 / 5) : ℝ) := by
          gcongr; apply Real.exp_le_one_iff.2; nlinarith
      _ ≤ _ := by
        rw [one_mul]; exact Real.rpow_le_rpow_of_nonpos hT0 hrn (by norm_num)
  have b2 : ‖mdl P y‖ ≤ T ^ (-(1 / 5) : ℝ) := by
    rw [norm_mdl, yre, yim]
    calc _ ≤ 1 * ‖y‖ ^ (-(1 / 5) : ℝ) := by
          gcongr; apply Real.exp_le_one_iff.2; nlinarith
      _ ≤ _ := by
        rw [one_mul]; exact Real.rpow_le_rpow_of_nonpos hT0 hyn (by norm_num)
  rw [DD]
  linarith [norm_sub_le (num P y / phi y) (mdl P y)]

lemma right_side {P : ℂ} (hσ : 1 ≤ P.re) (hτ : 0 < P.im) {T : ℝ} (hT : 2 ≤ T) :
    ‖∫ y : ℝ in (-(Real.pi / 2))..0, DD P (((T : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.pi * T ^ (-(1 / 5) : ℝ) := by
  have hπ := Real.pi_pos
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(Real.pi / 2)) (b := 0)
    (f := fun y : ℝ => DD P (((T : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    (C := 2 * T ^ (-(1 / 5) : ℝ)) (fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      exact right_bound hσ hτ hT ht.2)
  refine h.trans (le_of_eq ?_)
  rw [sub_neg_eq_add, zero_add, abs_of_pos (by linarith)]; ring

/-! ### The real half-line -/

lemma image_exp : (fun u : ℝ => Real.exp u - 1) '' Ioi 0 = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    have : 1 < Real.exp u := Real.one_lt_exp_iff.2 hu
    simpa using this
  · intro hr
    have hr : (0 : ℝ) < r := hr
    refine ⟨Real.log (1 + r), Real.log_pos (by linarith), ?_⟩
    simp only [Real.exp_log (by linarith : 0 < 1 + r)]; ring

lemma num_real (P : ℂ) {u : ℝ} (hu : 0 < u) :
    |Real.exp u| • ((b (Real.exp u - 1) : ℂ) * (1 + ((Real.exp u - 1 : ℝ) : ℂ)) ^ (-P)) =
      num P u / phi u := by
  have hr : 0 < Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.2 hu]
  have hrr : rr (u : ℂ) = ((Real.exp u - 1 : ℝ) : ℂ) := by rw [rr]; push_cast; rfl
  have hphi : phi (u : ℂ) = ((d (Real.exp u - 1) : ℝ) : ℂ) := by
    rw [phi, ww, hrr, d_eq hr.le]
    push_cast [Complex.ofReal_cpow hr.le]
    rfl
  have h1 : (1 + ((Real.exp u - 1 : ℝ) : ℂ)) ^ (-P) = Complex.exp (-(P * u)) := by
    rw [show (1 + ((Real.exp u - 1 : ℝ) : ℂ)) = ((Real.exp u : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
    congr 1; ring
  rw [h1, b, hphi, num, hrr, abs_of_pos (Real.exp_pos u), Complex.real_smul, alpha,
    show (9 / 5 - 2 : ℝ) = -(1 / 5) by norm_num]
  push_cast [Complex.ofReal_cpow hr.le]
  ring

lemma N_B_laplace {P : ℂ} (hσ : 0 ≤ P.re) :
    IntegrableOn (fun u : ℝ => num P u / phi u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), num P u / phi u = N_B P := by
  have hd : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ => Real.exp u - 1) (Real.exp u) (Ioi 0) u :=
    fun u _ => ((Real.hasDerivAt_exp u).sub_const 1).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => Real.exp u - 1) (Ioi 0) := fun a _ c _ h =>
    Real.exp_injective (sub_left_inj.1 h)
  have hint := N_B_integrable hσ
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj
    (fun r : ℝ => (b r : ℂ) * (1 + (r : ℂ)) ^ (-P))
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj
    (fun r : ℝ => (b r : ℂ) * (1 + (r : ℂ)) ^ (-P))
  rw [image_exp] at h1 h2
  refine ⟨(h1.1 hint).congr_fun (fun u hu => num_real P hu) measurableSet_Ioi, ?_⟩
  rw [N_B, h2]
  exact (setIntegral_congr_fun measurableSet_Ioi fun u hu => num_real P hu).symm

lemma mdl_laplace {P : ℂ} (hσ : 9 / 10 < P.re) :
    IntegrableOn (fun u : ℝ => mdl P u) (Ioi 0) ∧ ∫ u in Ioi (0 : ℝ), mdl P u = M P := by
  have hz : 0 < (P - 9 / 10).re := by
    have h : (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.sub_re, Complex.ofReal_re]; linarith
  have e : ∀ u : ℝ, mdl P u =
      (u : ℂ) ^ (((4 / 5 : ℝ) : ℂ) - 1) * Complex.exp (-((P - 9 / 10) * u)) := fun u => by
    rw [mdl, mul_comm]; congr 2; push_cast; norm_num
  simp only [e]
  refine ⟨laplace_integrable (by norm_num) hz, ?_⟩
  rw [laplace_cpow (by norm_num) hz, M]
  push_cast; rfl

/-! ### The decomposition -/

/-- The bound for the remainder in Lemma 2.2.  The exponentially small term has
`1/(σ - 9/10)` where the paper has `1/τ`; see `README.md`. -/
noncomputable def epsBar (σ τ : ℝ) : ℝ :=
  segErr τ + (5 / 19 + 1 / (σ - 9 / 10)) * Real.exp (-(τ * (Real.pi / 2)))

/-- **Lemma 2.2.**  `N_B(P) = M(P) + R(P) + ε(P)` with `|ε(P)| ≤ epsBar`. -/
theorem decomposition {P : ℂ} (hσ : 1 ≤ P.re) (hτ : 0 < P.im) :
    ‖N_B P - (M P + R P)‖ ≤ epsBar P.re P.im := by
  have hπ := Real.pi_pos
  obtain ⟨i1, e1⟩ := N_B_laplace (P := P) (by linarith)
  obtain ⟨i2, e2⟩ := mdl_laplace (P := P) (by linarith)
  have hDi : IntegrableOn (fun u : ℝ => DD P u) (Ioi 0) := i1.sub i2
  have hDI : ∫ u in Ioi (0 : ℝ), DD P u = N_B P - M P := by
    rw [← e1, ← e2, ← integral_sub i1 i2]; rfl
  have ht := intervalIntegral_tendsto_integral_Ioi 0 hDi tendsto_id
  rw [hDI] at ht
  have ht2 := (ht.sub_const (R P)).norm
  have hr0 : Tendsto (fun T : ℝ => epsBar P.re P.im + Real.pi * T ^ (-(1 / 5) : ℝ)) atTop
      (𝓝 (epsBar P.re P.im + Real.pi * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).const_mul _).const_add _
  rw [mul_zero, add_zero] at hr0
  have hgoal : N_B P - (M P + R P) = N_B P - M P - R P := by ring
  rw [hgoal]
  refine le_of_tendsto_of_tendsto ht2 hr0 ?_
  filter_upwards [eventually_ge_atTop (max 2 (ell + 1))] with T hT
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTl : ell < T := by linarith [(le_max_right 2 (ell + 1)).trans hT]
  obtain ⟨L, hL⟩ := DD_pole P
  have H := rect_residue (f := DD P) (T := T) (h := Real.pi / 2) (p := y1) (c := resid P) (L := L)
    (by rw [y1_re]; exact ell_pos) (by rw [y1_re]; exact hTl) (by rw [y1_im]; linarith)
    (by rw [y1_im]; linarith)
    (fun z h1 h2 hz => DD_cont P h1.1 h2.1 h2.2 hz)
    (fun z h1 h2 hz => DD_diff P ⟨h1.1.le, h2.1.le, h2.2.le, fun h => by
      have := h1.1; simp [h] at this⟩ hz) hL
  have hres := resid_eq P
  have htop : (∫ x : ℝ in (0 : ℝ)..T, DD P ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) =
      ∫ x : ℝ in (0 : ℝ)..T, DD P x := by simp
  rw [htop] at H
  have hb := bottom_side hσ (T := T) (by linarith)
  have hl := left_side P hτ
  have hr := right_side hσ hτ hT2
  set B := ∫ x : ℝ in (0 : ℝ)..T, DD P ((x : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)
  set Rt := ∫ y : ℝ in (-(Real.pi / 2))..0, DD P (((T : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  set Lf := ∫ y : ℝ in (-(Real.pi / 2))..0, DD P (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  have key : (∫ x : ℝ in (0 : ℝ)..T, DD P x) - R P = B + Complex.I * Rt - Complex.I * Lf := by
    linear_combination -H + hres
  simp only [id]
  rw [key]
  calc _ ≤ ‖B‖ + ‖Complex.I * Rt‖ + ‖Complex.I * Lf‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ‖B‖ + ‖Rt‖ + ‖Lf‖ := by simp
    _ ≤ _ := by rw [epsBar]; linarith

end AIM397.NonrealZero
