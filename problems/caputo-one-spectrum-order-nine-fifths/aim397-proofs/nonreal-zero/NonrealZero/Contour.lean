import NonrealZero.Sides

/-! Lemma 2.2: `N_B = M + R + ε` with an explicit bound for `ε`. -/

open MeasureTheory Set Filter Topology

namespace AIM397.NonrealZero

/-! ### The segment from `0` to `-iπ/2` -/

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

lemma seg_bound (P : ℂ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ Real.pi / 2) :
    ‖DD P (((-s : ℝ) : ℂ) * Complex.I)‖ ≤
      G * (s ^ (13 / 5 - 1 : ℝ) * Real.exp (-(P.im * s))) +
        (1 / 90) * (s ^ (14 / 5 - 1 : ℝ) * Real.exp (-(P.im * s))) := by
  have hπ := Real.pi_pos
  have hG := G_bounds
  obtain ⟨hq0, hq1, _⟩ := sinc_half h0 h1
  have hqb := q_pow_bound h0 h1
  have hrs := rr_seg h0
  obtain ⟨hrn, hsec⟩ := seg_geom h0 h1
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
    ‖∫ s : ℝ in (0 : ℝ)..(Real.pi / 2), DD P (((-s : ℝ) : ℂ) * Complex.I)‖ ≤ segErr P.im := by
  have hG : 0 < G := by linarith [G_bounds.1]
  set g : ℝ → ℝ := fun s => G * (s ^ (13 / 5 - 1 : ℝ) * Real.exp (-(P.im * s))) +
        (1 / 90) * (s ^ (14 / 5 - 1 : ℝ) * Real.exp (-(P.im * s))) with hg
  have i1 := (rpow_exp_integrable (s := 13 / 5 - 1) (by norm_num) hτ).const_mul G
  have i2 := (rpow_exp_integrable (s := 14 / 5 - 1) (by norm_num) hτ).const_mul (1 / 90)
  have hgi : IntegrableOn g (Ioi 0) := i1.add i2
  have hgI : ∫ s in Ioi (0 : ℝ), g s = segErr P.im := by
    rw [hg, integral_add i1 i2, integral_const_mul, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hτ,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hτ, segErr]
  rw [← hgI]
  exact norm_integral_le_Ioi (by positivity) hgi (fun s hs => by simp only [hg]; positivity)
    fun s h0 h1 => seg_bound P h0 h1

/-! ### The horizontal part `y = u - iπ/2` -/

lemma bottom_bound {P : ℂ} (hσ : 1 ≤ P.re) {u : ℝ} (hu : 0 ≤ u) :
    ‖DD P ((u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.exp (-(P.im * (Real.pi / 2))) *
        (Real.exp (-(19 / 5) * u) + Real.exp (-(P.re - 9 / 10) * u)) := by
  have hπ := Real.pi_gt_three
  set y : ℂ := (u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I with hy
  have yre : y.re = u := by simp [hy]
  have yim : y.im = -(Real.pi / 2) := by simp [hy]
  have hyn : 1 ≤ ‖y‖ := by
    have := Complex.abs_im_le_norm y
    rw [yim, abs_neg, abs_of_pos (by linarith)] at this
    linarith
  have b1 : ‖num P y / phi y‖ ≤ Real.exp (-(P.im * (Real.pi / 2))) * Real.exp (-(19 / 5) * u) := by
    rw [norm_div, norm_num, yre, yim]
    have c1 : Real.exp (-((P.re - 1) * u - P.im * -(Real.pi / 2))) ≤
        Real.exp (-(P.im * (Real.pi / 2))) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (by linarith : 0 ≤ P.re - 1) hu]
    have c2 : ‖rr y‖ ^ (-(1 / 5) : ℝ) / ‖phi y‖ ≤ Real.exp (-(19 / 5) * u) :=
      (bottom_decay hu (by norm_num)).trans_eq (by norm_num)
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
  rw [← hgI]
  exact norm_integral_le_Ioi hT hgi (fun s _ => by positivity) fun s h0 _ => bottom_bound hσ h0.le

/-! ### The far vertical side -/

lemma right_bound {P : ℂ} (hσ : 1 ≤ P.re) (hτ : 0 < P.im) {T t : ℝ} (hT : 2 ≤ T)
    (h2 : t ≤ 0) :
    ‖DD P ((T : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 * T ^ (-(1 / 5) : ℝ) := by
  set y : ℂ := (T : ℂ) + (t : ℂ) * Complex.I with hy
  have yre : y.re = T := by simp [hy]
  have yim : y.im = t := by simp [hy]
  have hT0 : 0 < T := by linarith
  obtain ⟨hrn, hw, hphi⟩ := right_geom t hT
  rw [← hy] at hrn hw hphi
  have hyn : T ≤ ‖y‖ := by
    have := Complex.abs_re_le_norm y
    rwa [yre, abs_of_pos hT0] at this
  have hphi : 1 ≤ ‖phi y‖ := by nlinarith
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

/-! ### The real half-line -/

lemma num_real (P : ℂ) {u : ℝ} (hu : 0 < u) :
    Real.exp u • ((b (Real.exp u - 1) : ℂ) * (1 + ((Real.exp u - 1 : ℝ) : ℂ)) ^ (-P)) =
      num P u / phi u := by
  have hr : 0 < Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.2 hu]
  rw [cpow_exp, b, phi_ofReal hu.le, num, rr_ofReal, Complex.real_smul, alpha,
    show (9 / 5 - 2 : ℝ) = -(1 / 5) by norm_num]
  push_cast [Complex.ofReal_cpow hr.le]
  ring

lemma N_B_laplace {P : ℂ} (hσ : 0 ≤ P.re) :
    IntegrableOn (fun u : ℝ => num P u / phi u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), num P u / phi u = N_B P := by
  obtain ⟨h1, h2⟩ := subst_exp (fun r : ℝ => (b r : ℂ) * (1 + (r : ℂ)) ^ (-P))
  refine ⟨(h1.1 (N_B_integrable hσ)).congr_fun (fun u hu => num_real P hu) measurableSet_Ioi, ?_⟩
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
`1/(σ - 9/10)` where the paper has `1/τ`. -/
noncomputable def epsBar (σ τ : ℝ) : ℝ :=
  segErr τ + (5 / 19 + 1 / (σ - 9 / 10)) * Real.exp (-(τ * (Real.pi / 2)))

/-- **Lemma 2.2.**  `N_B(P) = M(P) + R(P) + ε(P)` with `|ε(P)| ≤ epsBar`. -/
theorem decomposition {P : ℂ} (hσ : 1 ≤ P.re) (hτ : 0 < P.im) :
    ‖N_B P - (M P + R P)‖ ≤ epsBar P.re P.im := by
  obtain ⟨i1, e1⟩ := N_B_laplace (P := P) (by linarith)
  obtain ⟨i2, e2⟩ := mdl_laplace (P := P) (by linarith)
  have hDi : IntegrableOn (fun u : ℝ => DD P u) (Ioi 0) := i1.sub i2
  have hDI : ∫ u in Ioi (0 : ℝ), DD P u = N_B P - M P := by
    rw [← e1, ← e2, ← integral_sub i1 i2]; rfl
  obtain ⟨L, hL⟩ := DD_pole P
  have hr0 : Tendsto (fun T : ℝ => 2 * T ^ (-(1 / 5) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).const_mul 2
  have H := contour_bound (fun z => DD_cont P) (fun z => DD_diff P) hL hDi (left_side P hτ)
    (fun T => bottom_side hσ) (fun T t => right_bound hσ hτ) hr0
  rw [hDI] at H
  rw [epsBar, ← resid_eq]
  convert H using 2
  ring

end AIM397.NonrealZero
