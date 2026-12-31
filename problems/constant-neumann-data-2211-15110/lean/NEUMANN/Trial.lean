import NEUMANN.Bounds
/-! Two trial functions on the sector, both polynomials: an odd one bounding `μ₂` above, and a radial one
bounding `F` above. -/
open MeasureTheory Set
open scoped Real Nat
namespace Neumann

lemma taylor_im (y : ℝ) : ∀ n : ℕ, (∑ m ∈ Finset.range (2*n), ((y:ℂ) * Complex.I)^m / (m ! : ℂ)).im =
    ∑ k ∈ Finset.range n, (-1)^k * y^(2*k+1) / ((2*k+1)! : ℝ)
  | 0 => by simp
  | n+1 => by
    have i2 : Complex.I^(2*n) = (((-1)^n : ℝ) : ℂ) := by rw [pow_mul, Complex.I_sq]; push_cast; rfl
    have a : ((y:ℂ) * Complex.I)^(2*n) / ((2*n)! : ℂ) = (((-1)^n * y^(2*n) / ((2*n)! : ℝ) : ℝ) : ℂ) := by
      rw [mul_pow, i2]; push_cast; ring
    have b : ((y:ℂ) * Complex.I)^(2*n+1) / ((2*n+1)! : ℂ) =
        (((-1)^n * y^(2*n+1) / ((2*n+1)! : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [mul_pow, pow_succ Complex.I, i2]; push_cast; ring
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Complex.add_im, Complex.add_im, taylor_im y n, a, b, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
    ring

/-- Taylor bound for the sine. -/
lemma sin_taylor {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ 10) :
    |Real.sin y - ∑ k ∈ Finset.range 10, (-1)^k * y^(2*k+1) / ((2*k+1)! : ℝ)| ≤ y^20 / (20 ! : ℝ) * 2 := by
  have hn : ‖(y:ℂ) * Complex.I‖ = y := by simp [abs_of_nonneg h0]
  have b := Complex.exp_bound' (x := y * Complex.I) (n := 2*10) (by
    rw [hn, div_le_iff₀ (by positivity)]; push_cast; linarith)
  rw [hn] at b
  have c := (Complex.abs_im_le_norm _).trans b
  rwa [Complex.sub_im, Complex.exp_ofReal_mul_I_im, taylor_im] at c

lemma sin_vals : |Real.sin (1*hh) - (558513/1000000)| ≤ 1/100000 ∧ |Real.sin (4*hh) - (697012/1000000)| ≤ 1/100000 ∧
    |Real.sin (5*hh) - (177681/1000000)| ≤ 1/100000 ∧ |Real.sin (6*hh) - (-402241/1000000)| ≤ 1/100000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    refine (abs_le.2 ?_)
    first
    | have h := abs_le.1 (sin_taylor (y := 1*hh) (by norm_num [hh]) (by norm_num [hh]))
      norm_num [hh, Finset.sum_range_succ, Nat.factorial] at h ⊢; constructor <;> linarith [h.1, h.2]
    | have h := abs_le.1 (sin_taylor (y := 4*hh) (by norm_num [hh]) (by norm_num [hh]))
      norm_num [hh, Finset.sum_range_succ, Nat.factorial] at h ⊢; constructor <;> linarith [h.1, h.2]
    | have h := abs_le.1 (sin_taylor (y := 5*hh) (by norm_num [hh]) (by norm_num [hh]))
      norm_num [hh, Finset.sum_range_succ, Nat.factorial] at h ⊢; constructor <;> linarith [h.1, h.2]
    | have h := abs_le.1 (sin_taylor (y := 6*hh) (by norm_num [hh]) (by norm_num [hh]))
      norm_num [hh, Finset.sum_range_succ, Nat.factorial] at h ⊢; constructor <;> linarith [h.1, h.2]

/-! The odd trial function. -/
/-- `2xy + (41/10 - 99/20 |z|² + 157/100 |z|⁴)(3x²y - y³)`. -/
noncomputable def uo (z : ℂ) : ℝ := 2*z.re*z.im +
  (41/10 - 99/20*(z.re^2+z.im^2) + 157/100*(z.re^2+z.im^2)^2) * (3*z.re^2*z.im - z.im^3)
lemma re_cd : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
lemma im_cd : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
lemma uo_cd : ContDiff ℝ 1 uo := by
  have := re_cd; have := im_cd
  unfold uo; fun_prop
lemma uo_odd (z : ℂ) : uo (Complex.conjLIE z) = -uo z := by simp [uo]; ring

noncomputable def po (r : ℝ) : ℝ := 41/10*r^3 - 99/20*r^5 + 157/100*r^7
noncomputable def po' (r : ℝ) : ℝ := 123/10*r^2 - 99/4*r^4 + 1099/100*r^6
lemma po_deriv (r : ℝ) : HasDerivAt po (po' r) r := by
  refine ((((hasDerivAt_pow 3 r).const_mul (41/10)).sub ((hasDerivAt_pow 5 r).const_mul (99/20))).add
    ((hasDerivAt_pow 7 r).const_mul (157/100))).congr_deriv ?_
  rw [po']; norm_num; ring

lemma uo_E (r t : ℝ) : uo (E r t) = r^2 * Real.sin (2*t) + po r * Real.sin (3*t) := by
  rw [E_eq, uo, po, Real.sin_two_mul, Real.sin_three_mul]
  have h : (r * Real.cos t)^2 = r^2 - (r * Real.sin t)^2 := by
    have := Real.sin_sq_add_cos_sq t; linear_combination r^2 * this
  simp only
  rw [h]; ring
lemma uo_X (r t : ℝ) : Xr uo r t = 2*r * Real.sin (2*t) + po' r * Real.sin (3*t) := by
  have h := W_dr uo_cd r t
  simp only [uo_E] at h
  refine h.unique ?_
  have := ((hasDerivAt_pow 2 r).mul_const (Real.sin (2*t))).add ((po_deriv r).mul_const (Real.sin (3*t)))
  exact this.congr_deriv (by norm_num)
lemma uo_Y (r t : ℝ) : r * Yr uo r t = 2*r^2 * Real.cos (2*t) + 3 * po r * Real.cos (3*t) := by
  have h := W_dt uo_cd r t
  simp only [uo_E] at h
  refine h.unique ?_
  have a : ∀ k : ℝ, HasDerivAt (fun t => Real.sin (k*t)) (k * Real.cos (k*t)) t := fun k => by
    have := (Real.hasDerivAt_sin (k*t)).comp t ((hasDerivAt_id' t).const_mul k)
    exact this.congr_deriv (by ring)
  exact (((a 2).const_mul (r^2)).add ((a 3).const_mul (po r))).congr_deriv (by ring)

lemma int_cos {k : ℝ} (hk : k ≠ 0) (b : ℝ) : ∫ t in (-b)..b, Real.cos (k*t) = 2 * Real.sin (k*b) / k := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hk, integral_cos, mul_neg, Real.sin_neg, smul_eq_mul]
  field_simp; ring

/-- `∫ (a sin 2t + b sin 3t)²` and `∫ (a cos 2t + b cos 3t)²`, by sign `s = ∓1`. -/
lemma ang_int (a b s : ℝ) : ∫ t in (-hh)..hh, ((a^2+b^2)/2 + s*(a^2/2)*Real.cos (4*t) + s*(b^2/2)*Real.cos (6*t)
    + a*b*Real.cos (1*t) + s*(a*b)*Real.cos (5*t)) =
    (a^2+b^2)*hh + s*a^2*Real.sin (4*hh)/4 + s*b^2*Real.sin (6*hh)/6 + 2*(a*b)*Real.sin (1*hh)
      + 2*s*(a*b)*Real.sin (5*hh)/5 := by
  have c : ∀ k : ℝ, Continuous fun t => Real.cos (k*t) := fun k => by fun_prop
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [int_cos (by norm_num), int_cos (by norm_num), int_cos (by norm_num), int_cos (by norm_num),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma sin_exp (a b t : ℝ) : (a * Real.sin (2*t) + b * Real.sin (3*t))^2 =
    (a^2+b^2)/2 + (-1)*(a^2/2)*Real.cos (4*t) + (-1)*(b^2/2)*Real.cos (6*t)
    + a*b*Real.cos (1*t) + (-1)*(a*b)*Real.cos (5*t) := by
  have h1 : Real.cos (4*t) = 1 - 2*Real.sin (2*t)^2 := by
    rw [show 4*t = 2*(2*t) by ring, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (2*t)]
  have h2 : Real.cos (6*t) = 1 - 2*Real.sin (3*t)^2 := by
    rw [show 6*t = 2*(3*t) by ring, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (3*t)]
  have h3 : Real.cos (1*t) = Real.cos (3*t) * Real.cos (2*t) + Real.sin (3*t) * Real.sin (2*t) := by
    rw [← Real.cos_sub]; congr 1; ring
  have h4 : Real.cos (5*t) = Real.cos (3*t) * Real.cos (2*t) - Real.sin (3*t) * Real.sin (2*t) := by
    rw [← Real.cos_add]; congr 1; ring
  rw [h1, h2, h3, h4]; ring
lemma cos_exp (a b t : ℝ) : (a * Real.cos (2*t) + b * Real.cos (3*t))^2 =
    (a^2+b^2)/2 + 1*(a^2/2)*Real.cos (4*t) + 1*(b^2/2)*Real.cos (6*t)
    + a*b*Real.cos (1*t) + 1*(a*b)*Real.cos (5*t) := by
  have h1 : Real.cos (4*t) = 2*Real.cos (2*t)^2 - 1 := by
    rw [show 4*t = 2*(2*t) by ring, Real.cos_two_mul]
  have h2 : Real.cos (6*t) = 2*Real.cos (3*t)^2 - 1 := by
    rw [show 6*t = 2*(3*t) by ring, Real.cos_two_mul]
  have h3 : Real.cos (1*t) = Real.cos (3*t) * Real.cos (2*t) + Real.sin (3*t) * Real.sin (2*t) := by
    rw [← Real.cos_sub]; congr 1; ring
  have h4 : Real.cos (5*t) = Real.cos (3*t) * Real.cos (2*t) - Real.sin (3*t) * Real.sin (2*t) := by
    rw [← Real.cos_add]; congr 1; ring
  rw [h1, h2, h3, h4]; ring

/-- The odd trial function has Rayleigh quotient below `29/2`. -/
theorem uo_lt : dir S uo uo < 29/2 * mass S uo uo := by
  rw [dir_S uo_cd, mass_S uo_cd]
  set s1 := Real.sin (1*hh) with h1
  set s4 := Real.sin (4*hh) with h4
  set s5 := Real.sin (5*hh) with h5
  set s6 := Real.sin (6*hh) with h6
  -- angular integrals
  have m : ∀ r, ∫ t in (-hh)..hh, uo (E r t)^2 = ((r^2)^2+po r^2)*hh + (-1)*(r^2)^2*s4/4 + (-1)*po r^2*s6/6 +
      2*(r^2*po r)*s1 + 2*(-1)*(r^2*po r)*s5/5 := fun r => by
    simp_rw [uo_E, sin_exp]; exact ang_int _ _ _
  have x : ∀ r, ∫ t in (-hh)..hh, Xr uo r t^2 = ((2*r)^2+po' r^2)*hh + (-1)*(2*r)^2*s4/4 + (-1)*po' r^2*s6/6 +
      2*(2*r*po' r)*s1 + 2*(-1)*(2*r*po' r)*s5/5 := fun r => by
    simp_rw [uo_X, sin_exp]; exact ang_int _ _ _
  have y : ∀ r, ∫ t in (-hh)..hh, (r*Yr uo r t)^2 = ((2*r^2)^2+(3*po r)^2)*hh + 1*(2*r^2)^2*s4/4 + 1*(3*po r)^2*s6/6 +
      2*(2*r^2*(3*po r))*s1 + 2*1*(2*r^2*(3*po r))*s5/5 := fun r => by
    simp_rw [uo_Y, cos_exp]; exact ang_int _ _ _
  have c1 : Continuous fun r => ∫ t in (-hh)..hh, (Xr uo r t^2 + Yr uo r t^2) :=
    par_cont (((X_cont uo_cd).pow 2).add ((Y_cont uo_cd).pow 2)) _ _
  have c2 : Continuous fun r => ∫ t in (-hh)..hh, uo (E r t)^2 := par_cont ((W_cont uo_cd).pow 2) _ _
  have e : ∀ r, r * (∫ t in (-hh)..hh, (Xr uo r t^2 + Yr uo r t^2)) - 29/2 * (r * ∫ t in (-hh)..hh, uo (E r t)^2) =
      ev [0, 0, 0, 8*hh, 492*s1/5, 7202*hh/25 + 29*s4/8, -2773*s1/10 + 317*s5/10, -243581*hh/200 + 97457*s6/1200, 4127*s1/20 - 16867*s5/500, 90393*hh/50 - 378361*s6/2000, -4553*s1/100 + 4553*s5/500, -980681*hh/800 + 3784309*s6/24000, 0, 3683377*hh/10000 - 647939*s6/12000, 0, -714821*hh/20000 + 714821*s6/120000] r := fun r => by
    rcases eq_or_ne r 0 with rfl | hr
    · simp [ev]
    have y' := y r
    simp_rw [mul_pow r] at y'
    rw [intervalIntegral.integral_const_mul] at y'
    rw [CD_split uo_cd, x, m]
    refine mul_left_cancel₀ hr ?_
    have k : ∀ X Y M : ℝ, r * (r * (X + Y) - 29/2*(r*M)) = r^2*X + r^2*Y - 29/2*(r^2*M) := fun X Y M => by ring
    rw [k, y']
    simp only [ev, po, po']; ring
  have t : (∫ r in (0:ℝ)..1, r * ∫ t in (-hh)..hh, (Xr uo r t^2 + Yr uo r t^2)) -
      29/2 * (∫ r in (0:ℝ)..1, r * ∫ t in (-hh)..hh, uo (E r t)^2) < 0 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp_rw [e]; rw [int_ev]
    obtain ⟨v1, v4, v5, v6⟩ := sin_vals
    rw [abs_le, ← h1] at v1
    rw [abs_le, ← h4] at v4
    rw [abs_le, ← h5] at v5
    rw [abs_le, ← h6] at v6
    norm_num [mom, hh]
    linarith [v1.1, v1.2, v4.1, v4.2, v5.1, v5.2, v6.1, v6.2]
  linarith

/-! The radial trial function. -/
noncomputable def qe (r : ℝ) : ℝ := -(1526/375) + 1971/125*r^2 - 14873/1000*r^4 + 1143/250*r^6
noncomputable def qe' (r : ℝ) : ℝ := 3942/125*r - 14873/250*r^3 + 3429/125*r^5
noncomputable def ue (z : ℂ) : ℝ := -(1526/375) + 1971/125*(z.re^2+z.im^2) - 14873/1000*(z.re^2+z.im^2)^2
  + 1143/250*(z.re^2+z.im^2)^3
lemma ue_cd : ContDiff ℝ 1 ue := by
  have := re_cd; have := im_cd
  unfold ue; fun_prop
lemma ue_even (z : ℂ) : ue (Complex.conjLIE z) = ue z := by simp [ue]
lemma ue_E (r t : ℝ) : ue (E r t) = qe r := by
  have h : (r * Real.cos t)^2 + (r * Real.sin t)^2 = r^2 := by
    have := Real.sin_sq_add_cos_sq t; linear_combination r^2 * this
  rw [E_eq, ue, qe]; simp only [h]; ring
lemma qe_deriv (r : ℝ) : HasDerivAt qe (qe' r) r := by
  refine ((((hasDerivAt_const r (-(1526/375):ℝ)).add ((hasDerivAt_pow 2 r).const_mul (1971/125))).sub
    ((hasDerivAt_pow 4 r).const_mul (14873/1000))).add ((hasDerivAt_pow 6 r).const_mul (1143/250))).congr_deriv ?_
  rw [qe']; norm_num; ring
lemma ue_X (r t : ℝ) : Xr ue r t = qe' r := by
  have h := W_dr ue_cd r t
  simp only [ue_E] at h; exact h.unique (qe_deriv r)
lemma ue_Y {r : ℝ} (hr : r ≠ 0) (t : ℝ) : Yr ue r t = 0 := by
  have h := W_dt ue_cd r t
  simp only [ue_E] at h
  exact (mul_eq_zero.1 (h.unique (hasDerivAt_const t (qe r)))).resolve_left hr
lemma ue_mean : ∫ z in S, ue z = 0 := by
  rw [S_int ue_cd.continuous]
  simp_rw [ue_E, intervalIntegral.integral_const, smul_eq_mul]
  have e : ∀ r, r * ((hh - -hh) * qe r) = ev [0, -(1526/375)*(32/27), 0, 1971/125*(32/27), 0, -(14873/1000)*(32/27), 0,
    1143/250*(32/27)] r := fun r => by simp only [ev, qe, hh]; ring
  simp_rw [e]; rw [int_ev]; norm_num [mom]
/-- The radial trial function keeps `F(361/25)` below `83/10`. -/
theorem ue_val : (86/27)^2/(16/27) + 361/25 * (dir S ue ue - 361/25 * mass S ue ue + 2 * bdry S ue) < 83/10 := by
  have e1 : ∀ r, r * (∫ t in (-hh)..hh, (Xr ue r t^2 + Yr ue r t^2)) = r * (32/27 * qe' r^2) := fun r => by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    simp_rw [ue_X, ue_Y hr, intervalIntegral.integral_const, smul_eq_mul]; rw [hh]; ring
  have c : ∀ t, ue (cis t) = qe 1 := fun t => by rw [← ue_E 1 t]; simp [E]
  rw [dir_S ue_cd, mass_S ue_cd, bdry_S ue_cd.continuous]
  simp_rw [e1, ue_E, c, intervalIntegral.integral_const, smul_eq_mul]
  have e2 : ∀ r, r * (32/27 * qe' r^2) = ev [(0), (0), (0), (18417024/15625), (0), (-69486656/15625), (0), (2634744584/421875), (0), (-60443872/15625), (0), (13935456/15625)] r := fun r => by simp only [ev, qe']; ring
  have e3 : ∀ r, r * ((hh - -hh) * qe r^2) = ev [(0), (74517632/3796875), (0), (-7129472/46875), (0), (110902864/253125), (0), (-84374152/140625), (0), (365388721/843750), (0), (-7555484/46875), (0), (387096/15625)] r := fun r => by simp only [ev, qe, hh]; ring
  have e4 : ∀ r, qe r = ev [-(1526/375), 0, 1971/125, 0, -(14873/1000), 0, 1143/250] r := fun r => by
    simp only [ev, qe]; ring
  simp_rw [e2, e3, e4]; simp only [int_ev]
  norm_num [mom, ev, hh]

end Neumann
