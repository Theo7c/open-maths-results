import Kernels.Stieltjes

/-! **Lemma 3.1.**  Uniformly on `Re P ≥ 1`,
`N_B(P) = Γ(4/5) P^{-4/5} + O(|P|^{-9/5})` and `N_A(P) = O(|P|^{-14/5})`.

The paper rotates the path by `arg P`.  Here, after reduction to `Im P ≥ 0`, the real path is kept
when `Im P ≤ Re P`; when `Im P ≥ Re P` the path goes down to `-iπ/2` and then right, as in
`NonrealZero.Contour` (whose Lemma 2.2 is reused for `N_B`).  The pole at `y_1` then contributes an
exponentially small term. -/

open MeasureTheory Set Filter Topology

namespace AIM397.Kernels

open AIM397.NonrealZero

/-! ### Bounds on the real axis -/

lemma exp_sub_bounds {y : ℝ} (_hy : 0 < y) :
    y ≤ Real.exp y - 1 ∧ Real.exp y - 1 ≤ y * Real.exp y := by
  refine ⟨by linarith [Real.add_one_le_exp y], ?_⟩
  have h1 := Real.add_one_le_exp (-y)
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos y]

lemma w_bound {y : ℝ} (hy : 0 < y) :
    (Real.exp y - 1) ^ (9 / 5 : ℝ) ≤ y ^ (9 / 5 : ℝ) * Real.exp (9 / 5 * y) := by
  obtain ⟨h1, h2⟩ := exp_sub_bounds hy
  calc _ ≤ (y * Real.exp y) ^ (9 / 5 : ℝ) := Real.rpow_le_rpow (by linarith) h2 (by norm_num)
    _ = _ := by rw [Real.mul_rpow hy.le (Real.exp_pos y).le, ← Real.exp_mul]; congr 2; ring

lemma H1_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ H1 y := by
  have h := (exp_sub_bounds hy).1
  have h2 : 0 ≤ Real.exp y - 1 := by linarith
  exact div_nonneg (by positivity) (d_pos h2).le

lemma H1_bound {y : ℝ} (hy : 0 < y) : H1 y ≤ 3 * (y ^ (9 / 5 : ℝ) * Real.exp (14 / 5 * y)) := by
  have h := (exp_sub_bounds hy).1
  have h2 : 0 ≤ Real.exp y - 1 := by linarith
  have h3 := w_bound hy
  have h4 := d_ge_one h2
  have h5 : 0 ≤ (Real.exp y - 1) ^ (9 / 5 : ℝ) := Real.rpow_nonneg h2 _
  rw [H1, div_le_iff₀ (d_pos h2)]
  have e : Real.exp (14 / 5 * y) = Real.exp y * Real.exp (9 / 5 * y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have h6 : 0 ≤ Real.exp y * (y ^ (9 / 5 : ℝ) * Real.exp (9 / 5 * y)) := by positivity
  calc _ ≤ Real.exp y * (y ^ (9 / 5 : ℝ) * Real.exp (9 / 5 * y)) := by gcongr
    _ ≤ (3 * (Real.exp y * (y ^ (9 / 5 : ℝ) * Real.exp (9 / 5 * y)))) * d (Real.exp y - 1) := by
      nlinarith
    _ = _ := by ring

lemma H0_bound {y : ℝ} (hy : 0 < y) :
    |H0 y - y ^ (-(1 / 5) : ℝ)| ≤ 10 * (y ^ (4 / 5 : ℝ) * Real.exp (36 / 5 * y)) := by
  obtain ⟨h1, h2⟩ := exp_sub_bounds hy
  have hr : 0 < Real.exp y - 1 := by linarith
  have hw := w_bound hy
  have hd := d_ge_one hr.le
  have hdp := d_pos hr.le
  have hde := d_eq hr.le
  have hG := G_bounds
  set r := Real.exp y - 1 with hrdef
  set X := y ^ (-(1 / 5) : ℝ) with hX
  set w := r ^ (9 / 5 : ℝ) with hwdef
  set ρ := r ^ (-(1 / 5) : ℝ) with hρ
  have hE := Real.exp_pos y
  have hX0 : 0 < X := by positivity
  have hw0 : 0 < w := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hY : 0 < y ^ (4 / 5 : ℝ) := by positivity
  have hρX : ρ ≤ X := Real.rpow_le_rpow_of_nonpos hy h1 (by norm_num)
  have hyexp : y ≤ Real.exp y := by linarith
  have hXy : X * y = y ^ (4 / 5 : ℝ) := by
    rw [hX, ← Real.rpow_add_one hy.ne']; norm_num
  have hρl : X ≤ Real.exp y * ρ := by
    have h3 : (y * Real.exp y) ^ (-(1 / 5) : ℝ) ≤ ρ :=
      Real.rpow_le_rpow_of_nonpos hr h2 (by norm_num)
    rw [Real.mul_rpow hy.le hE.le, ← Real.exp_mul] at h3
    have h4 : Real.exp y * Real.exp (y * -(1 / 5)) = Real.exp (4 / 5 * y) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : 1 ≤ Real.exp (4 / 5 * y) := Real.one_le_exp (by positivity)
    calc X ≤ X * Real.exp (4 / 5 * y) := le_mul_of_one_le_right hX0.le h5
      _ = Real.exp y * (X * Real.exp (y * -(1 / 5))) := by rw [← h4]; ring
      _ ≤ _ := by gcongr
  have hyp : ∀ s : ℝ, 0 ≤ s → y ^ s ≤ Real.exp (s * y) := fun s hs => by
    rw [mul_comm, Real.exp_mul]; exact Real.rpow_le_rpow hy.le hyexp hs
  have hXw : X * w ≤ y ^ (4 / 5 : ℝ) * Real.exp (13 / 5 * y) := by
    calc X * w ≤ X * (y ^ (9 / 5 : ℝ) * Real.exp (9 / 5 * y)) := by gcongr
      _ = y ^ (4 / 5 : ℝ) * (y ^ (4 / 5 : ℝ) * Real.exp (9 / 5 * y)) := by
        rw [← mul_assoc, ← mul_assoc, hX, ← Real.rpow_add hy, ← Real.rpow_add hy]; norm_num
      _ ≤ y ^ (4 / 5 : ℝ) * (Real.exp (4 / 5 * y) * Real.exp (9 / 5 * y)) := by
        gcongr; exact hyp _ (by norm_num)
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hXww : X * w * w ≤ y ^ (4 / 5 : ℝ) * Real.exp (31 / 5 * y) := by
    calc X * w * w ≤ (y ^ (4 / 5 : ℝ) * Real.exp (13 / 5 * y)) *
          (y ^ (9 / 5 : ℝ) * Real.exp (9 / 5 * y)) := by gcongr
      _ ≤ (y ^ (4 / 5 : ℝ) * Real.exp (13 / 5 * y)) *
          (Real.exp (9 / 5 * y) * Real.exp (9 / 5 * y)) := by
        gcongr; exact hyp _ (by norm_num)
      _ = _ := by rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have b1 : |Real.exp y * ρ - X| ≤ y ^ (4 / 5 : ℝ) * Real.exp (36 / 5 * y) := by
    rw [abs_of_nonneg (by linarith)]
    calc _ ≤ Real.exp y * X - X := by gcongr
      _ = X * r := by rw [hrdef]; ring
      _ ≤ X * (y * Real.exp y) := by gcongr
      _ = y ^ (4 / 5 : ℝ) * Real.exp y := by rw [← mul_assoc, hXy]
      _ ≤ _ := by gcongr; linarith
  have b2 : |1 / d r - 1| ≤ 3 * (2 * w + w * w) := by
    have e : 1 / d r - 1 = (G * w - w * w) / d r := by
      rw [eq_div_iff hdp.ne', sub_mul, one_div, inv_mul_cancel₀ hdp.ne', hde]; ring
    rw [e, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    have h3 : |G * w - w * w| ≤ 2 * w + w * w := by
      rw [abs_le]; constructor <;> nlinarith
    have h4 : 0 ≤ 2 * w + w * w := by positivity
    nlinarith
  have b3 : Real.exp y * ρ * |1 / d r - 1| ≤ 9 * (y ^ (4 / 5 : ℝ) * Real.exp (36 / 5 * y)) := by
    calc _ ≤ Real.exp y * X * (3 * (2 * w + w * w)) := by gcongr
      _ = Real.exp y * (6 * (X * w) + 3 * (X * w * w)) := by ring
      _ ≤ Real.exp y * (6 * (y ^ (4 / 5 : ℝ) * Real.exp (13 / 5 * y)) +
          3 * (y ^ (4 / 5 : ℝ) * Real.exp (31 / 5 * y))) := by gcongr
      _ ≤ Real.exp y * (6 * (y ^ (4 / 5 : ℝ) * Real.exp (31 / 5 * y)) +
          3 * (y ^ (4 / 5 : ℝ) * Real.exp (31 / 5 * y))) := by gcongr; norm_num
      _ = 9 * (y ^ (4 / 5 : ℝ) * (Real.exp y * Real.exp (31 / 5 * y))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 4; ring
  have e : H0 y - X = (Real.exp y * ρ - X) + Real.exp y * ρ * (1 / d r - 1) := by
    rw [H0]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp y * ρ)]
  linarith

/-- Laplace integrals of functions bounded by `C y^s e^{ky}`. -/
lemma laplace_bound {f : ℝ → ℂ} {C s k : ℝ} (hs : 0 ≤ s)
    (hf : ∀ y, 0 < y → ‖f y‖ ≤ C * (y ^ s * Real.exp (k * y))) {P : ℂ} (hP : 0 < P.re)
    (hk : 2 * k ≤ P.re) :
    ‖∫ y in Ioi (0 : ℝ), Complex.exp (-(P * y)) * f y‖ ≤
      C * (2 ^ (s + 1) * Real.Gamma (s + 1)) * P.re ^ (-(s + 1)) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hf 1 one_pos)
    rw [Real.one_rpow, one_mul] at this
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hσ : 0 < P.re / 2 := by linarith
  have hi := (rpow_exp_integrable (s := (s + 1) - 1) (by linarith) hσ).const_mul C
  refine (norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
    have hy : (0 : ℝ) < y := hy
    rw [norm_mul, Complex.norm_exp]
    have e : (-(P * (y : ℂ))).re = -(P.re * y) := by simp
    rw [e, add_sub_cancel_right]
    calc _ ≤ Real.exp (-(P.re * y)) * (C * (y ^ s * Real.exp (k * y))) := by
          gcongr; exact hf y hy
      _ = C * (y ^ s * (Real.exp (-(P.re * y)) * Real.exp (k * y))) := by ring
      _ ≤ _ := by rw [← Real.exp_add]; gcongr; nlinarith
  · rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hσ, one_div,
      inv_div, Real.div_rpow (by norm_num) hP.le, Real.rpow_neg hP.le]
    ring

/-! ### `N_A` for `Im P > 0`: the contour -/

/-- `e^{-Py} H_1(y)` for complex `y`. -/
noncomputable def FF (P y : ℂ) : ℂ := Complex.exp (-(P * y)) * (Complex.exp y * ww y) / phi y

lemma FF_real (P : ℂ) {u : ℝ} (hu : 0 < u) :
    FF P u = Complex.exp (-(P * u)) * (H1 u : ℂ) := by
  rw [FF, phi_ofReal hu.le, ww_ofReal hu.le, H1]; push_cast; ring

lemma FF_num_diff (P : ℂ) {y : ℂ} (h : Strip y) :
    DifferentiableAt ℂ (fun y => Complex.exp (-(P * y)) * (Complex.exp y * ww y)) y :=
  DifferentiableAt.mul (by fun_prop) (DifferentiableAt.mul (by fun_prop)
    (ww_hasDerivAt h).differentiableAt)

lemma FF_diff (P : ℂ) {y : ℂ} (h : Strip y) (hy : y ≠ y1) : DifferentiableAt ℂ (FF P) y :=
  (FF_num_diff P h).div (phi_hasDerivAt h).differentiableAt (phi_ne_zero h hy)

lemma ww_cont0 : ContinuousAt ww 0 := by
  have h0 : rr 0 = 0 := by simp [rr]
  have h : ContinuousAt (fun z : ℂ => z ^ (9 / 5 : ℂ)) (rr 0) := by
    rw [h0]
    exact Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
  exact ContinuousAt.comp (f := rr) h (rr_hasDerivAt 0).continuousAt

lemma ww_zero : ww 0 = 0 := by simp [ww, rr]

lemma FF_cont0 (P : ℂ) : ContinuousAt (FF P) 0 := by
  have hw := ww_cont0
  refine ContinuousAt.div (ContinuousAt.mul (by fun_prop) (ContinuousAt.mul (by fun_prop) hw)) ?_ ?_
  · exact ((hw.pow 2).sub (continuousAt_const.mul hw)).add continuousAt_const
  · simp [phi, ww_zero]

lemma FF_cont (P : ℂ) {z : ℂ} (h1 : 0 ≤ z.re) (h2 : -(Real.pi / 2) ≤ z.im) (h3 : z.im ≤ 0)
    (hz : z ≠ y1) : ContinuousAt (FF P) z := by
  by_cases h0 : z = 0
  · rw [h0]; exact FF_cont0 P
  · exact (FF_diff P ⟨h1, h2, h3, h0⟩ hz).continuousAt

/-- The residue of `FF P` at `y_1`. -/
noncomputable def resA (P : ℂ) : ℂ :=
  Complex.exp (-(P * y1)) * (Complex.exp y1 * ww y1) / deriv phi y1

lemma FF_pole (P : ℂ) :
    ∃ L, Tendsto (fun y => FF P y - resA P * (y - y1)⁻¹) (𝓝[≠] y1) (𝓝 L) :=
  phi_pole (FF_num_diff P y1_strip)

lemma norm_FF (P y : ℂ) : ‖FF P y‖ =
    Real.exp (-((P.re - 1) * y.re - P.im * y.im)) * ‖rr y‖ ^ (9 / 5 : ℝ) / ‖phi y‖ := by
  rw [FF, norm_div, norm_mul, norm_mul, norm_ww, Complex.norm_exp, Complex.norm_exp, ← mul_assoc,
    ← Real.exp_add]
  congr 3
  simp only [Complex.neg_re, Complex.mul_re]; ring

lemma FF_seg (P : ℂ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ Real.pi / 2) :
    ‖FF P (((-s : ℝ) : ℂ) * Complex.I)‖ ≤ s ^ (14 / 5 - 1 : ℝ) * Real.exp (-(P.im * s)) := by
  obtain ⟨hrn, hsec⟩ := seg_geom h0 h1
  set y : ℂ := ((-s : ℝ) : ℂ) * Complex.I with hy
  have yre : y.re = 0 := by simp [hy]
  have yim : y.im = -s := by simp [hy]
  obtain ⟨p1, -, -⟩ := quad_bounds hsec
  change 1 ≤ ‖phi y‖ at p1
  rw [norm_FF, yre, yim]
  refine (div_le_self (by positivity) p1).trans ?_
  rw [show -((P.re - 1) * 0 - P.im * -s) = -(P.im * s) by ring, mul_comm,
    show (14 / 5 - 1 : ℝ) = 9 / 5 by norm_num]
  gcongr

lemma FF_left (P : ℂ) (hτ : 0 < P.im) :
    ‖∫ s : ℝ in (0 : ℝ)..(Real.pi / 2), FF P (((-s : ℝ) : ℂ) * Complex.I)‖ ≤
      (1 / P.im) ^ (14 / 5 : ℝ) * Real.Gamma (14 / 5) := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hτ]
  exact norm_integral_le_Ioi (by positivity) (rpow_exp_integrable (by norm_num) hτ)
    (fun s _ => by positivity) fun s h0 h1 => FF_seg P h0 h1

lemma FF_bottom_pt {P : ℂ} (hσ : 1 ≤ P.re) {u : ℝ} (hu : 0 ≤ u) :
    ‖FF P ((u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.exp (-(P.im * (Real.pi / 2))) * Real.exp (-(9 / 5) * u) := by
  set y : ℂ := (u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I with hy
  have yre : y.re = u := by simp [hy]
  have yim : y.im = -(Real.pi / 2) := by simp [hy]
  rw [norm_FF, yre, yim]
  have c1 : Real.exp (-((P.re - 1) * u - P.im * -(Real.pi / 2))) ≤
      Real.exp (-(P.im * (Real.pi / 2))) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (by linarith : 0 ≤ P.re - 1) hu]
  have c2 : ‖rr y‖ ^ (9 / 5 : ℝ) / ‖phi y‖ ≤ Real.exp (-(9 / 5) * u) :=
    (bottom_decay hu (by norm_num)).trans_eq (by norm_num)
  rw [mul_div_assoc]; gcongr

lemma FF_bottom {P : ℂ} (hσ : 1 ≤ P.re) {T : ℝ} (hT : 0 ≤ T) :
    ‖∫ x : ℝ in (0 : ℝ)..T, FF P ((x : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.exp (-(P.im * (Real.pi / 2))) := by
  have a1 : (-(9 / 5) : ℝ) < 0 := by norm_num
  have hgi : IntegrableOn (fun u : ℝ => Real.exp (-(P.im * (Real.pi / 2))) *
      Real.exp (-(9 / 5) * u)) (Ioi 0) := (integrableOn_exp_mul_Ioi a1 0).const_mul _
  refine (norm_integral_le_Ioi hT hgi (fun s _ => by positivity)
    fun s h0 _ => FF_bottom_pt hσ h0.le).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi a1]
  simp only [mul_zero, Real.exp_zero]
  have := Real.exp_pos (-(P.im * (Real.pi / 2)))
  linarith

lemma FF_right_pt {P : ℂ} (hσ : 1 ≤ P.re) (hτ : 0 < P.im) {T t : ℝ} (hT : 2 ≤ T)
    (h2 : t ≤ 0) : ‖FF P ((T : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 3 * T ^ (-(9 / 5) : ℝ) := by
  set y : ℂ := (T : ℂ) + (t : ℂ) * Complex.I with hy
  have yre : y.re = T := by simp [hy]
  have yim : y.im = t := by simp [hy]
  have hT0 : 0 < T := by linarith
  obtain ⟨hrn, hw, hphi⟩ := right_geom t hT
  rw [← hy] at hrn hw hphi
  have hw0 : 0 < ‖ww y‖ := by linarith
  rw [norm_FF, ← norm_ww, yre, yim]
  have c1 : Real.exp (-((P.re - 1) * T - P.im * t)) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    nlinarith [mul_nonneg (by linarith : 0 ≤ P.re - 1) hT0.le]
  calc _ ≤ 1 * ‖ww y‖ / (‖ww y‖ ^ 2 / 3) := by gcongr
    _ = 3 * ‖ww y‖⁻¹ := by field_simp
    _ ≤ 3 * (T ^ (9 / 5 : ℝ))⁻¹ := by
      gcongr; rw [norm_ww]; exact Real.rpow_le_rpow hT0.le hrn (by norm_num)
    _ = _ := by rw [Real.rpow_neg hT0.le]

/-- The bound for `N_A` obtained from the contour. -/
lemma N_A_contour {P : ℂ} (hσ : 1 ≤ P.re) (hτ : 0 < P.im) :
    ‖N_A P‖ ≤ (1 / P.im) ^ (14 / 5 : ℝ) * Real.Gamma (14 / 5) +
      Real.exp (-(P.im * (Real.pi / 2))) + 2 * Real.pi * ‖resA P‖ := by
  have hπ := Real.pi_pos
  obtain ⟨i1, e1⟩ := N_A_laplace (P := P) (by linarith)
  have hFe : EqOn (fun y : ℝ => Complex.exp (-(P * y)) * (H1 y : ℂ)) (fun u : ℝ => FF P u)
      (Ioi 0) := fun u hu => (FF_real P hu).symm
  have hi : IntegrableOn (fun u : ℝ => FF P u) (Ioi 0) := i1.congr_fun hFe measurableSet_Ioi
  have hI : ∫ u in Ioi (0 : ℝ), FF P u = N_A P := by
    rw [e1]; exact (setIntegral_congr_fun measurableSet_Ioi hFe).symm
  obtain ⟨L, hL⟩ := FF_pole P
  have hr0 : Tendsto (fun T : ℝ => 3 * T ^ (-(9 / 5) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 5)).const_mul 3
  have H := contour_bound (fun z h1 h2 h3 hz => (FF_cont P h1 h2 h3 hz).continuousWithinAt)
    (fun z => FF_diff P) hL hi (FF_left P hτ) (fun T => FF_bottom hσ)
    (fun T t => FF_right_pt hσ hτ) hr0
  rw [hI] at H
  have hn : ‖2 * (Real.pi : ℂ) * Complex.I * resA P‖ = 2 * Real.pi * ‖resA P‖ := by
    simp [abs_of_pos hπ]
  have := norm_sub_le (N_A P + 2 * Real.pi * Complex.I * resA P) (2 * Real.pi * Complex.I * resA P)
  rw [add_sub_cancel_right, hn] at this
  linarith

/-! ### Putting the regimes together -/

lemma exp_decay {k s : ℝ} (hk : 0 < k) (hs : s ≤ 3) {τ : ℝ} (hτ : 1 ≤ τ) :
    Real.exp (-(k * τ)) ≤ 6 / k ^ 3 * τ ^ (-s) := by
  have hτ0 : 0 < τ := by linarith
  have h := Real.pow_div_factorial_le_exp (k * τ) (by positivity) 3
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h
  have h4 : τ ^ (-(3 : ℝ)) ≤ τ ^ (-s) := Real.rpow_le_rpow_of_exponent_le hτ (by linarith)
  have h5 : τ ^ (-(3 : ℝ)) = (τ ^ 3)⁻¹ := by
    rw [Real.rpow_neg hτ0.le]; norm_cast
  rw [Real.exp_neg]
  calc _ ≤ ((k * τ) ^ 3 / 6)⁻¹ := by gcongr
    _ = 6 / k ^ 3 * τ ^ (-(3 : ℝ)) := by rw [h5]; field_simp
    _ ≤ _ := by gcongr

/-- Three regimes imply a uniform bound on `Re P ≥ 1`. -/
lemma regimes {f : ℂ → ℂ} {s C₁ C₂ : ℝ} (hs : 0 ≤ s) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hconj : ∀ P, 1 ≤ P.re → ‖f (starRingEnd ℂ P)‖ = ‖f P‖)
    (h1 : ∀ P : ℂ, 1 ≤ P.re → P.re ≤ P.im → ‖f P‖ ≤ C₁ * P.im ^ (-s))
    (h2 : ∀ P : ℂ, 1 ≤ P.re → 0 ≤ P.im → P.im ≤ P.re → ‖f P‖ ≤ C₂ * P.re ^ (-s)) :
    ∃ C, 0 ≤ C ∧ ∀ P : ℂ, 1 ≤ P.re → ‖f P‖ ≤ C * ‖P‖ ^ (-s) := by
  have key : ∀ x : ℝ, 0 < x → ∀ P : ℂ, 0 < ‖P‖ → ‖P‖ ≤ 2 * x →
      x ^ (-s) ≤ 2 ^ s * ‖P‖ ^ (-s) := by
    intro x hx P hP h
    calc x ^ (-s) ≤ (‖P‖ / 2) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = _ := by
        rw [Real.div_rpow hP.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
          mul_comm]
  have main : ∀ P : ℂ, 1 ≤ P.re → 0 ≤ P.im → ‖f P‖ ≤ (C₁ + C₂) * 2 ^ s * ‖P‖ ^ (-s) := by
    intro P hσ hτ
    have hn := Complex.norm_le_abs_re_add_abs_im P
    rw [abs_of_nonneg (by linarith : 0 ≤ P.re), abs_of_nonneg hτ] at hn
    have hP : 0 < ‖P‖ := by
      have := (Complex.abs_re_le_norm P); rw [abs_of_nonneg (by linarith : 0 ≤ P.re)] at this
      linarith
    have hk : 0 ≤ (2 : ℝ) ^ s * ‖P‖ ^ (-s) := by positivity
    rcases le_total P.re P.im with h | h
    · have := key P.im (by linarith) P hP (by linarith)
      calc _ ≤ C₁ * P.im ^ (-s) := h1 P hσ h
        _ ≤ C₁ * (2 ^ s * ‖P‖ ^ (-s)) := by gcongr
        _ ≤ _ := by nlinarith
    · have := key P.re (by linarith) P hP (by linarith)
      calc _ ≤ C₂ * P.re ^ (-s) := h2 P hσ hτ h
        _ ≤ C₂ * (2 ^ s * ‖P‖ ^ (-s)) := by gcongr
        _ ≤ _ := by nlinarith
  refine ⟨(C₁ + C₂) * 2 ^ s, by positivity, fun P hσ => ?_⟩
  rcases le_total 0 P.im with h | h
  · exact main P hσ h
  · have := main (starRingEnd ℂ P) (by simpa using hσ) (by simpa using h)
    rwa [hconj P hσ, Complex.norm_conj] at this

lemma resA_bound : ∃ C, 0 ≤ C ∧ ∀ P : ℂ, 1 ≤ P.re →
    ‖resA P‖ ≤ C * Real.exp (-(Real.pi / 18 * P.im)) := by
  refine ⟨‖Complex.exp y1 * ww y1 / deriv phi y1‖, norm_nonneg _, fun P hσ => ?_⟩
  rw [resA, mul_div_assoc, norm_mul, mul_comm]
  gcongr
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  rw [Complex.neg_re, Complex.mul_re, y1_re, y1_im]
  nlinarith [ell_pos]

/-- A bounded range of `Re P` costs only a constant. -/
lemma small_range {x L B s : ℝ} (hx : 1 ≤ x) (hxL : x ≤ L) (hB : 0 ≤ B) (hs : 0 ≤ s) :
    B ≤ B * L ^ s * x ^ (-s) := by
  have hx0 : 0 < x := by linarith
  have h : 1 ≤ L ^ s * x ^ (-s) := by
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact Real.rpow_le_rpow hx0.le hxL hs
  rw [mul_assoc]; exact le_mul_of_one_le_right hB h

lemma sym_bdd {κ : ℝ → ℝ} (hκ : Dens κ) {P : ℂ} (hP : 0 ≤ P.re) :
    ‖Sym κ P‖ ≤ ∫ r in Ioi (0 : ℝ), κ r := by
  refine norm_integral_le_of_norm_le hκ.int ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  rw [density_norm hκ.nonneg hr]
  exact mul_le_of_le_one_right (hκ.nonneg r hr)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))

/-- **Lemma 3.1 for `N_A`:** `|N_A(P)| ≤ C |P|^{-β-2}` on `Re P ≥ 1`. -/
theorem N_A_asymp : ∃ C, 0 ≤ C ∧ ∀ P : ℂ, 1 ≤ P.re → ‖N_A P‖ ≤ C * ‖P‖ ^ (-(14 / 5) : ℝ) := by
  have hπ := Real.pi_pos
  obtain ⟨C₀, hC₀, hres⟩ := resA_bound
  set Ia := ∫ r in Ioi (0 : ℝ), a r with hIa
  have hI0 : 0 ≤ Ia := setIntegral_nonneg measurableSet_Ioi dens_a.nonneg
  have hG : 0 < Real.Gamma (14 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hG' : 0 < Real.Gamma (9 / 5 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  refine regimes (f := N_A) (s := 14 / 5)
    (C₁ := Real.Gamma (14 / 5) + 6 / (Real.pi / 2) ^ 3 + 2 * Real.pi * (C₀ * (6 / (Real.pi / 18) ^ 3)))
    (C₂ := 3 * (2 ^ (9 / 5 + 1 : ℝ) * Real.Gamma (9 / 5 + 1)) + Ia * 6 ^ (14 / 5 : ℝ))
    (by norm_num) (by positivity) (by positivity) ?_ ?_ ?_
  · intro P _; rw [N_A_conj, Complex.norm_conj]
  · intro P hσ hτ
    have hτ1 : 1 ≤ P.im := hσ.trans hτ
    have hτ0 : 0 < P.im := by linarith
    have h := N_A_contour hσ hτ0
    have e1 : (1 / P.im) ^ (14 / 5 : ℝ) = P.im ^ (-(14 / 5) : ℝ) := by
      rw [one_div, Real.inv_rpow hτ0.le, Real.rpow_neg hτ0.le]
    have e2 : Real.exp (-(P.im * (Real.pi / 2))) ≤ 6 / (Real.pi / 2) ^ 3 * P.im ^ (-(14 / 5) : ℝ) := by
      rw [mul_comm P.im]; exact exp_decay (by positivity) (by norm_num) hτ1
    have e3 : Real.exp (-(Real.pi / 18 * P.im)) ≤ 6 / (Real.pi / 18) ^ 3 * P.im ^ (-(14 / 5) : ℝ) :=
      exp_decay (by positivity) (by norm_num) hτ1
    rw [e1] at h
    calc _ ≤ _ := h
      _ ≤ P.im ^ (-(14 / 5) : ℝ) * Real.Gamma (14 / 5) + 6 / (Real.pi / 2) ^ 3 * P.im ^ (-(14 / 5) : ℝ)
          + 2 * Real.pi * (C₀ * (6 / (Real.pi / 18) ^ 3 * P.im ^ (-(14 / 5) : ℝ))) := by
        gcongr; exact (hres P hσ).trans (by gcongr)
      _ = _ := by ring
  · intro P hσ _ _
    have hσ0 : 0 < P.re := by linarith
    have hx : 0 < P.re ^ (-(14 / 5) : ℝ) := by positivity
    rcases le_total 6 P.re with h6 | h6
    · rw [(N_A_laplace (P := P) (by linarith)).2]
      have h := laplace_bound (f := fun y => (H1 y : ℂ)) (C := 3) (s := 9 / 5) (k := 14 / 5)
        (by norm_num) (fun y hy => by
          rw [Complex.norm_real, Real.norm_of_nonneg (H1_nonneg hy)]; exact H1_bound hy)
        hσ0 (by linarith)
      rw [show (-(9 / 5 + 1) : ℝ) = -(14 / 5) by norm_num] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hx.le)
      exact le_add_of_nonneg_right (by positivity)
    · calc _ ≤ Ia := sym_bdd dens_a hσ0.le
        _ ≤ Ia * 6 ^ (14 / 5 : ℝ) * P.re ^ (-(14 / 5) : ℝ) :=
          small_range hσ h6 hI0 (by norm_num)
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-- `|M(P) - Γ(4/5) P^{-4/5}| ≤ Γ(4/5) (Im P)^{-9/5}`. -/
lemma M_shift {P : ℂ} (hτ : 0 < P.im) :
    ‖M P - (Real.Gamma (4 / 5) : ℂ) * P ^ (-(4 / 5) : ℂ)‖ ≤
      Real.Gamma (4 / 5) * P.im ^ (-(9 / 5) : ℝ) := by
  have hG : 0 < Real.Gamma (4 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hconv : Convex ℝ {z : ℂ | P.im ≤ z.im} := convex_halfSpace_im_ge _
  have hx : 0 < P.im ^ (-(9 / 5) : ℝ) := by positivity
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℂ => z ^ (-(4 / 5) : ℂ)) (f' := fun z => -(4 / 5) * z ^ (-(4 / 5) - 1 : ℂ))
    (C := P.im ^ (-(9 / 5) : ℝ)) (x := P) (y := P - 9 / 10)
    (fun z hz => by
      have hz : P.im ≤ z.im := hz
      refine HasDerivAt.hasDerivWithinAt ?_
      simpa using (hasDerivAt_id z).cpow_const (c := (-(4 / 5) : ℂ)) (Or.inr (by simp; linarith)))
    (fun z hz => by
      have hz : P.im ≤ z.im := hz
      have hzn : P.im ≤ ‖z‖ := hz.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))
      have e : ‖z ^ (-(4 / 5) - 1 : ℂ)‖ = ‖z‖ ^ (-(9 / 5) : ℝ) := by
        rw [← Complex.norm_cpow_real]; congr 2; push_cast; norm_num
      rw [norm_mul, e]
      have h1 : ‖(-(4 / 5) : ℂ)‖ ≤ 1 := by norm_num
      have h2 := Real.rpow_le_rpow_of_nonpos hτ hzn (by norm_num : (-(9 / 5) : ℝ) ≤ 0)
      calc _ ≤ 1 * P.im ^ (-(9 / 5) : ℝ) := by gcongr
        _ = _ := one_mul _)
    (by simp) (by
      have : (P - 9 / 10 : ℂ).im = P.im := by
        rw [show (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) by push_cast; rfl, Complex.sub_im,
          Complex.ofReal_im, sub_zero]
      simp only [mem_ofPred_eq, this, le_refl])
  have e : ‖(P - 9 / 10) - P‖ ≤ 1 := by
    rw [show (P - 9 / 10) - P = -(9 / 10 : ℂ) by ring]; norm_num
  rw [M, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hG.le]
  gcongr
  exact h.trans (mul_le_of_le_one_right hx.le e)

lemma R_bound {P : ℂ} (hσ : 1 ≤ P.re) :
    ‖R P‖ ≤ 1 / (alpha * c) * Real.exp (-(Real.pi / 18 * P.im)) := by
  have h0 : 0 < 1 / (alpha * c) := by
    have : 0 < c := div_pos sin36_pos Real.pi_pos
    have : 0 < alpha := by norm_num [alpha]
    positivity
  rw [R, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  gcongr
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  rw [Complex.neg_re, Complex.mul_re, y1_re, y1_im]
  nlinarith [ell_pos]

/-- **Lemma 3.1 for `N_B`:** `|N_B(P) - Γ(β) P^{-β}| ≤ C |P|^{-β-1}` on `Re P ≥ 1`. -/
theorem N_B_asymp : ∃ C, 0 ≤ C ∧ ∀ P : ℂ, 1 ≤ P.re →
    ‖N_B P - (Real.Gamma (4 / 5) : ℂ) * P ^ (-(4 / 5) : ℂ)‖ ≤ C * ‖P‖ ^ (-(9 / 5) : ℝ) := by
  have hπ := Real.pi_pos
  have hGb := G_bounds
  set Ib := ∫ r in Ioi (0 : ℝ), b r with hIb
  have hI0 : 0 ≤ Ib := setIntegral_nonneg measurableSet_Ioi dens_b.nonneg
  have g45 : 0 < Real.Gamma (4 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have g95 : 0 < Real.Gamma (4 / 5 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have g135 : 0 < Real.Gamma (13 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have g145 : 0 < Real.Gamma (14 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hac : 0 < 1 / (alpha * c) := by
    have : 0 < c := div_pos sin36_pos Real.pi_pos
    have : 0 < alpha := by norm_num [alpha]
    positivity
  refine regimes (f := fun P => N_B P - (Real.Gamma (4 / 5) : ℂ) * P ^ (-(4 / 5) : ℂ)) (s := 9 / 5)
    (C₁ := (2 * Real.Gamma (13 / 5) + Real.Gamma (14 / 5)) + 11 * (6 / (Real.pi / 2) ^ 3) +
      Real.Gamma (4 / 5) + 1 / (alpha * c) * (6 / (Real.pi / 18) ^ 3))
    (C₂ := 10 * (2 ^ (4 / 5 + 1 : ℝ) * Real.Gamma (4 / 5 + 1)) +
      (Ib + Real.Gamma (4 / 5)) * 15 ^ (9 / 5 : ℝ))
    (by norm_num) (by positivity) (by positivity) ?_ ?_ ?_
  · intro P hσ
    have harg : P.arg ≠ Real.pi := by
      intro h
      have := (Complex.arg_eq_pi_iff.1 h).1
      linarith
    have e : (starRingEnd ℂ P) ^ (-(4 / 5) : ℂ) = starRingEnd ℂ (P ^ (-(4 / 5) : ℂ)) := by
      have h45 : (-(4 / 5) : ℂ) = ((-(4 / 5) : ℝ) : ℂ) := by push_cast; rfl
      rw [h45, Complex.conj_cpow _ _ harg, Complex.conj_ofReal]
    try dsimp only
    rw [N_B_conj, e, ← Complex.conj_ofReal (Real.Gamma (4 / 5)), ← map_mul, ← map_sub,
      Complex.norm_conj, Complex.conj_ofReal]
  · intro P hσ hτ
    have hτ1 : 1 ≤ P.im := hσ.trans hτ
    have hτ0 : 0 < P.im := by linarith
    have hx : 0 < P.im ^ (-(9 / 5) : ℝ) := by positivity
    have h1 := decomposition hσ hτ0
    have h2 := M_shift hτ0
    have h3 := R_bound hσ
    have pw : ∀ s : ℝ, 9 / 5 ≤ s → (1 / P.im) ^ s ≤ P.im ^ (-(9 / 5) : ℝ) := fun s hs => by
      rw [one_div, Real.inv_rpow hτ0.le, ← Real.rpow_neg hτ0.le]
      exact Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
    have e2 : Real.exp (-(P.im * (Real.pi / 2))) ≤ 6 / (Real.pi / 2) ^ 3 * P.im ^ (-(9 / 5) : ℝ) := by
      rw [mul_comm P.im]; exact exp_decay (by positivity) (by norm_num) hτ1
    have e3 : Real.exp (-(Real.pi / 18 * P.im)) ≤ 6 / (Real.pi / 18) ^ 3 * P.im ^ (-(9 / 5) : ℝ) :=
      exp_decay (by positivity) (by norm_num) hτ1
    have h4 : epsBar P.re P.im ≤ (2 * Real.Gamma (13 / 5) + Real.Gamma (14 / 5)) *
        P.im ^ (-(9 / 5) : ℝ) + 11 * (6 / (Real.pi / 2) ^ 3 * P.im ^ (-(9 / 5) : ℝ)) := by
      rw [epsBar, segErr]
      have p1 := pw (13 / 5) (by norm_num)
      have p2 := pw (14 / 5) (by norm_num)
      have q1 : G * ((1 / P.im) ^ (13 / 5 : ℝ) * Real.Gamma (13 / 5)) ≤
          2 * (P.im ^ (-(9 / 5) : ℝ) * Real.Gamma (13 / 5)) := by gcongr; linarith
      have q2 : 1 / 90 * ((1 / P.im) ^ (14 / 5 : ℝ) * Real.Gamma (14 / 5)) ≤
          1 * (P.im ^ (-(9 / 5) : ℝ) * Real.Gamma (14 / 5)) := by gcongr; norm_num
      have q3 : 5 / 19 + 1 / (P.re - 9 / 10) ≤ 11 := by
        have : 1 / (P.re - 9 / 10) ≤ 10 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have q4 : (5 / 19 + 1 / (P.re - 9 / 10)) * Real.exp (-(P.im * (Real.pi / 2))) ≤
          11 * (6 / (Real.pi / 2) ^ 3 * P.im ^ (-(9 / 5) : ℝ)) := by gcongr
      linarith
    have e : N_B P - (Real.Gamma (4 / 5) : ℂ) * P ^ (-(4 / 5) : ℂ) =
        (N_B P - (M P + R P)) + (M P - (Real.Gamma (4 / 5) : ℂ) * P ^ (-(4 / 5) : ℂ)) + R P := by ring
    rw [e]
    calc _ ≤ ‖N_B P - (M P + R P)‖ + ‖M P - (Real.Gamma (4 / 5) : ℂ) * P ^ (-(4 / 5) : ℂ)‖ + ‖R P‖ :=
          norm_add₃_le
      _ ≤ ((2 * Real.Gamma (13 / 5) + Real.Gamma (14 / 5)) *
        P.im ^ (-(9 / 5) : ℝ) + 11 * (6 / (Real.pi / 2) ^ 3 * P.im ^ (-(9 / 5) : ℝ))) +
          Real.Gamma (4 / 5) * P.im ^ (-(9 / 5) : ℝ) +
          1 / (alpha * c) * (6 / (Real.pi / 18) ^ 3 * P.im ^ (-(9 / 5) : ℝ)) := by
        refine add_le_add (add_le_add (h1.trans h4) h2) (h3.trans ?_)
        gcongr
      _ = _ := by ring
  · intro P hσ _ _
    have hσ0 : 0 < P.re := by linarith
    have hx : 0 < P.re ^ (-(9 / 5) : ℝ) := by positivity
    try dsimp only
    rcases le_total 15 P.re with h6 | h6
    · obtain ⟨i1, e1⟩ := N_B_laplace' (P := P) (by linarith)
      have i2 := laplace_integrable (a := 4 / 5) (by norm_num) hσ0
      have e2 := laplace_cpow (a := 4 / 5) (by norm_num) hσ0
      have hp : ∀ y ∈ Ioi (0 : ℝ), (y : ℂ) ^ (((4 / 5 : ℝ) : ℂ) - 1) * Complex.exp (-(P * y)) =
          Complex.exp (-(P * y)) * ((y ^ (-(1 / 5) : ℝ) : ℝ) : ℂ) := fun y hy => by
        rw [Complex.ofReal_cpow (le_of_lt hy), mul_comm]; congr 2; push_cast; norm_num
      have i2' := i2.congr_fun hp measurableSet_Ioi
      have e45 : -(((4 / 5 : ℝ) : ℂ)) = (-(4 / 5) : ℂ) := by push_cast; rfl
      rw [setIntegral_congr_fun measurableSet_Ioi hp, e45] at e2
      rw [e1, ← e2, ← integral_sub i1 i2']
      have h := laplace_bound (f := fun y => ((H0 y - y ^ (-(1 / 5) : ℝ) : ℝ) : ℂ)) (C := 10)
        (s := 4 / 5) (k := 36 / 5) (by norm_num) (fun y hy => by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact H0_bound hy) hσ0 (by linarith)
      rw [show (-(4 / 5 + 1) : ℝ) = -(9 / 5) by norm_num] at h
      have e : (fun y : ℝ => Complex.exp (-(P * y)) * (H0 y : ℂ) -
          Complex.exp (-(P * y)) * ((y ^ (-(1 / 5) : ℝ) : ℝ) : ℂ)) =
          fun y : ℝ => Complex.exp (-(P * y)) * ((H0 y - y ^ (-(1 / 5) : ℝ) : ℝ) : ℂ) := by
        funext y; push_cast; ring
      rw [e]
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hx.le)
      exact le_add_of_nonneg_right (by positivity)
    · have hPn : 1 ≤ ‖P‖ := hσ.trans ((le_abs_self _).trans (Complex.abs_re_le_norm P))
      have h1 : ‖P ^ (-(4 / 5) : ℂ)‖ ≤ 1 := by
        rw [norm_cpow_m45]; exact Real.rpow_le_one_of_one_le_of_nonpos hPn (by norm_num)
      calc _ ≤ ‖N_B P‖ + ‖(Real.Gamma (4 / 5) : ℂ) * P ^ (-(4 / 5) : ℂ)‖ := norm_sub_le _ _
        _ ≤ Ib + Real.Gamma (4 / 5) * 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg g45.le]
          gcongr; exact sym_bdd dens_b hσ0.le
        _ = Ib + Real.Gamma (4 / 5) := by ring
        _ ≤ (Ib + Real.Gamma (4 / 5)) * 15 ^ (9 / 5 : ℝ) * P.re ^ (-(9 / 5) : ℝ) :=
          small_range hσ h6 (by positivity) (by norm_num)
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

end AIM397.Kernels
