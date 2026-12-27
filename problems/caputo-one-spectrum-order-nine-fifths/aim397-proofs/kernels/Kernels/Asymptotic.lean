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
  have hr : 0 < Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.2 hu]
  have hrr : rr (u : ℂ) = ((Real.exp u - 1 : ℝ) : ℂ) := by rw [rr]; push_cast; rfl
  have hw : ww (u : ℂ) = (((Real.exp u - 1) ^ (9 / 5 : ℝ) : ℝ) : ℂ) := by
    rw [ww, hrr, Complex.ofReal_cpow hr.le]; push_cast; rfl
  have hphi : phi (u : ℂ) = ((d (Real.exp u - 1) : ℝ) : ℂ) := by
    rw [phi, hw, d_eq hr.le]; push_cast; rfl
  rw [FF, hphi, hw, H1]; push_cast; ring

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
    ∃ L, Tendsto (fun y => FF P y - resA P * (y - y1)⁻¹) (𝓝[≠] y1) (𝓝 L) := by
  have hπ := Real.pi_pos
  set U : Set ℂ := {y | 0 < y.re ∧ -(Real.pi / 2) < y.im ∧ y.im < 0} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have hUs : ∀ y ∈ U, Strip y := fun y hy =>
    ⟨hy.1.le, hy.2.1.le, hy.2.2.le, fun h => by have := hy.1; simp [h] at this⟩
  have hU1 : U ∈ 𝓝 y1 := hUo.mem_nhds
    ⟨by rw [y1_re]; exact ell_pos, by rw [y1_im]; linarith, by rw [y1_im]; linarith⟩
  exact quotient_pole hU1 (FF_num_diff P y1_strip)
    (fun y hy => (phi_hasDerivAt (hUs y hy)).differentiableAt.differentiableWithinAt)
    phi_y1 phi_deriv_y1_ne

lemma norm_FF (P y : ℂ) : ‖FF P y‖ =
    Real.exp (-((P.re - 1) * y.re - P.im * y.im)) * ‖rr y‖ ^ (9 / 5 : ℝ) / ‖phi y‖ := by
  rw [FF, norm_div, norm_mul, norm_mul, norm_ww, Complex.norm_exp, Complex.norm_exp, ← mul_assoc,
    ← Real.exp_add]
  congr 3
  simp only [Complex.neg_re, Complex.mul_re]; ring

lemma FF_seg (P : ℂ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ Real.pi / 2) :
    ‖FF P (((-s : ℝ) : ℂ) * Complex.I)‖ ≤ s ^ (14 / 5 - 1 : ℝ) * Real.exp (-(P.im * s)) := by
  have hπ := Real.pi_pos
  obtain ⟨hq0, hq1, _⟩ := sinc_half h0 h1
  have hrs := rr_seg h0
  set y : ℂ := ((-s : ℝ) : ℂ) * Complex.I with hy
  have yre : y.re = 0 := by simp [hy]
  have yim : y.im = -s := by simp [hy]
  have ynorm : ‖y‖ = s := by rw [hy]; simp [abs_of_pos h0]
  have hrn : ‖rr y‖ ≤ s := by
    have : ‖rr y / y‖ = Real.sin (s / 2) / (s / 2) := by
      rw [hrs, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hq0.le]
    rw [norm_div, ynorm, div_eq_iff h0.ne'] at this
    rw [this]; exact mul_le_of_le_one_left h0.le hq1
  have hsec : (ww y).re ≤ 0 := by
    have hsinpos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hcosn : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
    refine sector_re ?_ (rr_im_neg (by rw [yim]; linarith) (by rw [yim]; linarith)) ?_
    · rw [rr_re, yre, yim, Real.exp_zero, one_mul]; linarith [Real.cos_le_one (-s)]
    · rw [rr_re, rr_im, yre, yim, Real.exp_zero, one_mul, one_mul, Real.cos_neg, Real.sin_neg]
      nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_le_one s, Real.cos_le_one s]
  obtain ⟨p1, -, -⟩ := quad_bounds hsec
  change 1 ≤ ‖phi y‖ at p1
  rw [norm_FF, yre, yim]
  refine (div_le_self (by positivity) p1).trans ?_
  rw [show -((P.re - 1) * 0 - P.im * -s) = -(P.im * s) by ring, mul_comm,
    show (14 / 5 - 1 : ℝ) = 9 / 5 by norm_num]
  gcongr

lemma FF_left (P : ℂ) (hτ : 0 < P.im) :
    ‖∫ y : ℝ in (-(Real.pi / 2))..0, FF P (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (1 / P.im) ^ (14 / 5 : ℝ) * Real.Gamma (14 / 5) := by
  have hπ := Real.pi_pos
  have e : (∫ y : ℝ in (-(Real.pi / 2))..0, FF P (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ s : ℝ in (0 : ℝ)..(Real.pi / 2), FF P (((-s : ℝ) : ℂ) * Complex.I) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi / 2)
      (fun y : ℝ => FF P (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    rw [neg_zero] at this
    rw [← this]; simp
  have hgi := rpow_exp_integrable (s := 14 / 5 - 1) (by norm_num) hτ
  rw [e, ← Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hτ,
    intervalIntegral.integral_of_le (by linarith)]
  refine (norm_integral_le_of_norm_le (hgi.mono_set Ioc_subset_Ioi_self) ?_).trans ?_
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_
    exact FF_seg P hs.1 hs.2
  · refine setIntegral_mono_set hgi ?_ Ioc_subset_Ioi_self.eventuallyLE
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    have hs : (0 : ℝ) < s := hs
    simp only [Pi.zero_apply]; positivity

lemma FF_bottom_pt {P : ℂ} (hσ : 1 ≤ P.re) {u : ℝ} (hu : 0 ≤ u) :
    ‖FF P ((u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.exp (-(P.im * (Real.pi / 2))) * Real.exp (-(9 / 5) * u) := by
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
  have hsec : (ww y).re ≤ 0 := by
    refine sector_re (by rw [hrre]; norm_num) (by rw [hrim]; linarith [Real.exp_pos u]) ?_
    rw [hrre, hrim]; linarith [Real.one_le_exp hu]
  obtain ⟨-, p2, -⟩ := quad_bounds hsec
  change ‖ww y‖ ^ 2 ≤ ‖phi y‖ at p2
  have hw2 : ‖ww y‖ ^ 2 = ‖rr y‖ ^ (18 / 5 : ℝ) := by
    rw [norm_ww, ← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]; norm_num
  rw [hw2] at p2
  have hp0 : 0 < ‖rr y‖ ^ (18 / 5 : ℝ) := Real.rpow_pos_of_pos hrpos _
  rw [norm_FF, yre, yim]
  have c1 : Real.exp (-((P.re - 1) * u - P.im * -(Real.pi / 2))) ≤
      Real.exp (-(P.im * (Real.pi / 2))) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (by linarith : 0 ≤ P.re - 1) hu]
  have c2 : ‖rr y‖ ^ (9 / 5 : ℝ) / ‖phi y‖ ≤ Real.exp (-(9 / 5) * u) := by
    calc _ ≤ ‖rr y‖ ^ (9 / 5 : ℝ) / ‖rr y‖ ^ (18 / 5 : ℝ) := by gcongr
      _ = ‖rr y‖ ^ (-(9 / 5) : ℝ) := by rw [← Real.rpow_sub hrpos]; norm_num
      _ ≤ Real.exp u ^ (-(9 / 5) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos u) hrn (by norm_num)
      _ = _ := by rw [← Real.exp_mul]; congr 1; ring
  rw [mul_div_assoc]; gcongr

lemma FF_bottom {P : ℂ} (hσ : 1 ≤ P.re) {T : ℝ} (hT : 0 ≤ T) :
    ‖∫ x : ℝ in (0 : ℝ)..T, FF P ((x : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.exp (-(P.im * (Real.pi / 2))) := by
  have a1 : (-(9 / 5) : ℝ) < 0 := by norm_num
  have hgi : IntegrableOn (fun u : ℝ => Real.exp (-(P.im * (Real.pi / 2))) *
      Real.exp (-(9 / 5) * u)) (Ioi 0) := (integrableOn_exp_mul_Ioi a1 0).const_mul _
  rw [intervalIntegral.integral_of_le hT]
  refine (norm_integral_le_of_norm_le (hgi.mono_set Ioc_subset_Ioi_self) ?_).trans ?_
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_
    exact FF_bottom_pt hσ hs.1.le
  · refine (setIntegral_mono_set hgi ?_ Ioc_subset_Ioi_self.eventuallyLE).trans ?_
    · refine Eventually.of_forall fun s => ?_
      simp only [Pi.zero_apply]; positivity
    · rw [integral_const_mul, integral_exp_mul_Ioi a1]
      simp only [mul_zero, Real.exp_zero]
      have := Real.exp_pos (-(P.im * (Real.pi / 2)))
      linarith

lemma FF_right_pt {P : ℂ} (hσ : 1 ≤ P.re) (hτ : 0 < P.im) {T t : ℝ} (hT : 2 ≤ T)
    (h2 : t ≤ 0) : ‖FF P ((T : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 3 * T ^ (-(9 / 5) : ℝ) := by
  have hG := G_bounds
  set y : ℂ := (T : ℂ) + (t : ℂ) * Complex.I with hy
  have yre : y.re = T := by simp [hy]
  have yim : y.im = t := by simp [hy]
  have hT0 : 0 < T := by linarith
  have hrn : T ≤ ‖rr y‖ := by
    have := norm_sub_norm_le (Complex.exp y) 1
    rw [Complex.norm_exp, norm_one, yre] at this
    linarith [Real.add_one_le_exp T, show ‖Complex.exp y - 1‖ = ‖rr y‖ from rfl]
  have hw : 3 ≤ ‖ww y‖ := by
    rw [norm_ww]
    calc (3 : ℝ) ≤ 2 ^ (9 / 5 : ℝ) := by
          have : (3 : ℝ) = (3 ^ 5) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [this, show (9 / 5 : ℝ) = (9 : ℕ) * (1 / 5) by norm_num, Real.rpow_mul (by norm_num),
            Real.rpow_natCast]
          exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hphi : ‖ww y‖ ^ 2 / 3 ≤ ‖phi y‖ := by
    have e : phi y = ww y * (ww y - G) + 1 := by rw [phi]; ring
    have h3 : ‖ww y‖ - G ≤ ‖ww y - G‖ := by
      have := norm_sub_norm_le (ww y) (G : ℂ)
      rwa [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    have h4 : ‖ww y * (ww y - G)‖ - 1 ≤ ‖phi y‖ := by
      have := norm_sub_norm_le (ww y * (ww y - G)) (-1)
      rwa [sub_neg_eq_add, ← e, norm_neg, norm_one] at this
    rw [norm_mul] at h4
    nlinarith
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
  have ht := (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).norm
  rw [hI] at ht
  set S := (1 / P.im) ^ (14 / 5 : ℝ) * Real.Gamma (14 / 5) +
      Real.exp (-(P.im * (Real.pi / 2))) + 2 * Real.pi * ‖resA P‖ with hS
  have hr0 : Tendsto (fun T : ℝ => S + 3 * T ^ (-(9 / 5) : ℝ) * (Real.pi / 2)) atTop
      (𝓝 (S + 3 * 0 * (Real.pi / 2))) :=
    (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 5)).const_mul _).mul_const _).const_add _
  rw [mul_zero, zero_mul, add_zero] at hr0
  refine le_of_tendsto_of_tendsto ht hr0 ?_
  filter_upwards [eventually_ge_atTop (max 2 (ell + 1))] with T hT
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTl : ell < T := by linarith [(le_max_right 2 (ell + 1)).trans hT]
  obtain ⟨L, hL⟩ := FF_pole P
  have H := rect_residue (f := FF P) (T := T) (h := Real.pi / 2) (p := y1) (c := resA P) (L := L)
    (by rw [y1_re]; exact ell_pos) (by rw [y1_re]; exact hTl) (by rw [y1_im]; linarith)
    (by rw [y1_im]; linarith)
    (fun z h1 h2 hz => (FF_cont P h1.1 h2.1 h2.2 hz).continuousWithinAt)
    (fun z h1 h2 hz => FF_diff P ⟨h1.1.le, h2.1.le, h2.2.le, fun h => by
      have := h1.1; simp [h] at this⟩ hz) hL
  have htop : (∫ x : ℝ in (0 : ℝ)..T, FF P ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) =
      ∫ x : ℝ in (0 : ℝ)..T, FF P x := by simp
  rw [htop] at H
  have hb := FF_bottom hσ (T := T) (by linarith)
  have hl := FF_left P hτ
  have hr : ‖∫ y : ℝ in (-(Real.pi / 2))..0, FF P (((T : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      3 * T ^ (-(9 / 5) : ℝ) * (Real.pi / 2) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(Real.pi / 2)) (b := 0)
      (f := fun y : ℝ => FF P (((T : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      (C := 3 * T ^ (-(9 / 5) : ℝ)) (fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        exact FF_right_pt hσ hτ hT2 ht.2)
    rwa [sub_neg_eq_add, zero_add, abs_of_pos (by linarith)] at h
  set Bt := ∫ x : ℝ in (0 : ℝ)..T, FF P ((x : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)
  set Rt := ∫ y : ℝ in (-(Real.pi / 2))..0, FF P (((T : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  set Lf := ∫ y : ℝ in (-(Real.pi / 2))..0, FF P (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  have key : (∫ x : ℝ in (0 : ℝ)..T, FF P x) =
      Bt + Complex.I * Rt - Complex.I * Lf - 2 * Real.pi * Complex.I * resA P := by
    linear_combination -H
  simp only [id]
  rw [key]
  have hn : ‖2 * (Real.pi : ℂ) * Complex.I * resA P‖ = 2 * Real.pi * ‖resA P‖ := by
    simp [abs_of_pos hπ]
  calc _ ≤ ‖Bt‖ + ‖Complex.I * Rt‖ + ‖Complex.I * Lf‖ + ‖2 * (Real.pi : ℂ) * Complex.I * resA P‖ :=
        (norm_sub_le _ _).trans (add_le_add_left
          ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
    _ = ‖Bt‖ + ‖Rt‖ + ‖Lf‖ + 2 * Real.pi * ‖resA P‖ := by rw [hn]; simp
    _ ≤ _ := by rw [hS]; linarith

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
  rw [sym_norm hκ hr]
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

lemma cpow45_norm (P : ℂ) : ‖P ^ (-(4 / 5) : ℂ)‖ = ‖P‖ ^ (-(4 / 5) : ℝ) := by
  rw [← Complex.norm_cpow_real]; push_cast; rfl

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
        rw [cpow45_norm]; exact Real.rpow_le_one_of_one_le_of_nonpos hPn (by norm_num)
      calc _ ≤ ‖N_B P‖ + ‖(Real.Gamma (4 / 5) : ℂ) * P ^ (-(4 / 5) : ℂ)‖ := norm_sub_le _ _
        _ ≤ Ib + Real.Gamma (4 / 5) * 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg g45.le]
          gcongr; exact sym_bdd dens_b hσ0.le
        _ = Ib + Real.Gamma (4 / 5) := by ring
        _ ≤ (Ib + Real.Gamma (4 / 5)) * 15 ^ (9 / 5 : ℝ) * P.re ^ (-(9 / 5) : ℝ) :=
          small_range hσ h6 (by positivity) (by norm_num)
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

end AIM397.Kernels
