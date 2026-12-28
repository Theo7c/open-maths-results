import NonrealZero.GammaLaplace
import NonrealZero.Rect
import NonrealZero.Strip

/-!
# The contour around the half strip

What the estimates of `N_B` (`Contour.lean`) and of `N_A` (`Kernels/Asymptotic.lean`) share: the size
of `r = e^y - 1` and of `phi` on each side, and the passage from bounds on the sides to a bound for
the integral over `(0,∞)`.
-/

open MeasureTheory Set Filter Topology

namespace AIM397.NonrealZero

/-! ### The real half-line -/

lemma rr_ofReal (u : ℝ) : rr (u : ℂ) = ((Real.exp u - 1 : ℝ) : ℂ) := by rw [rr]; push_cast; rfl

lemma ww_ofReal {u : ℝ} (hu : 0 ≤ u) :
    ww (u : ℂ) = (((Real.exp u - 1) ^ (9 / 5 : ℝ) : ℝ) : ℂ) := by
  rw [ww, rr_ofReal, Complex.ofReal_cpow (by linarith [Real.one_le_exp hu])]; push_cast; rfl

lemma phi_ofReal {u : ℝ} (hu : 0 ≤ u) : phi (u : ℂ) = ((d (Real.exp u - 1) : ℝ) : ℂ) := by
  rw [phi, ww_ofReal hu, d_eq (by linarith [Real.one_le_exp hu])]; push_cast; rfl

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

lemma seg_geom {s : ℝ} (h0 : 0 < s) (h1 : s ≤ Real.pi / 2) :
    ‖rr (((-s : ℝ) : ℂ) * Complex.I)‖ ≤ s ∧ (ww (((-s : ℝ) : ℂ) * Complex.I)).re ≤ 0 := by
  have hπ := Real.pi_pos
  obtain ⟨hq0, hq1, _⟩ := sinc_half h0 h1
  have hrs := rr_seg h0
  set y : ℂ := ((-s : ℝ) : ℂ) * Complex.I with hy
  have yre : y.re = 0 := by simp [hy]
  have yim : y.im = -s := by simp [hy]
  have ynorm : ‖y‖ = s := by rw [hy]; simp [abs_of_pos h0]
  constructor
  · have : ‖rr y / y‖ = Real.sin (s / 2) / (s / 2) := by
      rw [hrs, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hq0.le]
    rw [norm_div, ynorm, div_eq_iff h0.ne'] at this
    rw [this]; exact mul_le_of_le_one_left h0.le hq1
  · have hsinpos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hcosn : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
    refine sector_re ?_ (rr_im_neg (by rw [yim]; linarith) (by rw [yim]; linarith)) ?_
    · rw [rr_re, yre, yim, Real.exp_zero, one_mul]; linarith [Real.cos_le_one (-s)]
    · rw [rr_re, rr_im, yre, yim, Real.exp_zero, one_mul, one_mul, Real.cos_neg, Real.sin_neg]
      nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_le_one s, Real.cos_le_one s]

/-! ### The horizontal part `y = u - iπ/2` -/

lemma bottom_geom {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u ≤ ‖rr ((u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ∧
      ‖rr ((u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ^ (18 / 5 : ℝ) ≤
        ‖phi ((u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ := by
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
  exact ⟨hrn, p2⟩

/-- A power of `r` over `phi` decays exponentially on the horizontal part. -/
lemma bottom_decay {u k : ℝ} (hu : 0 ≤ u) (hk : k ≤ 18 / 5) :
    ‖rr ((u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ^ k /
        ‖phi ((u : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.exp ((k - 18 / 5) * u) := by
  obtain ⟨h1, h2⟩ := bottom_geom hu
  have h0 := (Real.exp_pos u).trans_le h1
  have hp := Real.rpow_pos_of_pos h0 (18 / 5 : ℝ)
  calc _ ≤ _ := div_le_div_of_nonneg_left (Real.rpow_nonneg h0.le k) hp h2
    _ = _ := (Real.rpow_sub h0 _ _).symm
    _ ≤ Real.exp u ^ (k - 18 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos u) h1 (by linarith)
    _ = _ := by rw [← Real.exp_mul, mul_comm]

/-! ### The far vertical side -/

lemma right_geom {T : ℝ} (t : ℝ) (hT : 2 ≤ T) :
    T ≤ ‖rr ((T : ℂ) + (t : ℂ) * Complex.I)‖ ∧ 3 ≤ ‖ww ((T : ℂ) + (t : ℂ) * Complex.I)‖ ∧
      ‖ww ((T : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / 3 ≤ ‖phi ((T : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hG := G_bounds
  set y : ℂ := (T : ℂ) + (t : ℂ) * Complex.I with hy
  have yre : y.re = T := by simp [hy]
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
  exact ⟨hrn, hw, hphi⟩

/-! ### From bounds on the sides to the integral over `(0,∞)` -/

/-- A pointwise bound on `(0,T]` by a function integrable on `(0,∞)`. -/
lemma norm_integral_le_Ioi {f : ℝ → ℂ} {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg : IntegrableOn g (Ioi 0)) (h0 : ∀ s, 0 < s → 0 ≤ g s)
    (hf : ∀ s, 0 < s → s ≤ T → ‖f s‖ ≤ g s) :
    ‖∫ s in (0 : ℝ)..T, f s‖ ≤ ∫ s in Ioi (0 : ℝ), g s := by
  rw [intervalIntegral.integral_of_le hT]
  refine (norm_integral_le_of_norm_le (hg.mono_set Ioc_subset_Ioi_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hf s hs.1 hs.2)).trans ?_
  exact setIntegral_mono_set hg ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => h0 s hs)
    Ioc_subset_Ioi_self.eventuallyLE

/-- The left side, parametrised by the distance to the corner. -/
lemma left_eq (f : ℂ → ℂ) :
    (∫ y : ℝ in (-(Real.pi / 2))..0, f (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ s : ℝ in (0 : ℝ)..(Real.pi / 2), f (((-s : ℝ) : ℂ) * Complex.I) := by
  have := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi / 2)
    (fun y : ℝ => f (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
  rw [neg_zero] at this
  rw [← this]; simp

/-- The residue theorem on `[0,T] × [-π/2,0]` as `T → ∞`, for `f` with one simple pole at `y_1`:
bounds `A` on the left side and `B` on the horizontal one, and decay on the far side. -/
theorem contour_bound {f : ℂ → ℂ} {c L : ℂ} {A B : ℝ} {ρ : ℝ → ℝ}
    (hc : ∀ z : ℂ, 0 ≤ z.re → -(Real.pi / 2) ≤ z.im → z.im ≤ 0 → z ≠ y1 →
      ContinuousWithinAt f {z | 0 ≤ z.re ∧ -(Real.pi / 2) ≤ z.im ∧ z.im ≤ 0} z)
    (hd : ∀ z : ℂ, Strip z → z ≠ y1 → DifferentiableAt ℂ f z)
    (hp : Tendsto (fun z => f z - c * (z - y1)⁻¹) (𝓝[≠] y1) (𝓝 L))
    (hi : IntegrableOn (fun u : ℝ => f u) (Ioi 0))
    (hA : ‖∫ s : ℝ in (0 : ℝ)..(Real.pi / 2), f (((-s : ℝ) : ℂ) * Complex.I)‖ ≤ A)
    (hB : ∀ T : ℝ, 0 ≤ T →
      ‖∫ x : ℝ in (0 : ℝ)..T, f ((x : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)‖ ≤ B)
    (hR : ∀ T t : ℝ, 2 ≤ T → t ≤ 0 → ‖f ((T : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ρ T)
    (hρ : Tendsto ρ atTop (𝓝 0)) :
    ‖(∫ u in Ioi (0 : ℝ), f u) + 2 * Real.pi * Complex.I * c‖ ≤ A + B := by
  have hπ := Real.pi_pos
  have ht := ((intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).add_const
    (2 * Real.pi * Complex.I * c)).norm
  have hr0 : Tendsto (fun T : ℝ => A + B + ρ T * (Real.pi / 2)) atTop (𝓝 (A + B)) := by
    simpa using (hρ.mul_const (Real.pi / 2)).const_add (A + B)
  refine le_of_tendsto_of_tendsto ht hr0 ?_
  filter_upwards [eventually_ge_atTop (max 2 (ell + 1))] with T hT
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTl : ell < T := by linarith [(le_max_right 2 (ell + 1)).trans hT]
  have H := rect_residue (f := f) (T := T) (h := Real.pi / 2) (p := y1) (c := c) (L := L)
    (by rw [y1_re]; exact ell_pos) (by rw [y1_re]; exact hTl) (by rw [y1_im]; linarith)
    (by rw [y1_im]; linarith) (fun z h1 h2 hz => hc z h1.1 h2.1 h2.2 hz)
    (fun z h1 h2 hz => hd z ⟨h1.1.le, h2.1.le, h2.2.le, fun h => by
      have := h1.1; simp [h] at this⟩ hz) hp
  have htop : (∫ x : ℝ in (0 : ℝ)..T, f ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) =
      ∫ x : ℝ in (0 : ℝ)..T, f x := by simp
  rw [htop, left_eq] at H
  have hb := hB T (by linarith)
  have hr := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(Real.pi / 2)) (b := 0)
    (f := fun y : ℝ => f ((T : ℂ) + (y : ℂ) * Complex.I)) (C := ρ T) (fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      exact hR T t hT2 ht.2)
  rw [sub_neg_eq_add, zero_add, abs_of_pos (by linarith)] at hr
  set Bt := ∫ x : ℝ in (0 : ℝ)..T, f ((x : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)
  set Rt := ∫ y : ℝ in (-(Real.pi / 2))..0, f ((T : ℂ) + (y : ℂ) * Complex.I)
  set Lf := ∫ s : ℝ in (0 : ℝ)..(Real.pi / 2), f (((-s : ℝ) : ℂ) * Complex.I)
  have key : (∫ x : ℝ in (0 : ℝ)..T, f x) + 2 * Real.pi * Complex.I * c =
      Bt + Complex.I * Rt - Complex.I * Lf := by
    linear_combination -H
  simp only [id]
  rw [key]
  calc _ ≤ ‖Bt‖ + ‖Complex.I * Rt‖ + ‖Complex.I * Lf‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ‖Bt‖ + ‖Rt‖ + ‖Lf‖ := by simp
    _ ≤ _ := by linarith

end AIM397.NonrealZero
