import NonrealZero.Kernel

/-! The complex denominator: algebraic bounds, its only zero in the strip, and its derivative. -/

open MeasureTheory Set Filter Topology

namespace AIM397.NonrealZero

/-- `r = e^y - 1`. -/
noncomputable def rr (y : ℂ) : ℂ := Complex.exp y - 1

/-- `r^{9/5}` with the principal power. -/
noncomputable def ww (y : ℂ) : ℂ := rr y ^ (9 / 5 : ℂ)

/-- `d(r)` at `r = e^y - 1`, for complex `y`. -/
noncomputable def phi (y : ℂ) : ℂ := ww y ^ 2 - G * ww y + 1

lemma normSq_phi (a b : ℝ) :
    Complex.normSq ((⟨a, b⟩ : ℂ) ^ 2 - G * ⟨a, b⟩ + 1) =
      1 + 2 * G * (-a) + (G ^ 2 + 2) * a ^ 2 + (G ^ 2 - 2) * b ^ 2
        + 2 * G * (-a) * (a ^ 2 + b ^ 2) + (a ^ 2 + b ^ 2) ^ 2 := by
  simp [Complex.normSq_apply, pow_two]; ring

lemma quad_bounds {w : ℂ} (hw : w.re ≤ 0) :
    1 ≤ ‖w ^ 2 - G * w + 1‖ ∧ ‖w‖ ^ 2 ≤ ‖w ^ 2 - G * w + 1‖ ∧
      ‖w - G‖ ≤ G * ‖w ^ 2 - G * w + 1‖ := by
  obtain ⟨a, b⟩ := w
  have ha : a ≤ 0 := hw
  have hG := G_bounds
  have hG2 := G_sq
  have hN := normSq_phi a b
  rw [Complex.normSq_eq_norm_sq] at hN
  set N := ‖(⟨a, b⟩ : ℂ) ^ 2 - G * ⟨a, b⟩ + 1‖
  have hN0 : 0 ≤ N := norm_nonneg _
  have hw2 : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have t1 : 0 ≤ G * (-a) := mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ (G - 1) * b ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have t3 : 0 ≤ (G ^ 2 + 2) * a ^ 2 := by positivity
  have t4 : 0 ≤ G * (-a) * (a ^ 2 + b ^ 2) := mul_nonneg t1 (by positivity)
  have t5 : (G ^ 2 - 2) * b ^ 2 = (G - 1) * b ^ 2 := by rw [hG2]; ring
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ hN0
    nlinarith [sq_nonneg (a ^ 2 + b ^ 2)]
  · rw [hw2]
    refine le_of_sq_le_sq ?_ hN0
    nlinarith
  · have hGN : 0 ≤ G * N := mul_nonneg (by linarith) hN0
    refine le_of_sq_le_sq ?_ hGN
    have e : ‖(⟨a, b⟩ : ℂ) - G‖ ^ 2 = (a - G) ^ 2 + b ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    rw [e, mul_pow, hN, hG2]
    have hG3 : G * (G * (-a)) = (G + 1) * (-a) := by rw [← hG2]; ring
    have u2 : 0 ≤ (G + 1) * (2 * (G * (-a) * (a ^ 2 + b ^ 2)) + (a ^ 2 + b ^ 2) ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    have u3 : (G + 1) * (G + 1 - 2) = G := by nlinarith
    have u4 : (G + 1) * ((G + 1 - 2) * b ^ 2) = G * b ^ 2 := by rw [← mul_assoc, u3]
    have u5 : 0 ≤ (G - 1) * b ^ 2 := t2
    have u6 : 0 ≤ ((G + 1) * (G + 1 + 2) - 1) * a ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    have u7 : 0 ≤ G * (G * (-a)) := mul_nonneg (by linarith) t1
    nlinarith

/-- The sector used on the segment and on the horizontal part. -/
lemma sector_re {r : ℂ} (h1 : r.re ≤ 0) (h2 : r.im < 0) (h3 : r.im ≤ r.re) :
    (r ^ (9 / 5 : ℂ)).re ≤ 0 := by
  have hr0 : r ≠ 0 := fun h => by simp [h] at h2
  have hn : 0 < ‖r‖ := norm_pos_iff.2 hr0
  have hπ := Real.pi_pos
  have a1 : -Real.pi < r.arg := Complex.neg_pi_lt_arg r
  have a2 : r.arg < 0 := Complex.arg_neg_iff.2 h2
  have hcos : ‖r‖ * Real.cos r.arg = r.re := Complex.norm_mul_cos_arg r
  have hsin : ‖r‖ * Real.sin r.arg = r.im := Complex.norm_mul_sin_arg r
  have a3 : r.arg ≤ -(Real.pi / 2) := by
    by_contra h
    have : 0 < Real.cos r.arg := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    nlinarith [mul_pos hn this]
  have a4 : -(3 * Real.pi / 4) ≤ r.arg := by
    by_contra h
    push Not at h
    have hc : Real.cos (r.arg + Real.pi / 4) < 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four, ← sub_mul] at hc
    have hs2 : (0 : ℝ) < √2 / 2 := by positivity
    have : Real.cos r.arg - Real.sin r.arg < 0 := by
      by_contra h'
      push Not at h'
      linarith [mul_nonneg h' hs2.le]
    nlinarith [mul_pos hn (neg_pos.2 this)]
  have e : (9 / 5 : ℂ) = ((9 / 5 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.cpow_ofReal_re]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  rw [← Real.cos_neg]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

/-! ### The strip -/

/-- The closed half strip without its corner. -/
def Strip (y : ℂ) : Prop := 0 ≤ y.re ∧ -(Real.pi / 2) ≤ y.im ∧ y.im ≤ 0 ∧ y ≠ 0

lemma rr_re (y : ℂ) : (rr y).re = Real.exp y.re * Real.cos y.im - 1 := by
  simp [rr, Complex.exp_re]

lemma rr_im (y : ℂ) : (rr y).im = Real.exp y.re * Real.sin y.im := by
  simp [rr, Complex.exp_im]

lemma rr_im_neg {y : ℂ} (h2 : -(Real.pi / 2) ≤ y.im) (h3 : y.im < 0) : (rr y).im < 0 := by
  rw [rr_im]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _)
    (Real.sin_neg_of_neg_of_neg_pi_lt h3 (by linarith [Real.pi_pos]))

lemma strip_cases {y : ℂ} (h : Strip y) : (rr y).im < 0 ∨ ((rr y).im = 0 ∧ 0 < (rr y).re) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases h3.lt_or_eq with h3 | h3
  · exact Or.inl (rr_im_neg h2 h3)
  · right
    have : 0 < y.re := lt_of_le_of_ne h1 fun h => h4 (Complex.ext h.symm h3)
    rw [rr_im, rr_re, h3]
    simpa using this

lemma rr_slit {y : ℂ} (h : Strip y) : rr y ∈ Complex.slitPlane := by
  rcases strip_cases h with h | h
  · exact Or.inr h.ne
  · exact Or.inl h.2

lemma rr_arg {y : ℂ} (h : Strip y) : (rr y).arg ≤ 0 := by
  rcases strip_cases h with h | h
  · exact (Complex.arg_neg_iff.2 h).le
  · exact (Complex.arg_eq_zero_iff.2 ⟨h.2.le, h.1⟩).le

lemma y_slit {y : ℂ} (h : Strip y) : y ∈ Complex.slitPlane := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases h3.lt_or_eq with h3 | h3
  · exact Or.inr h3.ne
  · exact Or.inl (lt_of_le_of_ne h1 fun h => h4 (Complex.ext h.symm h3))

/-! ### The point `y_1` -/

lemma cos18_pos : 1 < 2 * Real.cos (Real.pi / 18) := by
  have : Real.cos (Real.pi / 3) < Real.cos (Real.pi / 18) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at this
  linarith

lemma ell_pos : 0 < ell := Real.log_pos cos18_pos

lemma y1_re : y1.re = ell := by simp [y1]
lemma y1_im : y1.im = -(Real.pi / 18) := by simp [y1]

lemma y1_strip : Strip y1 := by
  have := Real.pi_pos
  refine ⟨by rw [y1_re]; exact ell_pos.le, by rw [y1_im]; linarith, by rw [y1_im]; linarith, ?_⟩
  intro h
  have := ell_pos
  rw [← y1_re, h] at this
  simp at this

lemma rr_y1 : rr y1 = Complex.exp (((-(Real.pi / 9) : ℝ) : ℂ) * Complex.I) := by
  have h : ((2 * Real.cos (Real.pi / 18) : ℝ) : ℂ) = Complex.exp (ell : ℂ) := by
    rw [ell, ← Complex.ofReal_exp, Real.exp_log (by linarith [cos18_pos])]
  have h2 : Complex.exp y1 =
      Complex.exp (ell : ℂ) * Complex.exp (((-(Real.pi / 18) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, y1]; congr 1; push_cast; ring
  have h3 : (2 : ℂ) * Complex.cos ((Real.pi / 18 : ℝ) : ℂ) =
      Complex.exp (((Real.pi / 18 : ℝ) : ℂ) * Complex.I)
        + Complex.exp (-((Real.pi / 18 : ℝ) : ℂ) * Complex.I) := Complex.two_cos _
  rw [rr, h2, ← h]
  push_cast at h3 ⊢
  rw [h3, add_mul, ← Complex.exp_add, ← Complex.exp_add]
  rw [show (Real.pi / 18 : ℂ) * Complex.I + -(Real.pi / 18 : ℂ) * Complex.I = 0 by ring,
    Complex.exp_zero, show -(Real.pi / 18 : ℂ) * Complex.I + -(Real.pi / 18 : ℂ) * Complex.I
      = -(Real.pi / 9 : ℂ) * Complex.I by ring]
  ring

lemma log_rr_y1 : Complex.log (rr y1) = ((-(Real.pi / 9) : ℝ) : ℂ) * Complex.I := by
  have := Real.pi_pos
  rw [rr_y1, Complex.log_exp] <;> simp <;> linarith

lemma rr_y1_cpow (s : ℂ) :
    rr y1 ^ s = Complex.exp (((-(Real.pi / 9) : ℝ) : ℂ) * Complex.I * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (rr_slit y1_strip)), log_rr_y1]

lemma quad_factor (w : ℂ) : w ^ 2 - G * w + 1 =
    (w - Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I)) *
      (w - Complex.exp (-((Real.pi / 5 : ℝ) : ℂ) * Complex.I)) := by
  have h := Complex.two_cos ((Real.pi / 5 : ℝ) : ℂ)
  have h1 : Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-((Real.pi / 5 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have hG : (G : ℂ) = 2 * Complex.cos ((Real.pi / 5 : ℝ) : ℂ) := by
    rw [G, Complex.ofReal_mul, Complex.ofReal_cos]; norm_num
  rw [hG, h]
  linear_combination -h1

lemma ww_y1 : ww y1 = Complex.exp (-((Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
  rw [ww, rr_y1_cpow]; congr 1; push_cast; ring

lemma phi_y1 : phi y1 = 0 := by
  rw [phi, quad_factor, ww_y1]; simp

/-- `y_1` is the only zero of `d(e^y-1)` in the closed half strip. -/
theorem phi_ne_zero {y : ℂ} (h : Strip y) (hy : y ≠ y1) : phi y ≠ 0 := by
  intro h0
  have hπ := Real.pi_pos
  have hr0 := Complex.slitPlane_ne_zero (rr_slit h)
  have a1 := Complex.neg_pi_lt_arg (rr y)
  have a2 := rr_arg h
  have key : ∃ (e : ℝ) (k : ℤ), (e = 1 ∨ e = -1) ∧
      (9 / 5) * Real.log ‖rr y‖ = 0 ∧ (9 / 5) * (rr y).arg = e * (Real.pi / 5) + k * (2 * Real.pi) := by
    have aux : ∀ e : ℝ, ww y = Complex.exp (((e * (Real.pi / 5) : ℝ) : ℂ) * Complex.I) →
        ∃ k : ℤ, (9 / 5) * Real.log ‖rr y‖ = 0 ∧
          (9 / 5) * (rr y).arg = e * (Real.pi / 5) + k * (2 * Real.pi) := by
      intro e he
      rw [ww, Complex.cpow_def_of_ne_zero hr0, Complex.exp_eq_exp_iff_exists_int] at he
      obtain ⟨k, hk⟩ := he
      have e95 : (9 / 5 : ℂ) = ((9 / 5 : ℝ) : ℂ) := by push_cast; rfl
      rw [e95] at hk
      refine ⟨k, ?_, ?_⟩
      · have := congrArg Complex.re hk
        simp [Complex.log_re] at this
        simp [this]
      · have := congrArg Complex.im hk
        simp [Complex.log_im] at this
        linarith
    rw [phi, quad_factor] at h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · obtain ⟨k, hk⟩ := aux 1 (by rw [sub_eq_zero.1 h0, one_mul])
      exact ⟨1, k, Or.inl rfl, hk⟩
    · obtain ⟨k, hk⟩ := aux (-1) (by rw [sub_eq_zero.1 h0]; congr 1; push_cast; ring)
      exact ⟨-1, k, Or.inr rfl, hk⟩
  obtain ⟨e, k, he, hl, ha⟩ := key
  have hk : k = 0 ∧ e = -1 := by
    have b1 : -9 < e + 10 * k := by
      by_contra hc; push Not at hc
      nlinarith
    have b2 : e + 10 * k ≤ 0 := by
      by_contra hc; push Not at hc
      nlinarith
    rcases he with rfl | rfl
    · exfalso
      have c1 : (-1 : ℝ) < k := by linarith
      have c2 : (k : ℝ) < 0 := by linarith
      have c1' : (-1 : ℤ) < k := by exact_mod_cast c1
      have c2' : k < 0 := by exact_mod_cast c2
      omega
    · have c1 : (-1 : ℝ) < k := by linarith
      have c2 : (k : ℝ) < 1 := by linarith
      have c1' : (-1 : ℤ) < k := by exact_mod_cast c1
      have c2' : k < 1 := by exact_mod_cast c2
      exact ⟨by omega, rfl⟩
  obtain ⟨rfl, rfl⟩ := hk
  have hlog : Complex.log (rr y) = Complex.log (rr y1) := by
    rw [log_rr_y1]
    apply Complex.ext
    · rw [Complex.log_re]; simp; simpa using hl
    · rw [Complex.log_im]; simp; push_cast at ha; linarith
  have hrr : rr y = rr y1 := by
    rw [← Complex.exp_log hr0, hlog, Complex.exp_log (Complex.slitPlane_ne_zero (rr_slit y1_strip))]
  have hexp : Complex.exp y = Complex.exp y1 := by simpa [rr] using hrr
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have him := congrArg Complex.im hm
  rw [Complex.add_im, y1_im] at him
  simp at him
  obtain ⟨_, h2, h3, _⟩ := h
  have c1 : (-1 : ℝ) < m := by
    by_contra hc; push Not at hc; nlinarith
  have c2 : (m : ℝ) < 1 := by
    by_contra hc; push Not at hc; nlinarith
  have c1' : (-1 : ℤ) < m := by exact_mod_cast c1
  have c2' : m < 1 := by exact_mod_cast c2
  have : m = 0 := by omega
  subst this
  exact hy (by simpa using hm)

lemma rr_hasDerivAt (y : ℂ) : HasDerivAt rr (Complex.exp y) y :=
  (Complex.hasDerivAt_exp y).sub_const 1

lemma ww_hasDerivAt {y : ℂ} (h : Strip y) :
    HasDerivAt ww (9 / 5 * rr y ^ (9 / 5 - 1 : ℂ) * Complex.exp y) y :=
  (rr_hasDerivAt y).cpow_const (rr_slit h)

lemma phi_hasDerivAt {y : ℂ} (h : Strip y) :
    HasDerivAt phi ((2 * ww y - G) * (9 / 5 * rr y ^ (9 / 5 - 1 : ℂ) * Complex.exp y)) y := by
  have hw := ww_hasDerivAt h
  refine (((hw.pow 2).sub (hw.const_mul (G : ℂ))).add_const 1).congr_deriv ?_
  push_cast; ring

lemma two_ww_y1 : 2 * ww y1 - G = -(2 * Real.sin (Real.pi / 5) : ℂ) * Complex.I := by
  have hG : (G : ℂ) = 2 * Complex.cos ((Real.pi / 5 : ℝ) : ℂ) := by
    rw [G, Complex.ofReal_mul, Complex.ofReal_cos]; norm_num
  rw [ww_y1, hG, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

lemma sin36_pos : 0 < Real.sin (Real.pi / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

lemma phi_deriv_y1_ne : deriv phi y1 ≠ 0 := by
  rw [(phi_hasDerivAt y1_strip).deriv, two_ww_y1, rr_y1_cpow]
  have h : (Real.sin (Real.pi / 5) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 sin36_pos.ne'
  simp only [ne_eq, mul_eq_zero, neg_eq_zero, Complex.exp_ne_zero, Complex.I_ne_zero, or_false,
    h]
  norm_num

end AIM397.NonrealZero
