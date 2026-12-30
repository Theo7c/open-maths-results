import Mathlib
/-!
# The entire function `cos √z`
-/
open Filter Topology

namespace Nufft

/-- `cos √z`, an entire function of `z`. -/
noncomputable def cosqC (z : ℂ) : ℂ := Complex.cos (z ^ (1/2 : ℂ))

/-- `cos √x` for real `x` (it is `cosh √(-x)` for `x ≤ 0`). -/
noncomputable def cosq (x : ℝ) : ℝ := (cosqC x).re

lemma cpow_half_sq (z : ℂ) : (z ^ (1/2 : ℂ))^2 = z := by
  have := Complex.cpow_nat_inv_pow z (n := 2) (by norm_num)
  simpa using this

lemma cosqC_eq {z w : ℂ} (h : w^2 = z) : cosqC z = Complex.cos w := by
  unfold cosqC
  have h2 : (z ^ (1/2 : ℂ))^2 = w^2 := by rw [cpow_half_sq, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
  · rw [h]
  · rw [h, Complex.cos_neg]

lemma cosqC_sq (w : ℂ) : cosqC (w^2) = Complex.cos w := cosqC_eq rfl

lemma differentiable_cosqC : Differentiable ℂ cosqC := by
  have hd : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ cosqC z := by
    intro z hz
    by_cases hs : z ∈ Complex.slitPlane
    · unfold cosqC
      exact Complex.differentiableAt_cos.comp z
        ((differentiableAt_id).cpow_const hs)
    · have hs' : -z ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hs ⊢
        push Not at hs
        left
        have : z.re ≠ 0 := fun h => hz (Complex.ext h hs.2)
        simp only [Complex.neg_re]
        have := lt_of_le_of_ne hs.1 this
        linarith
      have : cosqC = fun z => Complex.cos (Complex.I * (-z) ^ (1/2 : ℂ)) := by
        ext z
        refine cosqC_eq ?_
        rw [mul_pow, cpow_half_sq, Complex.I_sq]; ring
      rw [this]
      exact Complex.differentiableAt_cos.comp z
        (((differentiableAt_id.neg).cpow_const hs').const_mul _)
  have hc : ContinuousAt cosqC 0 := by
    unfold cosqC
    refine Complex.continuous_cos.continuousAt.comp ?_
    have h : ContinuousAt (fun x : ℂ × ℂ => x.1 ^ x.2) (0, 1/2) :=
      Complex.continuousAt_cpow_zero_of_re_pos (by norm_num)
    exact ContinuousAt.comp (f := fun z : ℂ => (z, (1/2 : ℂ))) (x := 0) h (by fun_prop)
  intro z
  by_cases hz : z = 0
  · subst hz
    have := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (f := cosqC) (s := Set.univ) (c := 0) univ_mem).mp
      ⟨fun z hz => (hd z hz.2).differentiableWithinAt, hc⟩
    exact this.differentiableAt univ_mem
  · exact hd z hz

lemma cosqC_real (x : ℝ) : cosqC x = cosq x := by
  unfold cosq
  rcases le_total 0 x with h | h
  · have : cosqC x = Complex.cos (Real.sqrt x) := cosqC_eq (by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h])
    rw [this, ← Complex.ofReal_cos, Complex.ofReal_re]
  · have : cosqC x = Complex.cos (Real.sqrt (-x) * Complex.I) := cosqC_eq (by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
      push_cast; ring)
    rw [this, Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.ofReal_re]

lemma cosq_sq (x : ℝ) : cosq (x^2) = Real.cos x := by
  unfold cosq
  rw [Complex.ofReal_pow, cosqC_sq, ← Complex.ofReal_cos, Complex.ofReal_re]

lemma cosq_neg_sq (x : ℝ) : cosq (-x^2) = Real.cosh x := by
  unfold cosq
  have : cosqC ((-x^2 : ℝ) : ℂ) = Complex.cos (x * Complex.I) := cosqC_eq (by
      rw [mul_pow, Complex.I_sq]; push_cast; ring)
  rw [this, Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.ofReal_re]

lemma abs_cosq_le {x : ℝ} (hx : 0 ≤ x) : |cosq x| ≤ 1 := by
  rw [← Real.sq_sqrt hx, cosq_sq]; exact Real.abs_cos_le_one _

/-- `‖cos z‖ ≤ e^{|Im z|}`. -/
lemma norm_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have h1 : (z * Complex.I).re = -z.im := by simp
  have h2 : (-z * Complex.I).re = z.im := by simp
  rw [h1, h2]
  have := Real.exp_le_exp.mpr (neg_le_abs z.im)
  have := Real.exp_le_exp.mpr (le_abs_self z.im)
  linarith

lemma norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num), norm_mul, Complex.norm_I,
    mul_one]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have h1 : (z * Complex.I).re = -z.im := by simp
  have h2 : (-z * Complex.I).re = z.im := by simp
  rw [h1, h2]
  have := Real.exp_le_exp.mpr (neg_le_abs z.im)
  have := Real.exp_le_exp.mpr (le_abs_self z.im)
  linarith

/-- If `r² = t² - d` with `d ≥ 0` then `|Im r| ≤ |Im t| + √d`. -/
lemma im_sqrt_le {r t : ℂ} {d : ℝ} (hd : 0 ≤ d) (h : r^2 = t^2 - d) :
    |r.im| ≤ |t.im| + Real.sqrt d := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  have key : r.im^2 ≤ t.im^2 + d := by
    by_contra hc
    push Not at hc
    have hx : t.re^2 < r.re^2 := by nlinarith
    have hp : r.re * r.im = t.re * t.im := by linarith
    have hp2 : r.re^2 * r.im^2 = t.re^2 * t.im^2 := by rw [← mul_pow, hp, mul_pow]
    nlinarith [mul_pos (sub_pos.mpr hx) (lt_of_le_of_lt (by positivity : 0 ≤ t.im^2 + d) hc),
      mul_nonneg (sq_nonneg t.re) (by linarith : 0 ≤ r.im^2 - t.im^2)]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith [Real.sq_sqrt hd, sq_abs t.im, abs_nonneg t.im, Real.sqrt_nonneg d,
    mul_nonneg (abs_nonneg t.im) (Real.sqrt_nonneg d)]

/-- Growth of `cos (τ √(t² - d))`. -/
lemma cosqC_growth {τ d : ℝ} (hτ : 0 ≤ τ) (hd : 0 ≤ d) (t : ℂ) :
    ‖cosqC (τ^2 * (t^2 - d))‖ ≤ Real.exp (τ * Real.sqrt d) * Real.exp (τ * |t.im|) := by
  set r := (t^2 - d : ℂ) ^ (1/2 : ℂ)
  have hr : r^2 = t^2 - d := cpow_half_sq _
  have : cosqC (τ^2 * (t^2 - d)) = Complex.cos (τ * r) := cosqC_eq (by rw [mul_pow, hr])
  rw [this, ← Real.exp_add]
  refine (norm_cos_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hτ]
  nlinarith [im_sqrt_le hd hr]

end Nufft
