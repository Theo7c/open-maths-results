import ROBIN.Triangle
import ROBIN.Disc
open MeasureTheory Set Metric
open scoped Real ENNReal

/-! Theorem 1 (`α < 0`). The paper's trial function `(1 - x/δ)₊` is not `C¹`; its square is,
and gives a slightly better constant. -/
namespace RobinDisc
variable {h : ℝ}

lemma hasDerivAt_pos_pow (n : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ (n+2)) ((n+2) * max y 0 ^ (n+1)) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have : (fun y : ℝ => max y 0 ^ (n+2)) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with x hx
      rw [max_eq_right (le_of_lt hx)]; simp
    rw [max_eq_right hy.le]
    simpa using (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq this
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have : (fun x : ℝ => max x 0 ^ (n+2)) =O[nhds 0] fun x => x ^ (n+2) := by
      refine Asymptotics.isBigO_of_le _ fun x => ?_
      rw [norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self x) (abs_nonneg x)
    simpa using this.trans_isLittleO (Asymptotics.isLittleO_pow_id (by omega : 1 < n+2))
  · have : (fun y : ℝ => max y 0 ^ (n+2)) =ᶠ[nhds y] fun y => y ^ (n+2) := by
      filter_upwards [Ioi_mem_nhds hy] with x hx
      rw [max_eq_left (le_of_lt hx)]
    rw [max_eq_left hy.le]
    simpa using (hasDerivAt_pow (n+2) y).congr_of_eventuallyEq this

lemma cut_deriv (δ : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => max (δ - x) 0 ^ (n+2)) (-((n+2) * max (δ - x) 0 ^ (n+1))) x := by
  have := (hasDerivAt_pos_pow n (δ - x)).comp x ((hasDerivAt_id x).const_sub δ)
  exact this.congr_deriv (by ring)

lemma cut_int {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : ℕ) :
    ∫ x in (0:ℝ)..1, max (δ - x) 0 ^ (n+1) = δ^(n+2)/(n+2) := by
  have hn : (n:ℝ) + 2 ≠ 0 := by positivity
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => -(max (δ - x) 0 ^ (n+2))/(n+2))
      (max (δ - x) 0 ^ (n+1)) x := fun x _ => by
    refine ((cut_deriv δ n x).neg.div_const _).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [max_eq_right (by linarith : δ - 1 ≤ 0), sub_zero, max_eq_left h0]
  simp; ring

lemma cut_int_mul {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : ℕ) :
    ∫ x in (0:ℝ)..1, max (δ - x) 0 ^ (n+1) * x = δ^(n+3)/((n+2)*(n+3)) := by
  have e : ∀ x : ℝ, max (δ - x) 0 ^ (n+1) * x = δ * max (δ - x) 0 ^ (n+1) - max (δ - x) 0 ^ (n+1+1) := by
    intro x
    rcases le_total (δ - x) 0 with hx | hx
    · rw [max_eq_right hx]; simp
    · rw [max_eq_left hx]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    cut_int h0 h1, cut_int h0 h1]
  push_cast; field_simp; ring

/-- Explicit bound: `F(T_h;-a) ≤ -9a²/(40 h (1+h)²)` when `20 h (1+h) ≤ 3a`. -/
lemma tri_neg (hh : 0 < h) {a : ℝ} (ha : 0 < a) (hδ : 20*h*(1+h) ≤ 3*a) :
    FE (tri h) (-a) ≤ ((-(9*a^2/(40*h*(1+h)^2)) : ℝ) : EReal) := by
  set s := √(1 + h^2) with hsdef
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by nlinarith)
  set δ := 20*h*(1+h)/(3*a) with hδd
  have d0 : 0 < δ := by positivity
  have d1 : δ ≤ 1 := (div_le_one (by positivity)).2 hδ
  have q : ∫ z in tri h, (max (δ - z.re) 0 ^ 2) ^ 2 = h*δ^6/15 := by
    rw [tri_integral hh (fun x => (max (δ - x) 0 ^ 2)^2) (by fun_prop)]
    have : ∀ x : ℝ, (max (δ - x) 0 ^ 2)^2 * x = max (δ - x) 0 ^ (3+1) * x := fun x => by ring
    simp_rw [this]
    rw [cut_int_mul d0.le d1]; push_cast; ring
  have en := tri_energy hh (-a / perimeter (tri h)) (fun x => max (δ - x) 0 ^ 2)
    (fun x => -(2 * max (δ - x) 0)) (fun x => by simpa using cut_deriv δ 0 x) (by fun_prop)
  have i1 : ∫ x in (0:ℝ)..1, (-(2 * max (δ - x) 0))^2 * x = δ^4/3 := by
    have : ∀ x : ℝ, (-(2 * max (δ - x) 0))^2 * x = 4 * (max (δ - x) 0 ^ (1+1) * x) := fun x => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, cut_int_mul d0.le d1]; push_cast; ring
  have i2 : ∫ x in (0:ℝ)..1, (max (δ - x) 0 ^ 2)^2 = δ^5/5 := by
    have : ∀ x : ℝ, (max (δ - x) 0 ^ 2)^2 = max (δ - x) 0 ^ (3+1) := fun x => by ring
    simp_rw [this]
    rw [cut_int d0.le d1]; push_cast; ring
  have ad : Adm (tri h) (fun z => max (δ - z.re) 0 ^ 2) := by
    refine ⟨?_, by rw [q]; positivity⟩
    have : ContDiff ℝ 1 fun x : ℝ => max (δ - x) 0 ^ 2 := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x => (cut_deriv δ 0 x).differentiableAt, ?_⟩
      have : deriv (fun x : ℝ => max (δ - x) 0 ^ 2) = fun x => -(2 * max (δ - x) 0) := by
        ext x; simpa using (cut_deriv δ 0 x).deriv
      rw [this]; fun_prop
    exact this.comp Complex.reCLM.contDiff
  refine (iInf_le _ ⟨_, ad⟩).trans (EReal.coe_le_coe_iff.2 ?_)
  rw [i1, i2, tri_perimeter hh, ← hsdef, max_eq_right (by linarith : δ - 1 ≤ 0)] at en
  dsimp only
  rw [quot, q, tri_area hh, tri_perimeter hh, ← hsdef, en]
  have hp : 0 < 2*s + 2*h := by positivity
  have k : 1/(1+h) ≤ 2*s/(2*s+2*h) := by
    rw [div_le_div_iff₀ (by positivity) hp]; nlinarith
  have e1 : h * ((2*h*(δ^4/3) + -a/(2*s+2*h) * (2*s*(δ^5/5) + 2*h*(0^2)^2)) / (h*δ^6/15)) =
      10*h/δ^2 - 3*a/δ * (2*s/(2*s+2*h)) := by
    field_simp; ring
  rw [e1]
  have k2 := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 3*a/δ)
  have e2 : 10*h/δ^2 - 3*a/δ * (1/(1+h)) = -(9*a^2/(40*h*(1+h)^2)) := by
    rw [hδd]; field_simp; ring
  linarith

theorem theorem1 : Theorem1 := by
  intro α hα
  obtain ⟨a, rfl⟩ : ∃ a, α = -a := ⟨-α, by ring⟩
  have ha : 0 < a := by linarith
  rw [abs_neg, abs_of_pos ha]
  refine ⟨?_, ?_⟩
  · rw [EReal.eq_bot_iff_forall_lt]
    intro c
    set M := |c| + 1
    have hM : 0 < M := by positivity
    set h := min 1 (min (3*a/40) (9*a^2/(160*M)))
    have hh : 0 < h := by positivity
    have h1 : h ≤ 1 := min_le_left _ _
    have h2 : h ≤ 3*a/40 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : h ≤ 9*a^2/(160*M) := (min_le_right _ _).trans (min_le_right _ _)
    refine ((iInf_le _ ⟨tri h, dom_tri hh⟩).trans (tri_neg hh ha (by nlinarith))).trans_lt
      (EReal.coe_lt_coe_iff.2 ?_)
    have h4 : M ≤ 9*a^2/(40*h*(1+h)^2) := by
      rw [le_div_iff₀ (by positivity)] at h3 ⊢
      have : (1+h)^2 ≤ 4 := by nlinarith
      calc M*(40*h*(1+h)^2) ≤ M*(40*h*4) := by gcongr
        _ = h*(160*M) := by ring
        _ ≤ _ := h3
    have := neg_abs_le c
    have : M = |c| + 1 := rfl
    linarith
  · set h := a/(12+4*a) with hd
    have hh : 0 < h := by positivity
    have e : h*(12+4*a) = a := by rw [hd]; field_simp
    have h1 : h < 1/4 := by rw [hd, div_lt_iff₀ (by positivity)]; linarith
    have h2 : 12*h < a := by nlinarith
    refine ⟨dom_tri hh, (tri_neg hh ha (by nlinarith)).trans_lt
      ((EReal.coe_lt_coe_iff.2 ?_).trans_le (disc_lowerE (-a)))⟩
    have p := Real.pi_gt_three
    have b1 : a^2/(4*π) ≤ a^2/12 := by gcongr; linarith
    have b2 : a + a^2/12 < 9*a^2/(40*h*(1+h)^2) := by
      rw [lt_div_iff₀ (by positivity)]
      have : (1+h)^2 ≤ 25/16 := by nlinarith
      calc (a + a^2/12)*(40*h*(1+h)^2) ≤ (a + a^2/12)*(40*h*(25/16)) := by gcongr
        _ = a*h*(12+4*a)*(125/24) - a*h*a*(125/8) := by ring
        _ < 9*a^2 := by
          have : a*h*(12+4*a) = a^2 := by rw [mul_assoc, e]; ring
          rw [this]; nlinarith [mul_pos (mul_pos ha hh) ha, sq_pos_of_pos ha]
    have : (-a - (-a)^2/(4*π)) = -(a + a^2/(4*π)) := by ring
    rw [this]; linarith

end RobinDisc

#print axioms RobinDisc.theorem1
