import Kernels.Symbols

/-! The Stieltjes transforms of `a` and `b`, by the residue theorem in the strip `|Im ζ| ≤ π`
(the keyhole contour after `z = e^ζ`):
`c ∫ a(r)/(p+r) dr = 1/(α(p-1)) - 1/(p^α-1)`, `c ∫ b(r)/(p+r) dr = 1/(α(p-1)) - p^{α-2}/(p^α-1)`. -/

open MeasureTheory Set Filter Topology

namespace AIM397.Kernels

open AIM397.NonrealZero

/-- Residue theorem for one simple pole in `[x₀,x₁] × [-h,h]`. -/
theorem box_residue {f : ℂ → ℂ} {x₀ x₁ h : ℝ} {p c L : ℂ}
    (h1 : x₀ < p.re) (h2 : p.re < x₁) (h3 : -h < p.im) (h4 : p.im < h)
    (hd : ∀ z : ℂ, z.re ∈ Icc x₀ x₁ → z.im ∈ Icc (-h) h → z ≠ p → DifferentiableAt ℂ f z)
    (hl : Tendsto (fun z => f z - c * (z - p)⁻¹) (𝓝[≠] p) (𝓝 L)) :
    (∫ x : ℝ in x₀..x₁, f ((x : ℂ) - (h : ℂ) * Complex.I))
      - (∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (h : ℂ) * Complex.I))
      + Complex.I * (∫ y : ℝ in (-h)..h, f ((x₁ : ℂ) + (y : ℂ) * Complex.I))
      - Complex.I * (∫ y : ℝ in (-h)..h, f ((x₀ : ℂ) + (y : ℂ) * Complex.I)) =
        2 * Real.pi * Complex.I * c := by
  set q : ℂ := (x₀ : ℂ) + (h : ℂ) * Complex.I with hq
  have qre : q.re = x₀ := by simp [hq]
  have qim : q.im = h := by simp [hq]
  have hD : ∀ z : ℂ, z.re ∈ Icc 0 (x₁ - x₀) → z.im ∈ Icc (-(2 * h)) 0 → z ≠ p - q →
      DifferentiableAt ℂ (fun z => f (z + q)) z := by
    intro z h1 h2 hz
    refine DifferentiableAt.comp (g := f) z (hd (z + q) ?_ ?_ fun e => hz ?_) (by fun_prop)
    · rw [Complex.add_re, qre]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · rw [Complex.add_im, qim]; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · rw [← e]; ring
  have hl' : Tendsto (fun z => f (z + q) - c * (z - (p - q))⁻¹) (𝓝[≠] (p - q)) (𝓝 L) := by
    have ht : Tendsto (fun z : ℂ => z + q) (𝓝[≠] (p - q)) (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun z : ℂ => z + q) (𝓝 (p - q)) (𝓝 (p - q + q)) := by
          exact (continuous_id.add continuous_const).tendsto _
        rw [sub_add_cancel] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz e
        exact hz (by rw [mem_singleton_iff, ← (e : z + q = p)]; ring)
    refine (hl.comp ht).congr fun z => ?_
    simp only [Function.comp_apply]
    rw [show z - (p - q) = z + q - p by ring]
  have H := rect_residue (f := fun z => f (z + q)) (T := x₁ - x₀) (h := 2 * h) (p := p - q)
    (c := c) (L := L) (by rw [Complex.sub_re, qre]; linarith) (by rw [Complex.sub_re, qre]; linarith)
    (by rw [Complex.sub_im, qim]; linarith) (by rw [Complex.sub_im, qim]; linarith)
    (fun z h1 h2 hz => (hD z h1 h2 hz).continuousAt.continuousWithinAt)
    (fun z h1 h2 hz => hD z (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2) hz) hl'
  have e1 : (∫ x : ℝ in (0 : ℝ)..(x₁ - x₀), f ((x : ℂ) + ((-(2 * h) : ℝ) : ℂ) * Complex.I + q)) =
      ∫ x : ℝ in x₀..x₁, f ((x : ℂ) - (h : ℂ) * Complex.I) := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := x₁ - x₀)
      (fun x : ℝ => f ((x : ℂ) - (h : ℂ) * Complex.I)) x₀
    rw [zero_add, sub_add_cancel] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun x _ => ?_
    try dsimp only
    congr 1; rw [hq]; push_cast; ring
  have e2 : (∫ x : ℝ in (0 : ℝ)..(x₁ - x₀), f ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I + q)) =
      ∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (h : ℂ) * Complex.I) := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := x₁ - x₀)
      (fun x : ℝ => f ((x : ℂ) + (h : ℂ) * Complex.I)) x₀
    rw [zero_add, sub_add_cancel] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun x _ => ?_
    try dsimp only
    congr 1; rw [hq]; push_cast; ring
  have e3 : ∀ k : ℝ, (∫ y : ℝ in (-(2 * h))..0,
      f (((k : ℝ) : ℂ) + (y : ℂ) * Complex.I + q)) =
      ∫ y : ℝ in (-h)..h, f (((k + x₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    intro k
    have := intervalIntegral.integral_comp_add_right (a := -(2 * h)) (b := 0)
      (fun y : ℝ => f (((k + x₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) h
    rw [zero_add, show -(2 * h) + h = -h by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun x _ => ?_
    try dsimp only
    congr 1; rw [hq]; push_cast; ring
  rw [e1, e2, e3, e3, sub_add_cancel, zero_add] at H
  exact H

/-- A quotient of holomorphic functions at a simple zero of the denominator. -/
lemma quotient_pole {N D : ℂ → ℂ} {p : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 p)
    (hN : DifferentiableAt ℂ N p) (hD : DifferentiableOn ℂ D U)
    (h0 : D p = 0) (h1 : deriv D p ≠ 0) :
    ∃ L, Tendsto (fun y => N y / D y - N p / deriv D p * (y - p)⁻¹) (𝓝[≠] p) (𝓝 L) := by
  set psi := dslope D p with hpsi
  have hpsid : DifferentiableAt ℂ psi p :=
    ((Complex.differentiableOn_dslope hU).2 hD).differentiableAt hU
  have hpsi1 : psi p = deriv D p := dslope_same _ _
  have hq : DifferentiableAt ℂ (fun y => N y / psi y) p := hN.div hpsid (by rwa [hpsi1])
  refine ⟨_, (hasDerivAt_iff_tendsto_slope.1 hq.hasDerivAt).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  have e : D y = (y - p) * psi y := by
    have := sub_smul_dslope D p y
    rw [h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  rw [slope_def_field, e, hpsi1]
  rw [div_eq_mul_inv _ (y - p), div_mul_eq_div_div_swap, div_eq_mul_inv _ (y - p)]
  ring

/-! ### The integrand in the strip -/

/-- `(e^{αζ} - 1)(e^ζ - p)`. -/
noncomputable def den (p : ℝ) (z : ℂ) : ℂ :=
  (Complex.exp ((9 / 5 : ℝ) * z) - 1) * (Complex.exp z - (p : ℂ))

noncomputable def GG (m p : ℝ) (z : ℂ) : ℂ := Complex.exp ((m : ℂ) * z) / den p z

lemma den_diff (p : ℝ) : Differentiable ℂ (den p) := by unfold den; fun_prop

lemma den_deriv (p : ℝ) (z : ℂ) : HasDerivAt (den p)
    ((9 / 5 : ℝ) * Complex.exp ((9 / 5 : ℝ) * z) * (Complex.exp z - (p : ℂ)) +
      (Complex.exp ((9 / 5 : ℝ) * z) - 1) * Complex.exp z) z := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp ((9 / 5 : ℝ) * z) - 1)
      (Complex.exp ((9 / 5 : ℝ) * z) * ((9 / 5 : ℝ) * 1)) z :=
    (((hasDerivAt_id z).const_mul _).cexp).sub_const 1
  have h2 : HasDerivAt (fun z : ℂ => Complex.exp z - (p : ℂ)) (Complex.exp z) z :=
    (Complex.hasDerivAt_exp z).sub_const _
  exact (h1.mul h2).congr_deriv (by ring)

lemma den_ne_zero {p : ℝ} (hp : 1 < p) {z : ℂ} (h1 : z.im ∈ Icc (-Real.pi) Real.pi) (h2 : z ≠ 0)
    (h3 : z ≠ (Real.log p : ℂ)) : den p z ≠ 0 := by
  have hπ := Real.pi_pos
  refine mul_ne_zero (fun h => h2 ?_) fun h => h3 ?_
  · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h)
    have hre := congrArg Complex.re hn
    have him := congrArg Complex.im hn
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hre him
    simp at hre him
    have c1 : (-1 : ℝ) < n := by by_contra hc; push Not at hc; nlinarith [h1.1]
    have c2 : (n : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith [h1.2]
    have c1' : (-1 : ℤ) < n := by exact_mod_cast c1
    have c2' : n < 1 := by exact_mod_cast c2
    have : n = 0 := by omega
    subst this
    apply Complex.ext
    · simpa using hre
    · simp at him; simpa using him
  · have hp0 : 0 < p := by linarith
    have hh : Complex.exp z = Complex.exp (Real.log p : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hp0]; exact sub_eq_zero.1 h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hh
    have him := congrArg Complex.im hn
    simp at him
    have c1 : (-1 : ℝ) < n := by by_contra hc; push Not at hc; nlinarith [h1.1]
    have c2 : (n : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith [h1.2]
    have c1' : (-1 : ℤ) < n := by exact_mod_cast c1
    have c2' : n < 1 := by exact_mod_cast c2
    have : n = 0 := by omega
    subst this
    simpa using hn

lemma GG_diff {m p : ℝ} (hp : 1 < p) {z : ℂ} (h1 : z.im ∈ Icc (-Real.pi) Real.pi) (h2 : z ≠ 0)
    (h3 : z ≠ (Real.log p : ℂ)) : DifferentiableAt ℂ (GG m p) z :=
  DifferentiableAt.div (by fun_prop) (den_diff p z) (den_ne_zero hp h1 h2 h3)

lemma norm_exp_mul (m : ℝ) (z : ℂ) : ‖Complex.exp ((m : ℂ) * z)‖ = Real.exp (m * z.re) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul]

lemma GG_right {m p : ℝ} (hm : m ≤ 1) {z : ℂ} (h0 : 1 ≤ z.re)
    (h : 2 * p ≤ Real.exp z.re) (hp : 1 < p) : ‖GG m p z‖ ≤ 4 * Real.exp (-z.re) := by
  have e1 : Real.exp (9 / 5 * z.re) / 2 ≤ ‖Complex.exp ((9 / 5 : ℝ) * z) - 1‖ := by
    have := norm_sub_norm_le (Complex.exp ((9 / 5 : ℝ) * z)) 1
    rw [norm_exp_mul, norm_one] at this
    linarith [Real.add_one_le_exp (9 / 5 * z.re)]
  have e2 : Real.exp z.re / 2 ≤ ‖Complex.exp z - (p : ℂ)‖ := by
    have := norm_sub_norm_le (Complex.exp z) (p : ℂ)
    rw [Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    linarith
  rw [GG, den, norm_div, norm_mul, norm_exp_mul]
  have p1 := Real.exp_pos (9 / 5 * z.re)
  have p2 := Real.exp_pos z.re
  calc _ ≤ Real.exp z.re / (Real.exp (9 / 5 * z.re) / 2 * (Real.exp z.re / 2)) := by
        gcongr; nlinarith
    _ = 4 * Real.exp (-(9 / 5 * z.re)) := by rw [Real.exp_neg]; field_simp; ring
    _ ≤ _ := by gcongr; linarith

lemma GG_left {m p : ℝ} {z : ℂ} (h0 : z.re ≤ -1) (hp : 1 < p) :
    ‖GG m p z‖ ≤ 2 / (p - 1) * Real.exp (m * z.re) := by
  have e1 : 1 / 2 ≤ ‖Complex.exp ((9 / 5 : ℝ) * z) - 1‖ := by
    have := norm_sub_norm_le 1 (Complex.exp ((9 / 5 : ℝ) * z))
    rw [norm_exp_mul, norm_one, norm_sub_rev] at this
    have h1 : Real.exp (9 / 5 * z.re) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp 1]
    linarith
  have e2 : p - 1 ≤ ‖Complex.exp z - (p : ℂ)‖ := by
    have := norm_sub_norm_le (p : ℂ) (Complex.exp z)
    rw [Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_sub_rev] at this
    linarith [Real.exp_le_one_iff.2 (by linarith : z.re ≤ 0)]
  have hp1 : 0 < p - 1 := by linarith
  rw [GG, den, norm_div, norm_mul, norm_exp_mul]
  calc _ ≤ Real.exp (m * z.re) / (1 / 2 * (p - 1)) := by gcongr
    _ = _ := by field_simp

/-- The two residues and the vertical sides. -/
lemma GG_box {m p : ℝ} (hp : 1 < p) {T : ℝ} (hT : 0 < T) (hT2 : Real.log p < T) :
    (∫ x : ℝ in (-T)..T, (GG m p ((x : ℂ) - (Real.pi : ℂ) * Complex.I)
        - GG m p ((x : ℂ) + (Real.pi : ℂ) * Complex.I)))
      + Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, GG m p ((T : ℂ) + (y : ℂ) * Complex.I))
      - Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, GG m p (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        2 * Real.pi * Complex.I *
          (((1 / (9 / 5 * (1 - p)) + p ^ (m - 1) / (p ^ (9 / 5 : ℝ) - 1) : ℝ)) : ℂ) := by
  have hπ := Real.pi_pos
  have hp0 : 0 < p := by linarith
  have hl : 0 < Real.log p := Real.log_pos hp
  have hpa : 0 < p ^ (9 / 5 : ℝ) - 1 := by
    linarith [Real.one_lt_rpow hp (by norm_num : (0 : ℝ) < 9 / 5)]
  have hexp : ∀ k : ℝ, Complex.exp ((k : ℂ) * (Real.log p : ℂ)) = ((p ^ k : ℝ) : ℂ) := fun k => by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, Real.rpow_def_of_pos hp0]
  have hexp1 : Complex.exp (Real.log p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp0]
  have hd0 : deriv (den p) 0 = ((9 / 5 * (1 - p) : ℝ) : ℂ) := by
    rw [(den_deriv p 0).deriv]; simp
  have hd1 : deriv (den p) (Real.log p : ℂ) = (((p ^ (9 / 5 : ℝ) - 1) * p : ℝ) : ℂ) := by
    rw [(den_deriv p _).deriv, hexp, hexp1]; simp
  obtain ⟨L0, hL0⟩ := quotient_pole (N := fun z => Complex.exp ((m : ℂ) * z)) (p := 0)
    univ_mem (by fun_prop) (den_diff p).differentiableOn (by simp [den])
    (by rw [hd0]; exact Complex.ofReal_ne_zero.2 (by nlinarith))
  obtain ⟨L1, hL1⟩ := quotient_pole (N := fun z => Complex.exp ((m : ℂ) * z))
    (p := (Real.log p : ℂ)) univ_mem (by fun_prop) (den_diff p).differentiableOn
    (by simp [den, hexp1])
    (by rw [hd1]; exact Complex.ofReal_ne_zero.2 (by positivity))
  have re_ne : ∀ {z w : ℂ}, z.re ≠ w.re → z ≠ w := fun h e => h (by rw [e])
  have H0 := box_residue (f := GG m p) (x₀ := -T) (x₁ := Real.log p / 2) (h := Real.pi) (p := 0)
    (by simpa using hT) (by simpa using hl) (by simpa using hπ) (by simpa using hπ)
    (fun z h1 h2 hz => GG_diff hp h2 hz (re_ne (by
      have h : z.re < Real.log p := by linarith [h1.2]
      rw [Complex.ofReal_re]; exact h.ne))) hL0
  have H1 := box_residue (f := GG m p) (x₀ := Real.log p / 2) (x₁ := T) (h := Real.pi)
    (p := (Real.log p : ℂ))
    (by rw [Complex.ofReal_re]; linarith) (by rwa [Complex.ofReal_re]) (by simpa using hπ)
    (by simpa using hπ)
    (fun z h1 h2 hz => GG_diff hp h2 (re_ne (by
      have h : 0 < z.re := by linarith [h1.1]
      rw [Complex.zero_re]; exact h.ne')) hz) hL1
  have hc : ∀ s : ℝ, s = Real.pi ∨ s = -Real.pi → ∀ u v : ℝ, IntervalIntegrable
      (fun x : ℝ => GG m p ((x : ℂ) + (s : ℂ) * Complex.I)) volume u v := by
    intro s hs u v
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_iff_continuousAt.2 fun x => ?_
    have him : ((x : ℂ) + (s : ℂ) * Complex.I).im = s := by simp
    have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> simp [hπ.ne']
    have im_ne : ∀ {z w : ℂ}, z.im ≠ w.im → z ≠ w := fun h e => h (by rw [e])
    refine ContinuousAt.comp (g := GG m p) (GG_diff hp ?_ ?_ ?_).continuousAt (by fun_prop)
    · rw [him]; rcases hs with h | h <;> rw [h] <;> constructor <;> linarith
    · exact im_ne (by rw [him]; simpa using hs0)
    · exact im_ne (by rw [him]; simpa using hs0)
  have hcm : ∀ u v : ℝ, IntervalIntegrable
      (fun x : ℝ => GG m p ((x : ℂ) - (Real.pi : ℂ) * Complex.I)) volume u v := fun u v => by
    have := hc (-Real.pi) (Or.inr rfl) u v
    refine this.congr (fun x _ => ?_)
    try dsimp only
    congr 1; push_cast; ring
  have hcp := hc Real.pi (Or.inl rfl)
  rw [intervalIntegral.integral_sub (hcm _ _) (hcp _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hcm (-T) (Real.log p / 2)) (hcm _ T),
    ← intervalIntegral.integral_add_adjacent_intervals (hcp (-T) (Real.log p / 2)) (hcp _ T)]
  have hres : Complex.exp ((m : ℂ) * 0) / deriv (den p) 0 +
      Complex.exp ((m : ℂ) * (Real.log p : ℂ)) / deriv (den p) (Real.log p : ℂ) =
      (((1 / (9 / 5 * (1 - p)) + p ^ (m - 1) / (p ^ (9 / 5 : ℝ) - 1) : ℝ)) : ℂ) := by
    rw [hd0, hd1, hexp, mul_zero, Complex.exp_zero, Real.rpow_sub_one hp0.ne']
    push_cast
    rw [div_div, mul_comm (p : ℂ)]
  rw [← hres]
  linear_combination H0 + H1

/-- The change of variable `r = e^x` on the whole line. -/
lemma subst_exp_line (g : ℝ → ℂ) :
    (IntegrableOn g (Ioi 0) ↔ Integrable (fun x => Real.exp x • g (Real.exp x))) ∧
      ∫ r in Ioi (0 : ℝ), g r = ∫ x, Real.exp x • g (Real.exp x) := by
  have hd : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp u) univ u :=
    fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt
  have hinj : InjOn Real.exp univ := Real.exp_injective.injOn
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hinj g
  have h2 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj g
  rw [image_univ, Real.range_exp] at h1 h2
  simp only [abs_of_pos (Real.exp_pos _), integrableOn_univ, Measure.restrict_univ] at h1 h2
  exact ⟨h1, h2⟩

lemma stieltjes_aux {m p : ℝ} (hm0 : 0 < m) (hm : m ≤ 1) (hp : 1 < p) {j : ℝ → ℝ}
    (hj : IntegrableOn (fun r => j r / (p + r)) (Ioi 0))
    (hjump : ∀ x : ℝ, GG m p ((x : ℂ) - (Real.pi : ℂ) * Complex.I)
        - GG m p ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      -(2 * Complex.I * (Real.sin (Real.pi / 5) : ℂ)) *
        (Real.exp x • (((j (Real.exp x) / (p + Real.exp x) : ℝ)) : ℂ))) :
    c * ∫ r in Ioi (0 : ℝ), j r / (p + r) =
      1 / (9 / 5 * (p - 1)) - p ^ (m - 1) / (p ^ (9 / 5 : ℝ) - 1) := by
  have hπ := Real.pi_pos
  have hjc : IntegrableOn (fun r => ((j r / (p + r) : ℝ) : ℂ)) (Ioi 0) := hj.ofReal
  have hs := subst_exp_line (fun r => ((j r / (p + r) : ℝ) : ℂ))
  have hint := (hs.1.1 hjc).const_mul (-(2 * Complex.I * (Real.sin (Real.pi / 5) : ℂ)))
  have ht := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  rw [integral_const_mul, ← hs.2, integral_complex_ofReal] at ht
  set R : ℂ := 2 * Real.pi * Complex.I *
    (((1 / (9 / 5 * (1 - p)) + p ^ (m - 1) / (p ^ (9 / 5 : ℝ) - 1) : ℝ)) : ℂ) with hR
  have hzero : Tendsto (fun T : ℝ => 4 * Real.exp (-T) * |Real.pi - -Real.pi| +
      2 / (p - 1) * Real.exp (m * -T) * |Real.pi - -Real.pi|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-T)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h2 : Tendsto (fun T : ℝ => Real.exp (m * -T)) atTop (𝓝 0) := by
      refine (h1.comp (tendsto_id.const_mul_atTop hm0)).congr fun T => ?_
      simp
    simpa using ((h1.const_mul 4).mul_const |Real.pi - -Real.pi|).add
      ((h2.const_mul (2 / (p - 1))).mul_const |Real.pi - -Real.pi|)
  have ht2 : Tendsto (fun T : ℝ => ∫ x : ℝ in (-T)..T,
      (GG m p ((x : ℂ) - (Real.pi : ℂ) * Complex.I) - GG m p ((x : ℂ) + (Real.pi : ℂ) * Complex.I)))
      atTop (𝓝 R) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (Real.log p),
      Real.tendsto_exp_atTop.eventually_ge_atTop (2 * p)] with T h1 h2 h3
    have H := GG_box (m := m) hp (by linarith : 0 < T) h2
    rw [← hR] at H
    have b1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
      (f := fun y : ℝ => GG m p ((T : ℂ) + (y : ℂ) * Complex.I)) (C := 4 * Real.exp (-T))
      (fun y _ => by
        have hre : ((T : ℂ) + (y : ℂ) * Complex.I).re = T := by simp
        have := GG_right (m := m) (p := p) hm (z := (T : ℂ) + (y : ℂ) * Complex.I)
          (by rwa [hre]) (by rwa [hre]) hp
        rwa [hre] at this)
    have b2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
      (f := fun y : ℝ => GG m p (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      (C := 2 / (p - 1) * Real.exp (m * -T))
      (fun y _ => by
        have hre : (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = -T := by simp
        have := GG_left (m := m) (p := p) (z := ((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          (by rw [hre]; linarith) hp
        rwa [hre] at this)
    set V1 := ∫ y : ℝ in (-Real.pi)..Real.pi, GG m p ((T : ℂ) + (y : ℂ) * Complex.I)
    set V2 := ∫ y : ℝ in (-Real.pi)..Real.pi, GG m p (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    have e : ∀ J : ℂ, J + Complex.I * V1 - Complex.I * V2 = R →
        J - R = Complex.I * V2 - Complex.I * V1 := fun J h => by rw [← h]; ring
    rw [e _ H]
    calc _ ≤ ‖Complex.I * V2‖ + ‖Complex.I * V1‖ := norm_sub_le _ _
      _ = ‖V2‖ + ‖V1‖ := by simp
      _ ≤ _ := by linarith
  have key := tendsto_nhds_unique ht (ht2.congr fun T => by
    exact intervalIntegral.integral_congr fun x _ => hjump x)
  set J := ∫ r in Ioi (0 : ℝ), j r / (p + r)
  have hI := Complex.I_ne_zero
  have key2 : ((Real.sin (Real.pi / 5) * J : ℝ) : ℂ) =
      ((-(Real.pi * (1 / (9 / 5 * (1 - p)) + p ^ (m - 1) / (p ^ (9 / 5 : ℝ) - 1))) : ℝ) : ℂ) := by
    rw [hR] at key
    have h2I : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero hI
    apply mul_left_cancel₀ h2I
    push_cast at key ⊢
    linear_combination -key
  have key3 := Complex.ofReal_injective key2
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : 1 - p ≠ 0 := by linarith
  have hf : 1 / (9 / 5 * (1 - p)) = -(1 / (9 / 5 * (p - 1))) := by
    rw [← neg_sub p 1, mul_neg, div_neg]
  rw [hf] at key3
  rw [NonrealZero.c, div_mul_eq_mul_div, key3]
  field_simp
  ring

/-! ### The jump across the cut -/

noncomputable def th (s : ℝ) : ℂ := Complex.exp (((s * (4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I)

lemma th_facts : th 1 * th (-1) = 1 ∧ th 1 + th (-1) = -(G : ℂ) ∧
    th 1 - th (-1) = 2 * Complex.I * (Real.sin (Real.pi / 5) : ℂ) := by
  have hc : Real.cos (4 * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
    rw [← Real.cos_pi_sub]; congr 1; ring
  have hs : Real.sin (4 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
    rw [← Real.sin_pi_sub]; congr 1; ring
  have e1 : th 1 = -(Real.cos (Real.pi / 5) : ℂ) + (Real.sin (Real.pi / 5) : ℂ) * Complex.I := by
    rw [th, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    push_cast; ring
  have e2 : th (-1) = -(Real.cos (Real.pi / 5) : ℂ) - (Real.sin (Real.pi / 5) : ℂ) * Complex.I := by
    rw [th, neg_one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, hc, hs]
    push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [th, th, ← Complex.exp_add]; push_cast; ring_nf; simp
  · rw [e1, e2, G]; push_cast; ring
  · rw [e1, e2]; ring

lemma edge_exp {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) :
    Complex.exp ((x : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I) = -(Real.exp x : ℂ) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  rcases hs with rfl | rfl
  · rw [one_mul, Complex.exp_pi_mul_I]; ring
  · have : ((-1 * Real.pi : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

lemma edge_exp45 (s x : ℝ) :
    Complex.exp (((4 / 5 : ℝ) : ℂ) * ((x : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I)) =
      ((Real.exp x ^ (4 / 5 : ℝ) : ℝ) : ℂ) * th s := by
  rw [← Real.exp_mul, Complex.ofReal_exp, th, ← Complex.exp_add]; congr 1; push_cast; ring

lemma edge_exp95 {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) :
    Complex.exp (((9 / 5 : ℝ) : ℂ) * ((x : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I)) =
      -(((Real.exp x ^ (9 / 5 : ℝ) : ℝ) : ℂ) * th s) := by
  have e : Real.exp x ^ (9 / 5 : ℝ) = Real.exp x * Real.exp x ^ (4 / 5 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (Real.exp x)]
    rw [← Real.rpow_add (Real.exp_pos x)]; norm_num
  have e2 : (((9 / 5 : ℝ) : ℂ) * ((x : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I)) =
      ((x : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I) +
      ((4 / 5 : ℝ) : ℂ) * ((x : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [e2, Complex.exp_add, edge_exp hs, edge_exp45, e]; push_cast; ring

/-- The factors `X θ^{±1} + 1` do not vanish and multiply to `d`. -/
lemma jump_facts {r : ℝ} (hr : 0 < r) :
    (((r ^ (9 / 5 : ℝ) : ℝ) : ℂ) * th 1 + 1) * (((r ^ (9 / 5 : ℝ) : ℝ) : ℂ) * th (-1) + 1) =
      (d r : ℂ) := by
  obtain ⟨h1, h2, -⟩ := th_facts
  rw [d_eq hr.le]; push_cast
  linear_combination (((r ^ (9 / 5 : ℝ) : ℝ) : ℂ)) ^ 2 * h1 + (((r ^ (9 / 5 : ℝ) : ℝ) : ℂ)) * h2

lemma GG_edge {m p : ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) {E : ℂ}
    (hE : Complex.exp ((m : ℂ) * ((x : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I)) = E) :
    GG m p ((x : ℂ) + ((s * Real.pi : ℝ) : ℂ) * Complex.I) =
      E / ((((Real.exp x ^ (9 / 5 : ℝ) : ℝ) : ℂ) * th s + 1) * ((p : ℂ) + (Real.exp x : ℂ))) := by
  rw [GG, den, hE, edge_exp95 hs, edge_exp hs]
  congr 1; ring

lemma pm_eq (x : ℝ) :
    (x : ℂ) - (Real.pi : ℂ) * Complex.I = (x : ℂ) + ((-1 * Real.pi : ℝ) : ℂ) * Complex.I ∧
    (x : ℂ) + (Real.pi : ℂ) * Complex.I = (x : ℂ) + ((1 * Real.pi : ℝ) : ℂ) * Complex.I := by
  constructor <;> push_cast <;> ring

lemma jump_alg_a {A B X p r : ℂ} (nA : X * A + 1 ≠ 0) (nB : X * B + 1 ≠ 0) (hp : p + r ≠ 0) :
    -r / ((X * B + 1) * (p + r)) - -r / ((X * A + 1) * (p + r)) =
      -(A - B) * (r * (X / ((X * A + 1) * (X * B + 1)) / (p + r))) := by
  field_simp; ring

lemma jump_alg_b {A B X R p r : ℂ} (nA : X * A + 1 ≠ 0) (nB : X * B + 1 ≠ 0) (hp : p + r ≠ 0) :
    r * R * B / ((X * B + 1) * (p + r)) - r * R * A / ((X * A + 1) * (p + r)) =
      -(A - B) * (r * (R / ((X * A + 1) * (X * B + 1)) / (p + r))) := by
  have e : -(A - B) * (r * (R / ((X * A + 1) * (X * B + 1)) / (p + r))) =
      -(A - B) * r * R / ((X * A + 1) * (X * B + 1) * (p + r)) := by
    rw [div_div, mul_div_assoc', mul_div_assoc']; ring
  rw [e, div_sub_div _ _ (mul_ne_zero nB hp) (mul_ne_zero nA hp),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero nB hp) (mul_ne_zero nA hp))
      (mul_ne_zero (mul_ne_zero nA nB) hp)]
  ring

lemma jump_a {p : ℝ} (hp : 1 < p) (x : ℝ) : GG 1 p ((x : ℂ) - (Real.pi : ℂ) * Complex.I)
        - GG 1 p ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      -(2 * Complex.I * (Real.sin (Real.pi / 5) : ℂ)) *
        (Real.exp x • (((a (Real.exp x) / (p + Real.exp x) : ℝ)) : ℂ)) := by
  rw [(pm_eq x).1, (pm_eq x).2, 
    GG_edge (E := -(Real.exp x : ℂ)) (Or.inr rfl) x
      (by rw [Complex.ofReal_one, one_mul, edge_exp (Or.inr rfl)]),
    GG_edge (E := -(Real.exp x : ℂ)) (Or.inl rfl) x
      (by rw [Complex.ofReal_one, one_mul, edge_exp (Or.inl rfl)]), a, alpha]
  have hr := Real.exp_pos x
  generalize Real.exp x = r at hr ⊢
  obtain ⟨h1, h2, h3⟩ := th_facts
  have hd := jump_facts hr
  have hd0 : (d r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (d_pos hr.le).ne'
  have hpr : (p : ℂ) + (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.2 (by linarith)
  have n1 : ((r ^ (9 / 5 : ℝ) : ℝ) : ℂ) * th 1 + 1 ≠ 0 := fun h => hd0 (by rw [← hd, h, zero_mul])
  have n2 : ((r ^ (9 / 5 : ℝ) : ℝ) : ℂ) * th (-1) + 1 ≠ 0 :=
    fun h => hd0 (by rw [← hd, h, mul_zero])
  rw [← h3, Complex.real_smul]
  push_cast
  rw [← hd]
  exact jump_alg_a n1 n2 hpr

lemma jump_b {p : ℝ} (hp : 1 < p) (x : ℝ) : GG (4 / 5) p ((x : ℂ) - (Real.pi : ℂ) * Complex.I)
        - GG (4 / 5) p ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      -(2 * Complex.I * (Real.sin (Real.pi / 5) : ℂ)) *
        (Real.exp x • (((b (Real.exp x) / (p + Real.exp x) : ℝ)) : ℂ)) := by
  rw [(pm_eq x).1, (pm_eq x).2, GG_edge (Or.inr rfl) x (edge_exp45 _ x),
    GG_edge (Or.inl rfl) x (edge_exp45 _ x), b, alpha]
  have hr := Real.exp_pos x
  generalize Real.exp x = r at hr ⊢
  obtain ⟨h1, h2, h3⟩ := th_facts
  have hd := jump_facts hr
  have hd0 : (d r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (d_pos hr.le).ne'
  have hpr : (p : ℂ) + (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.2 (by linarith)
  have n1 : ((r ^ (9 / 5 : ℝ) : ℝ) : ℂ) * th 1 + 1 ≠ 0 := fun h => hd0 (by rw [← hd, h, zero_mul])
  have n2 : ((r ^ (9 / 5 : ℝ) : ℝ) : ℂ) * th (-1) + 1 ≠ 0 :=
    fun h => hd0 (by rw [← hd, h, mul_zero])
  have e : r ^ (4 / 5 : ℝ) = r * r ^ (9 / 5 - 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one r]
    rw [← Real.rpow_add hr]; norm_num
  rw [← h3, Complex.real_smul, e]
  push_cast
  rw [← hd]
  exact jump_alg_b n1 n2 hpr

lemma div_integrable {κ : ℝ → ℝ} (hκ : Dens κ) {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun r => κ r / (p + r)) (Ioi 0) := by
  have hc : ContinuousOn (fun r => κ r / (p + r)) (Ioi 0) :=
    hκ.cont.div (by fun_prop) fun r hr => by
      have hr : (0 : ℝ) < r := hr
      linarith
  refine Integrable.mono' hκ.int (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  have h0 := hκ.nonneg r hr
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_self h0 (by linarith)

theorem stieltjes_a {p : ℝ} (hp : 1 < p) :
    c * ∫ r in Ioi (0 : ℝ), a r / (p + r) =
      1 / (9 / 5 * (p - 1)) - 1 / (p ^ (9 / 5 : ℝ) - 1) := by
  have h := stieltjes_aux one_pos le_rfl hp (div_integrable dens_a hp) (jump_a hp)
  rwa [sub_self, Real.rpow_zero] at h

theorem stieltjes_b {p : ℝ} (hp : 1 < p) :
    c * ∫ r in Ioi (0 : ℝ), b r / (p + r) =
      1 / (9 / 5 * (p - 1)) - p ^ (-(1 / 5) : ℝ) / (p ^ (9 / 5 : ℝ) - 1) := by
  have h := stieltjes_aux (by norm_num) (by norm_num) hp (div_integrable dens_b hp) (jump_b hp)
  rwa [show (4 / 5 - 1 : ℝ) = -(1 / 5) by norm_num] at h

end AIM397.Kernels
