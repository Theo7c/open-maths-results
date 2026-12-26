/- Part 1 (one-dimensional integrals) of the constant in the sharp B3-01 rate:
`(1/3) E[(Y/(1+Y))²] = 1/2 - (4/9) √(πe/2) erfc(1/√2)` for `Y` chi-squared with 5 degrees of freedom.
Mathlib only. Mathlib has no `erfc` at this pin, so it is defined here as an integral. -/
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace B301Sharp

noncomputable section

/-- The complementary error function `(2/√π) ∫_x^∞ e^{-t²} dt`. -/
def erfc (x : ℝ) : ℝ := 2 / √Real.pi * ∫ t in Ioi x, Real.exp (-t ^ 2)

/-- `(1+2s)^{-1/2}`. -/
def w (s : ℝ) : ℝ := (√(1 + 2 * s))⁻¹

theorem w_zero : w 0 = 1 := by simp [w]

theorem w_pos {s : ℝ} (hs : 0 ≤ s) : 0 < w s := by
  unfold w; positivity

theorem w_le_one {s : ℝ} (hs : 0 ≤ s) : w s ≤ 1 := by
  unfold w
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))

theorem w_sq {s : ℝ} (hs : 0 ≤ s) : w s ^ 2 * (1 + 2 * s) = 1 := by
  unfold w
  rw [inv_pow, Real.sq_sqrt (by linarith)]
  exact inv_mul_cancel₀ (by linarith)

theorem hasDerivAt_w {s : ℝ} (hs : 0 ≤ s) : HasDerivAt w (-(w s ^ 3)) s := by
  have h0 : (0 : ℝ) < 1 + 2 * s := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).const_add 1
  have h2 := (h1.sqrt h0.ne').inv (Real.sqrt_pos.mpr h0).ne'
  refine h2.congr_deriv ?_
  unfold w
  have h3 : √(1 + 2 * s) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  field_simp

theorem continuousOn_w : ContinuousOn w (Ici 0) :=
  fun _ hs => (hasDerivAt_w hs).continuousAt.continuousWithinAt

theorem measurable_w : Measurable w := by unfold w; fun_prop

/-! ### Integrability -/

theorem integrableOn_exp : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi 0) :=
  integrableOn_exp_neg_Ioi 0

theorem integrableOn_id_mul_exp : IntegrableOn (fun s : ℝ => s * Real.exp (-s)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := 2) two_pos
  refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
  norm_num [mul_comm]

theorem integrableOn_dom : IntegrableOn (fun s : ℝ => (2 + s) * Real.exp (-s)) (Ioi 0) := by
  have h : IntegrableOn (fun s : ℝ => 2 * Real.exp (-s) + s * Real.exp (-s)) (Ioi 0) :=
    (integrableOn_exp.const_mul 2).add integrableOn_id_mul_exp
  simpa only [add_mul] using h

theorem integrableOn_exp_w_pow (k : ℕ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * w s ^ k) (Ioi 0) := by
  refine integrableOn_exp.mono' (by have := measurable_w; fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
  have h0 := (w_pos (le_of_lt hs)).le
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ h0 (w_le_one (le_of_lt hs)))

/-! ### The one-dimensional integrals -/

/-- `J = ∫₀^∞ e^{-s}(1+2s)^{-1/2} ds`. -/
def J : ℝ := ∫ s in Ioi (0 : ℝ), Real.exp (-s) * w s

/-- `√(πe/2) erfc(1/√2) = J`, by `t = √(s + 1/2)`. -/
theorem erfc_eq_J : √(Real.pi * Real.exp 1 / 2) * erfc (1 / √2) = J := by
  set f : ℝ → ℝ := fun s => √(1 + 2 * s) / √2 with hf
  set f' : ℝ → ℝ := fun s => w s / √2 with hf'
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt f (f' s) s := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := hs
    have h0 : (0 : ℝ) < 1 + 2 * s := by linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2).const_add 1
    refine ((h1.sqrt h0.ne').div_const √2).congr_deriv ?_
    simp only [hf', w]
    have h3 : √(1 + 2 * s) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    field_simp
  have hcomp : ∀ s ∈ Ici (0 : ℝ), ((fun t : ℝ => Real.exp (-t ^ 2)) ∘ f) s * f' s
      = Real.exp (-(1 / 2)) / √2 * (Real.exp (-s) * w s) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := hs
    have h1 : f s ^ 2 = 1 / 2 + s := by
      simp only [hf]
      rw [div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt two_pos.le]
      ring
    simp only [Function.comp_apply, h1, hf']
    rw [neg_add, Real.exp_add]
    ring
  have ht : Tendsto f atTop atTop := by
    refine Tendsto.atTop_div_const h2 (Real.tendsto_sqrt_atTop.comp ?_)
    exact tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop two_pos)
  have hg : Integrable fun t : ℝ => Real.exp (-t ^ 2) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have hint : IntegrableOn (fun s => ((fun t : ℝ => Real.exp (-t ^ 2)) ∘ f) s * f' s)
      (Ici 0) := by
    rw [integrableOn_congr_fun hcomp measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have h : IntegrableOn (fun s : ℝ => Real.exp (-(1 / 2)) / √2 * (Real.exp (-s) * w s ^ 1))
        (Ioi 0) := (integrableOn_exp_w_pow 1).const_mul _
    simpa only [pow_one] using h
  have key := integral_comp_mul_deriv_Ioi (f := f) (f' := f')
    (g := fun t : ℝ => Real.exp (-t ^ 2)) (a := 0)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) ht
    (fun s hs => (hd s (Ioi_subset_Ici_self hs)).hasDerivWithinAt)
    (by fun_prop) hg.integrableOn hint
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => hcomp s (Ioi_subset_Ici_self hs)),
    integral_const_mul] at key
  have hf0 : f 0 = 1 / √2 := by simp [hf]
  rw [hf0] at key
  unfold erfc
  rw [← key]
  change _ * (2 / √Real.pi * (Real.exp (-(1 / 2)) / √2 * J)) = J
  have he : √(Real.exp 1) = Real.exp (1 / 2) := (Real.exp_half 1).symm
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le, he, Real.exp_neg]
  have hp : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hx : Real.exp (1 / 2) ≠ 0 := (Real.exp_pos _).ne'
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  field_simp
  linear_combination (-J) * h22

/-- `∫₀^∞ (2-s) e^{-s} (1+2s)^{-5/2} ds = (4/3) J - 1/2`, by one integration by parts. -/
theorem integral_main :
    ∫ s in Ioi (0 : ℝ), (2 - s) * Real.exp (-s) * w s ^ 5 = 4 / 3 * J - 1 / 2 := by
  set G : ℝ → ℝ := fun s => Real.exp (-s) * (4 / 3 * w s - 5 / 6 * w s ^ 3) with hG
  set G' : ℝ → ℝ := fun s => (2 - s) * Real.exp (-s) * w s ^ 5
    - 4 / 3 * (Real.exp (-s) * w s) with hG'
  have i1 : IntegrableOn (fun s : ℝ => (2 - s) * Real.exp (-s) * w s ^ 5) (Ioi 0) := by
    refine integrableOn_dom.mono' (by have := measurable_w; fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
    have hs0 : (0 : ℝ) < s := hs
    have h0 := (w_pos hs0.le).le
    have h1 : w s ^ 5 ≤ 1 := pow_le_one₀ h0 (w_le_one hs0.le)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (pow_nonneg h0 5), Real.norm_eq_abs]
    have h2 : |2 - s| ≤ 2 + s := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |2 - s| * Real.exp (-s) * w s ^ 5 ≤ |2 - s| * Real.exp (-s) * 1 := by gcongr
      _ ≤ (2 + s) * Real.exp (-s) := by rw [mul_one]; gcongr
  have i2 : IntegrableOn (fun s : ℝ => 4 / 3 * (Real.exp (-s) * w s)) (Ioi 0) := by
    have h : IntegrableOn (fun s : ℝ => 4 / 3 * (Real.exp (-s) * w s ^ 1)) (Ioi 0) :=
      (integrableOn_exp_w_pow 1).const_mul _
    simpa only [pow_one] using h
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt G (G' s) s := by
    intro s hs
    have hw := hasDerivAt_w hs
    have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    have h := he.mul ((hw.const_mul (4 / 3)).sub ((hw.pow 3).const_mul (5 / 6)))
    refine h.congr_deriv ?_
    have h1 := w_sq hs
    simp only [hG', Pi.sub_apply, Pi.pow_apply]
    push_cast
    linear_combination (1 / 2 * Real.exp (-s) * w s ^ 3) * h1
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-s) * 3) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const 3
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 0] with s hs
    have h0 := (w_pos hs).le
    have h2 := w_le_one hs
    have h3 : w s ^ 3 ≤ 1 := pow_le_one₀ h0 h2
    have h4 : 0 ≤ w s ^ 3 := pow_nonneg h0 3
    simp only [hG]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    gcongr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' hd (i1.sub i2) hlim
  have hG0 : G 0 = 1 / 2 := by simp only [hG, w_zero]; norm_num
  rw [hG0, integral_sub i1 i2, integral_const_mul] at key
  change _ - 4 / 3 * J = _ at key
  linarith

end

end B301Sharp
