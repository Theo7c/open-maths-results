/- F2, step 4. The exact formula of paper Lemma 8 before the limit:
`E κ_d = (d-1)/(16 d) ∫₀^∞ y e^{-y/2} E (1 + y/(d χ²₅))^{-(d-2)/2} dy`, with `d = m + 2`. -/
import B301Lim.GaussAvg
import B301Lim.Shift
import B301Lim.Const
import B301Sharp.ConstantIntegral

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace B301Lim

open B301Sharp

variable {m : ℕ}

/-- `E κ_d` for `d = m + 2`: the normalising constant times the integral of `kapW`. -/
noncomputable def kapM (m : ℕ) : ℝ≥0∞ :=
  wishC (m + 2) (m + 2) * ∫⁻ b in ordPos (m + 1), ENNReal.ofReal (kapW (-1 / 2) b)

/-- Scaling on the half line. -/
lemma lint_scale {δ : ℝ} (hδ : 0 < δ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), F t = ENNReal.ofReal δ * ∫⁻ r in Ioi (0 : ℝ), F (δ * r) := by
  have himg : (fun r : ℝ => δ * r) '' Ioi 0 = Ioi 0 := by
    apply Set.Subset.antisymm
    · rintro t ⟨r, hr, rfl⟩
      exact mul_pos hδ hr
    · intro t ht
      refine ⟨t / δ, div_pos ht hδ, ?_⟩
      change δ * (t / δ) = t
      rw [mul_comm]
      exact div_mul_cancel₀ t hδ.ne'
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => δ * r) δ (Ioi 0) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => δ * r) δ x := by
      simpa using (hasDerivAt_id x).const_mul δ
    exact h1.hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ => δ * r) (Ioi 0) := by
    intro x _ y _ hxy
    have h1 : δ * x = δ * y := hxy
    exact mul_left_cancel₀ hδ.ne' h1
  have h : ∫⁻ t in (fun r : ℝ => δ * r) '' Ioi 0, F t =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |δ| * F (δ * r) :=
    lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => δ) measurableSet_Ioi hd hinj F
  rw [himg, abs_of_pos hδ] at h
  exact h.trans (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

lemma sqrt_shift {x r : ℝ} (hx : 0 < x) :
    (√x)⁻¹ * (√(1 + r / x))⁻¹ = (√(r + x))⁻¹ := by
  have h : x * (1 + r / x) = r + x := by
    have h1 : r / x * x = r := div_mul_cancel₀ r hx.ne'
    linear_combination h1
  rw [← mul_inv, ← Real.sqrt_mul hx.le, h]

/-- The inner integral over the eigenvalues, `I(x)`. -/
noncomputable def innerI (m : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ μ in ordPos m, ENNReal.ofReal (wishW 2 μ * ∏ j, (√(μ j + x))⁻¹)

/-- `E (1 + x/χ²₅)^{-m/2}`. -/
noncomputable def chiJ (m : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ Y, ENNReal.ofReal ((√(1 + x / Y))⁻¹ ^ m) ∂chiSq5

lemma innerI_eq {x : ℝ} (hx : 0 < x) :
    innerI m x = ENNReal.ofReal ((√x)⁻¹ ^ m) *
      ∫⁻ μ in ordPos m, ENNReal.ofReal (wishW 2 μ) *
        ENNReal.ofReal (∏ j, (√(1 + μ j / x))⁻¹) := by
  have hr : 0 ≤ (√x)⁻¹ ^ m := pow_nonneg (inv_nonneg.2 (Real.sqrt_nonneg x)) m
  unfold innerI
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun μ => ?_
  have hP : 0 ≤ ∏ j, (√(1 + μ j / x))⁻¹ :=
    Finset.prod_nonneg fun j _ => inv_nonneg.2 (Real.sqrt_nonneg _)
  have h1 : ∏ j, (√(μ j + x))⁻¹ = (√x)⁻¹ ^ m * ∏ j, (√(1 + μ j / x))⁻¹ := by
    have h2 : (√x)⁻¹ ^ m = ∏ _j : Fin m, (√x)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (sqrt_shift hx).symm
  have h3 : wishW 2 μ * ∏ j, (√(μ j + x))⁻¹ =
      (√x)⁻¹ ^ m * (wishW 2 μ * ∏ j, (√(1 + μ j / x))⁻¹) := by
    rw [h1]
    ring
  rw [h3, ENNReal.ofReal_mul hr, ENNReal.ofReal_mul' hP]

/-- Integrals against a Gamma law of rate `1/2`. -/
lemma lint_gammaM (a : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂gammaMeasure a (1 / 2) = ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal ((1 / 2) ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-(1 / 2 * t))) *
        f t := by
  have hm : Measurable (gammaPDF a (1 / 2)) := (measurable_gammaPDFReal a (1 / 2)).ennreal_ofReal
  rw [gammaMeasure_restrict, lintegral_withDensity_eq_lintegral_mul _ hm hf]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  exact congrArg (fun q : ℝ≥0∞ => q * f t) (gammaPDF_of_nonneg ht0)

/-- Comparison of the two densities. -/
lemma dens_eq (m : ℕ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    (√x)⁻¹ ^ m * ((1 / 2) ^ ((((m + 4 : ℕ) : ℝ) + 1) / 2) /
        Real.Gamma ((((m + 4 : ℕ) : ℝ) + 1) / 2) * t ^ ((((m + 4 : ℕ) : ℝ) + 1) / 2 - 1) *
        Real.exp (-(1 / 2 * t)) * (√(1 + t / x))⁻¹ ^ m) =
      tT m * ((1 / 2) ^ (5 / 2 : ℝ) / Real.Gamma (5 / 2) * t ^ ((5 / 2 : ℝ) - 1) *
        Real.exp (-(1 / 2 * t)) * (√(1 + x / t))⁻¹ ^ m) := by
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have h52 : Real.Gamma (5 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have e1 : (1 / 2 : ℝ) ^ ((((m + 4 : ℕ) : ℝ) + 1) / 2) = hh ^ (m + 5) := by
    have h : (((m + 4 : ℕ) : ℝ) + 1) / 2 = ((m + 5 : ℕ) : ℝ) / 2 := by
      push_cast
      ring
    rw [h, half_rpow]
  have e2 : (1 / 2 : ℝ) ^ (5 / 2 : ℝ) = hh ^ 5 := by
    have h : (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) / 2 := by norm_num
    rw [h, half_rpow]
  have e3 : t ^ ((((m + 4 : ℕ) : ℝ) + 1) / 2 - 1) = √t ^ m * t ^ ((5 / 2 : ℝ) - 1) := by
    have h : (((m + 4 : ℕ) : ℝ) + 1) / 2 - 1 = 1 / 2 * (m : ℝ) + ((5 / 2 : ℝ) - 1) := by
      push_cast
      ring
    rw [h, Real.rpow_add ht, Real.rpow_mul ht.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  have e4 : (√x)⁻¹ ^ m * (√(1 + t / x))⁻¹ ^ m = (√(t + x))⁻¹ ^ m := by
    rw [← mul_pow, sqrt_shift hx]
  have e5 : (√(1 + x / t))⁻¹ ^ m = √t ^ m * (√(t + x))⁻¹ ^ m := by
    have h : (√(1 + x / t))⁻¹ = √t * (√(t + x))⁻¹ := by
      rw [add_comm t x, ← sqrt_shift ht, ← mul_assoc, mul_inv_cancel₀ hst.ne', one_mul]
    rw [h, mul_pow]
  have e6 : hh ^ m * Real.Gamma (5 / 2) / Real.Gamma ((((m + 4 : ℕ) : ℝ) + 1) / 2) *
      (hh ^ 5 / Real.Gamma (5 / 2)) =
      hh ^ (m + 5) / Real.Gamma ((((m + 4 : ℕ) : ℝ) + 1) / 2) := by
    rw [div_mul_div_comm, pow_add hh m 5,
      mul_comm (Real.Gamma ((((m + 4 : ℕ) : ℝ) + 1) / 2)) (Real.Gamma (5 / 2)),
      show hh ^ m * Real.Gamma (5 / 2) * hh ^ 5 = Real.Gamma (5 / 2) * (hh ^ m * hh ^ 5) by ring,
      mul_div_mul_left _ _ h52]
  unfold tT
  rw [e1, e2, e3, e5]
  set g := Real.Gamma ((((m + 4 : ℕ) : ℝ) + 1) / 2)
  set T := t ^ ((5 / 2 : ℝ) - 1)
  set E := Real.exp (-(1 / 2 * t))
  calc (√x)⁻¹ ^ m * (hh ^ (m + 5) / g * (√t ^ m * T) * E * (√(1 + t / x))⁻¹ ^ m)
      = hh ^ (m + 5) / g * (√t ^ m * T * E) * ((√x)⁻¹ ^ m * (√(1 + t / x))⁻¹ ^ m) := by ring
    _ = hh ^ m * Real.Gamma (5 / 2) / g * (hh ^ 5 / Real.Gamma (5 / 2)) * (√t ^ m * T * E) *
          (√(t + x))⁻¹ ^ m := by rw [e4, e6]
    _ = _ := by ring

lemma gamma_conv {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal ((√x)⁻¹ ^ m) * ∫⁻ r, ENNReal.ofReal ((√(1 + r / x))⁻¹ ^ m)
        ∂gammaMeasure ((((m + 4 : ℕ) : ℝ) + 1) / 2) (1 / 2) =
      ENNReal.ofReal (tT m) * chiJ m x := by
  have h1 : Measurable fun r : ℝ => ENNReal.ofReal ((√(1 + r / x))⁻¹ ^ m) := by fun_prop
  have h2 : Measurable fun Y : ℝ => ENNReal.ofReal ((√(1 + x / Y))⁻¹ ^ m) := by fun_prop
  have hr : 0 ≤ (√x)⁻¹ ^ m := pow_nonneg (inv_nonneg.2 (Real.sqrt_nonneg x)) m
  have h52 : 0 < Real.Gamma (5 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hT : 0 ≤ tT m := div_nonneg (mul_pos (pow_pos hh_pos m) h52).le (gam_pos (m + 4)).le
  unfold chiJ chiSq5
  rw [lint_gammaM _ h1, lint_gammaM _ h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hq1 : 0 ≤ (√(1 + t / x))⁻¹ ^ m := pow_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) m
  have hq2 : 0 ≤ (√(1 + x / t))⁻¹ ^ m := pow_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) m
  have h := congrArg ENNReal.ofReal (dens_eq m hx ht)
  rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_mul' hq1, ENNReal.ofReal_mul hT,
    ENNReal.ofReal_mul' hq2] at h
  exact h

/-- The inner integral in terms of `χ²₅`. -/
lemma innerI_chi {x : ℝ} (hx : 0 < x) :
    wishC (m + 5) m * innerI m x = ENNReal.ofReal (tT m) * chiJ m x := by
  rw [innerI_eq hx, mul_left_comm, ← wish_avg m hx, gamma_conv hx]

/-- The formula in the variable `x`. -/
lemma kapM_eq_x (m : ℕ) : kapM m = ENNReal.ofReal (((m : ℝ) + 1) * ((m : ℝ) + 2) / 8) *
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x / 2 * Real.exp (-(((m : ℝ) + 2) * x / 2))) *
      chiJ m x := by
  let c : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x / 2 * Real.exp (-(((m : ℝ) + 2) * x / 2)))
  let K : ℝ≥0∞ := ENNReal.ofReal (((m : ℝ) + 1) * ((m : ℝ) + 2) / 8)
  let T : ℝ≥0∞ := ENNReal.ofReal (tT m)
  let W : ℝ≥0∞ := wishC (m + 5) m
  have h52 : 0 < Real.Gamma (5 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hT : 0 < tT m := div_pos (mul_pos (pow_pos hh_pos m) h52) (gam_pos (m + 4))
  have hT0 : T ≠ 0 := (ENNReal.ofReal_pos.2 hT).ne'
  have hTt : T ≠ ∞ := ENNReal.ofReal_ne_top
  have hW : W ≠ ∞ := wishC_ne_top (m + 5) m
  have h1 : kapM m = wishC (m + 2) (m + 2) * ∫⁻ x in Ioi (0 : ℝ), c x * innerI m x :=
    congrArg (fun q : ℝ≥0∞ => wishC (m + 2) (m + 2) * q) (kap_shift m)
  have h2 : wishC (m + 2) (m + 2) * T = K * W := const_ratio m
  have h3 : W * ∫⁻ x in Ioi (0 : ℝ), c x * innerI m x =
      T * ∫⁻ x in Ioi (0 : ℝ), c x * chiJ m x := by
    refine (lintegral_const_mul' W (fun x => c x * innerI m x) hW).symm.trans
      (Eq.trans ?_ (lintegral_const_mul' T (fun x => c x * chiJ m x) hTt))
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have h4 : W * innerI m x = T * chiJ m x := innerI_chi hx
    change W * (c x * innerI m x) = T * (c x * chiJ m x)
    rw [mul_left_comm, h4, mul_left_comm]
  change kapM m = K * ∫⁻ x in Ioi (0 : ℝ), c x * chiJ m x
  refine (ENNReal.mul_left_inj hT0 hTt).1 ?_
  rw [h1, mul_right_comm (wishC (m + 2) (m + 2)), h2, mul_assoc K W, h3, mul_assoc K, mul_comm T]

/-- **Paper Lemma 8, exact form.** -/
theorem kapM_eq (m : ℕ) : kapM m = ENNReal.ofReal (((m : ℝ) + 1) / (16 * ((m : ℝ) + 2))) *
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y * Real.exp (-(y / 2))) *
      ∫⁻ Y, ENNReal.ofReal ((√(1 + y / (((m : ℝ) + 2) * Y)))⁻¹ ^ m) ∂chiSq5 := by
  have hd : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hd1 : ((m : ℝ) + 2) * ((m : ℝ) + 2)⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
  have hdi : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := inv_pos.2 hd
  have hK : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) / 8 := by positivity
  have hi2 : (0 : ℝ) ≤ ((m : ℝ) + 2)⁻¹ / 2 := by positivity
  let J : ℝ → ℝ≥0∞ := fun y =>
    ∫⁻ Y, ENNReal.ofReal ((√(1 + y / (((m : ℝ) + 2) * Y)))⁻¹ ^ m) ∂chiSq5
  have h1 : ∀ y : ℝ,
      ENNReal.ofReal (((m : ℝ) + 2)⁻¹ * y / 2 *
        Real.exp (-(((m : ℝ) + 2) * (((m : ℝ) + 2)⁻¹ * y) / 2))) * chiJ m (((m : ℝ) + 2)⁻¹ * y) =
      ENNReal.ofReal (((m : ℝ) + 2)⁻¹ / 2) * (ENNReal.ofReal (y * Real.exp (-(y / 2))) * J y) := by
    intro y
    have e1 : ((m : ℝ) + 2) * (((m : ℝ) + 2)⁻¹ * y) = y := by rw [← mul_assoc, hd1, one_mul]
    have e2 : ((m : ℝ) + 2)⁻¹ * y / 2 * Real.exp (-(y / 2)) =
        ((m : ℝ) + 2)⁻¹ / 2 * (y * Real.exp (-(y / 2))) := by ring
    have e3 : chiJ m (((m : ℝ) + 2)⁻¹ * y) = J y := by
      refine lintegral_congr fun Y => ?_
      have e4 : ((m : ℝ) + 2)⁻¹ * y / Y = y / (((m : ℝ) + 2) * Y) := by
        rw [inv_mul_eq_div, div_div]
      rw [e4]
    rw [e1, e2, e3, ENNReal.ofReal_mul hi2, mul_assoc]
  have h2 : ((m : ℝ) + 1) * ((m : ℝ) + 2) / 8 * (((m : ℝ) + 2)⁻¹ * (((m : ℝ) + 2)⁻¹ / 2)) =
      ((m : ℝ) + 1) / (16 * ((m : ℝ) + 2)) := by
    rw [div_eq_mul_inv (((m : ℝ) + 1)) (16 * ((m : ℝ) + 2)), mul_inv]
    linear_combination (((m : ℝ) + 1) * ((m : ℝ) + 2)⁻¹ / 16) * hd1
  change kapM m = ENNReal.ofReal (((m : ℝ) + 1) / (16 * ((m : ℝ) + 2))) *
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y * Real.exp (-(y / 2))) * J y
  rw [kapM_eq_x, lint_scale hdi, lintegral_congr h1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h2, ENNReal.ofReal_mul hK,
    ENNReal.ofReal_mul hdi.le, mul_assoc, mul_assoc]

end B301Lim

#print axioms B301Lim.kapM_eq
