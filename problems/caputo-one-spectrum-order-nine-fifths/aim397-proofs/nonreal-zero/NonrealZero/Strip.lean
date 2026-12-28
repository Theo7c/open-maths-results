import NonrealZero.Phi

/-! The regularised integrand `D_P = e^{-Py} H_0(y) - e^{-(P-9/10)y} y^{-1/5}` on the half strip:
continuity up to the corner, the simple pole at `y_1`, and the three size estimates. -/

open MeasureTheory Set Filter Topology

namespace AIM397.NonrealZero

/-- Numerator of `e^{-Py} H_0(y)`. -/
noncomputable def num (P y : ℂ) : ℂ :=
  Complex.exp (-(P * y)) * (Complex.exp y * rr y ^ (-(1 / 5) : ℂ))

/-- The model integrand `e^{-(P-9/10)y} y^{-1/5}`. -/
noncomputable def mdl (P y : ℂ) : ℂ :=
  Complex.exp (-((P - 9 / 10) * y)) * y ^ (-(1 / 5) : ℂ)

noncomputable def DD (P y : ℂ) : ℂ := num P y / phi y - mdl P y

/-- The residue of `D_P` at `y_1`. -/
noncomputable def resid (P : ℂ) : ℂ := num P y1 / deriv phi y1

lemma num_diff (P : ℂ) {y : ℂ} (h : Strip y) : DifferentiableAt ℂ (num P) y := by
  unfold num
  refine DifferentiableAt.mul (by fun_prop) (DifferentiableAt.mul (by fun_prop) ?_)
  exact (rr_hasDerivAt y).differentiableAt.cpow_const (rr_slit h)

lemma mdl_diff (P : ℂ) {y : ℂ} (h : Strip y) : DifferentiableAt ℂ (mdl P) y := by
  unfold mdl
  exact DifferentiableAt.mul (by fun_prop) (differentiableAt_id.cpow_const (y_slit h))

lemma DD_diff (P : ℂ) {y : ℂ} (h : Strip y) (hy : y ≠ y1) : DifferentiableAt ℂ (DD P) y :=
  ((num_diff P h).div (phi_hasDerivAt h).differentiableAt (phi_ne_zero h hy)).sub (mdl_diff P h)

/-- `-2πi` times the residue is `R(P)`. -/
lemma resid_eq (P : ℂ) : -(2 * Real.pi * Complex.I * resid P) = R P := by
  have hs : (Real.sin (Real.pi / 5) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 sin36_pos.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hrr : rr y1 ^ (-(1 / 5) : ℂ) =
      Complex.exp (((Real.pi / 9 : ℝ) : ℂ) * Complex.I) * rr y1 ^ (9 / 5 - 1 : ℂ) := by
    rw [rr_y1_cpow, rr_y1_cpow, ← Complex.exp_add]; congr 1; push_cast; ring
  have hne : rr y1 ^ (9 / 5 - 1 : ℂ) ≠ 0 := by rw [rr_y1_cpow]; exact Complex.exp_ne_zero _
  have hI := Complex.I_ne_zero
  have he := Complex.exp_ne_zero y1
  rw [resid, (phi_hasDerivAt y1_strip).deriv, two_ww_y1, num, hrr, R, alpha, c, mul_comm P y1]
  generalize Complex.exp (((Real.pi / 9 : ℝ) : ℂ) * Complex.I) = A
  generalize Complex.exp (-(y1 * P)) = B
  generalize rr y1 ^ (9 / 5 - 1 : ℂ) = C at hne ⊢
  generalize Complex.exp y1 = E at he ⊢
  push_cast at hs ⊢
  field_simp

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

lemma strip_mem_nhds_y1 : {y | Strip y} ∈ 𝓝 y1 := by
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
  exact mem_of_superset hU1 hUs

/-- `N/phi` has at most a simple pole at `y_1`. -/
lemma phi_pole {N : ℂ → ℂ} (hN : DifferentiableAt ℂ N y1) :
    ∃ L, Tendsto (fun y => N y / phi y - N y1 / deriv phi y1 * (y - y1)⁻¹) (𝓝[≠] y1) (𝓝 L) :=
  quotient_pole strip_mem_nhds_y1 hN
    (fun _ hy => (phi_hasDerivAt hy).differentiableAt.differentiableWithinAt) phi_y1 phi_deriv_y1_ne

/-- `D_P` has at most a simple pole at `y_1`. -/
lemma DD_pole (P : ℂ) :
    ∃ L, Tendsto (fun y => DD P y - resid P * (y - y1)⁻¹) (𝓝[≠] y1) (𝓝 L) := by
  obtain ⟨L, hL⟩ := phi_pole (num_diff P y1_strip)
  refine ⟨_, (hL.sub ((mdl_diff P y1_strip).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds)).congr fun y => ?_⟩
  rw [DD, resid]; ring

/-! ### Norms -/

lemma norm_cpow_m15 (z : ℂ) : ‖z ^ (-(1 / 5) : ℂ)‖ = ‖z‖ ^ (-(1 / 5) : ℝ) := by
  rw [← Complex.norm_cpow_real]; push_cast; rfl

lemma norm_ww (y : ℂ) : ‖ww y‖ = ‖rr y‖ ^ (9 / 5 : ℝ) := by
  rw [ww, ← Complex.norm_cpow_real]; push_cast; rfl

lemma norm_mdl (P y : ℂ) :
    ‖mdl P y‖ = Real.exp (-((P.re - 9 / 10) * y.re - P.im * y.im)) * ‖y‖ ^ (-(1 / 5) : ℝ) := by
  rw [mdl, norm_mul, norm_cpow_m15, Complex.norm_exp]
  congr 2
  have h : (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) := by push_cast; rfl
  rw [h]; simp only [Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

lemma norm_num (P y : ℂ) : ‖num P y‖ =
    Real.exp (-((P.re - 1) * y.re - P.im * y.im)) * ‖rr y‖ ^ (-(1 / 5) : ℝ) := by
  rw [num, norm_mul, norm_mul, norm_cpow_m15, Complex.norm_exp, Complex.norm_exp, ← mul_assoc,
    ← Real.exp_add]
  congr 2
  simp only [Complex.neg_re, Complex.mul_re]; ring

/-! ### Factoring out the model -/

/-- `Q(y) = e^{y/10} (r/y)^{-1/5}`. -/
noncomputable def QQ (y : ℂ) : ℂ := Complex.exp (y / 10) * (rr y / y) ^ (-(1 / 5) : ℂ)

lemma DD_factor (P : ℂ) {y : ℂ} (h : Strip y) (hre : 0 < (rr y / y).re) :
    DD P y = mdl P y * (QQ y / phi y - 1) := by
  have hπ := Real.pi_pos
  have hy0 : y ≠ 0 := h.2.2.2
  have hq0 : rr y / y ≠ 0 := fun h0 => by simp [h0] at hre
  have a1 : |y.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.2 h.1
  have a2 : |(rr y / y).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have hmem : y.arg + (rr y / y).arg ∈ Ioc (-Real.pi) Real.pi := by
    have := abs_le.1 a1; have := abs_lt.1 a2
    constructor <;> linarith
  have e : rr y ^ (-(1 / 5) : ℂ) = y ^ (-(1 / 5) : ℂ) * (rr y / y) ^ (-(1 / 5) : ℂ) := by
    conv_lhs => rw [show rr y = y * (rr y / y) by field_simp]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hy0 hq0), Complex.cpow_def_of_ne_zero hy0,
      Complex.cpow_def_of_ne_zero hq0, Complex.log_mul hy0 hq0 hmem, ← Complex.exp_add]
    congr 1; ring
  have e2 : Complex.exp (-(P * y)) * Complex.exp y =
      Complex.exp (-((P - 9 / 10) * y)) * Complex.exp (y / 10) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [DD, num, e, mdl, QQ, mul_sub, mul_one, ← mul_assoc, e2]
  ring

lemma DD_zero (P : ℂ) : DD P 0 = 0 := by
  simp [DD, num, mdl, rr]

/-- `D_P` extends continuously by `0` to the corner. -/
lemma DD_corner (P : ℂ) : Tendsto (DD P) (𝓝[{y | Strip y}] 0) (𝓝 0) := by
  -- the quotient `r/y`
  set ρ := dslope Complex.exp 0 with hρ
  have hρd : DifferentiableAt ℂ ρ 0 :=
    ((Complex.differentiableOn_dslope (univ_mem)).2
      Complex.differentiable_exp.differentiableOn).differentiableAt univ_mem
  have hρ0 : ρ 0 = 1 := by rw [hρ, dslope_same]; simp
  have hρy : ∀ y : ℂ, y ≠ 0 → rr y / y = ρ y := fun y hy => by
    rw [hρ, dslope_of_ne _ hy, slope_def_field, rr]; simp
  have hre : ∀ᶠ y in 𝓝 (0 : ℂ), 0 < (ρ y).re := by
    have : ContinuousAt (fun y => (ρ y).re) 0 := Complex.continuous_re.continuousAt.comp hρd.continuousAt
    exact this.eventually (lt_mem_nhds (by simp [hρ0]))
  -- `Q - 1 = O(y)`
  have hQd : DifferentiableAt ℂ (fun y => Complex.exp (y / 10) * ρ y ^ (-(1 / 5) : ℂ)) 0 := by
    refine DifferentiableAt.mul (by fun_prop) (hρd.cpow_const ?_)
    rw [hρ0]; exact Complex.one_mem_slitPlane
  have hQO := hQd.isBigO_sub
  simp only [zero_div, Complex.exp_zero, hρ0, Complex.one_cpow, mul_one, sub_zero] at hQO
  obtain ⟨C1, hC1⟩ := hQO.bound
  -- `r = O(y)`
  have hrO := (rr_hasDerivAt 0).differentiableAt.isBigO_sub
  have hr0 : rr 0 = 0 := by simp [rr]
  simp only [hr0, sub_zero] at hrO
  obtain ⟨C2, hC2⟩ := hrO.bound
  have hrs : ∀ᶠ y in 𝓝 (0 : ℂ), ‖rr y‖ < 1 / 8 := by
    have : ContinuousAt (fun y => ‖rr y‖) 0 := (rr_hasDerivAt 0).continuousAt.norm
    exact this.eventually (gt_mem_nhds (by simp [hr0]))
  have hmc : ContinuousAt (fun y : ℂ => Real.exp (-((P.re - 9 / 10) * y.re - P.im * y.im))) 0 :=
    (Real.continuous_exp.comp (by fun_prop)).continuousAt
  have hme : ∀ᶠ y in 𝓝 (0 : ℂ),
      Real.exp (-((P.re - 9 / 10) * y.re - P.im * y.im)) < 2 :=
    hmc.eventually (gt_mem_nhds (by simp))
  have hlim : Tendsto (fun y : ℂ => 2 * (2 * (|C1| + 4 * |C2|)) * ‖y‖ ^ (4 / 5 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun y : ℂ => ‖y‖ ^ (4 / 5 : ℝ)) 0 :=
      continuous_norm.continuousAt.rpow_const (Or.inr (by norm_num))
    have h2 := h1.tendsto.const_mul (2 * (2 * (|C1| + 4 * |C2|)))
    simpa [Real.zero_rpow (by norm_num : (4 / 5 : ℝ) ≠ 0)] using h2
  refine squeeze_zero_norm' ?_ (hlim.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hre, nhdsWithin_le_nhds hC1,
    nhdsWithin_le_nhds hC2, nhdsWithin_le_nhds hrs, nhdsWithin_le_nhds hme] with y hy h1 h2 h3 h4 h5
  have hy : Strip y := hy
  have hy0 := hy.2.2.2
  have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hG := G_bounds
  have hw : ‖ww y‖ ≤ ‖rr y‖ := by
    rw [norm_ww]
    calc ‖rr y‖ ^ (9 / 5 : ℝ) ≤ ‖rr y‖ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge
            (norm_pos_iff.2 (Complex.slitPlane_ne_zero (rr_slit hy))) (by linarith) (by norm_num)
      _ = _ := Real.rpow_one _
  have hphi1 : ‖phi y - 1‖ ≤ 2 * ‖rr y‖ := by
    have e : phi y - 1 = ww y * (ww y - G) := by rw [phi]; ring
    have h6 : ‖ww y - G‖ ≤ 2 := by
      calc _ ≤ ‖ww y‖ + ‖(G : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 / 8 + G := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
        _ ≤ 2 := by linarith
    rw [e, norm_mul]
    nlinarith [norm_nonneg (ww y), norm_nonneg (ww y - G), norm_nonneg (rr y)]
  have hphi : 1 / 2 ≤ ‖phi y‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - phi y)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith
  have hphi0 : phi y ≠ 0 := norm_pos_iff.1 (by linarith)
  have hQ1 : ‖QQ y - 1‖ ≤ |C1| * ‖y‖ := by
    rw [QQ, hρy y hy0]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hyp.le)
  have hr : ‖rr y‖ ≤ |C2| * ‖y‖ := h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hyp.le)
  have hfac : ‖QQ y / phi y - 1‖ ≤ 2 * (|C1| + 4 * |C2|) * ‖y‖ := by
    have e : QQ y / phi y - 1 = ((QQ y - 1) - (phi y - 1)) / phi y := by field_simp; ring
    rw [e, norm_div, div_le_iff₀ (by linarith)]
    have h7 : ‖(QQ y - 1) - (phi y - 1)‖ ≤ (|C1| + 2 * |C2|) * ‖y‖ :=
      (norm_sub_le _ _).trans (by linarith)
    have h8 : 0 ≤ |C1| * ‖y‖ := by positivity
    have h9 : 0 ≤ |C2| * ‖y‖ := by positivity
    calc _ ≤ (|C1| + 2 * |C2|) * ‖y‖ := h7
      _ ≤ 2 * (|C1| + 4 * |C2|) * ‖y‖ * (1 / 2) := by nlinarith
      _ ≤ _ := by gcongr
  rw [DD_factor P hy (by rw [hρy y hy0]; exact h1), norm_mul, norm_mdl]
  have hp : ‖y‖ ^ (-(1 / 5) : ℝ) * ‖y‖ = ‖y‖ ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_add_one hyp.ne']; norm_num
  calc _ ≤ 2 * ‖y‖ ^ (-(1 / 5) : ℝ) * (2 * (|C1| + 4 * |C2|) * ‖y‖) := by gcongr
    _ = 2 * (2 * (|C1| + 4 * |C2|)) * (‖y‖ ^ (-(1 / 5) : ℝ) * ‖y‖) := by ring
    _ = _ := by rw [hp]

lemma DD_cont (P : ℂ) {y : ℂ} (h1 : 0 ≤ y.re) (h2 : -(Real.pi / 2) ≤ y.im) (h3 : y.im ≤ 0)
    (hy : y ≠ y1) :
    ContinuousWithinAt (DD P) {z | 0 ≤ z.re ∧ -(Real.pi / 2) ≤ z.im ∧ z.im ≤ 0} y := by
  by_cases h0 : y = 0
  · subst h0
    have hsub : {z : ℂ | 0 ≤ z.re ∧ -(Real.pi / 2) ≤ z.im ∧ z.im ≤ 0} ⊆ insert 0 {y | Strip y} := by
      intro z hz
      by_cases h : z = 0
      · exact Or.inl h
      · exact Or.inr ⟨hz.1, hz.2.1, hz.2.2, h⟩
    refine ContinuousWithinAt.mono ?_ hsub
    rw [continuousWithinAt_insert_self]
    change Tendsto (DD P) _ (𝓝 (DD P 0))
    rw [DD_zero]
    exact DD_corner P
  · exact (DD_diff P ⟨h1, h2, h3, h0⟩ hy).continuousAt.continuousWithinAt

end AIM397.NonrealZero
