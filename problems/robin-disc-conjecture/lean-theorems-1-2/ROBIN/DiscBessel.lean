import ROBIN.Disc
import ROBIN.Bessel
open MeasureTheory Set Metric
open scoped Real ENNReal

/-! The exact disc eigenvalue: with `4c = μ²`, `Φ(z) = G 0 (c|z|²) = J₀(μ|z|)` positive on the
closed disc, and `b = 2c G₁(c)/G₀(c) = μ J₁(μ)/J₀(μ)`, we get `F(disc; 2πb) = 4πc`. -/
namespace RobinDisc

noncomputable def bf (c : ℝ) : ℝ := 2 * c * G 1 c / G 0 c

/-- `w(z)`, so that `-∇Φ/Φ = w z`. -/
noncomputable def wf (c : ℝ) (z : ℂ) : ℝ := 2 * c * G 1 (c * ‖z‖^2) / G 0 (c * ‖z‖^2)

/-- The divergence of `u² w X`. -/
noncomputable def Hf (c : ℝ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  2 * (wf c z * u z ^ 2) + (4 * c^2 * ‖z‖^2 * (G 1 (c * ‖z‖^2) ^ 2 - G 2 (c * ‖z‖^2) * G 0 (c * ‖z‖^2))
    / G 0 (c * ‖z‖^2) ^ 2 * u z ^ 2 + wf c z * (2 * u z * fderiv ℝ u z z))

variable {c : ℝ}

lemma arg_mem (hc : 0 ≤ c) {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : c * ‖z‖^2 ∈ Icc 0 c := by
  have h : ‖z‖ ≤ 1 := by simpa using hz
  have : ‖z‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg z) h
  exact ⟨by positivity, by nlinarith⟩

lemma sq_fderiv (z : ℂ) : HasFDerivAt (fun z : ℂ => c * ‖z‖^2) (c • (2 • innerSL ℝ z)) z :=
  (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul c

lemma G_comp_fderiv (n : ℕ) (z : ℂ) : HasFDerivAt (fun z : ℂ => G n (c * ‖z‖^2))
    ((- G (n+1) (c * ‖z‖^2)) • (c • (2 • innerSL ℝ z))) z :=
  (G_hasDerivAt n _).comp_hasFDerivAt z (sq_fderiv z)

lemma fderiv_f (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) (z : ℂ) (h0 : G 0 (c * ‖z‖^2) ≠ 0) :
    DifferentiableAt ℝ (fun z => wf c z * u z ^ 2) z ∧
    2 * (wf c z * u z ^ 2) + fderiv ℝ (fun z => wf c z * u z ^ 2) z z = Hf c u z := by
  have h1 := (((G_hasDerivAt 1 (c*‖z‖^2)).const_mul (2*c)).div (G_hasDerivAt 0 _) h0).comp_hasFDerivAt z
    (sq_fderiv z)
  have h2 := (hu.differentiable one_ne_zero z).hasFDerivAt.pow 2
  have h3 := h1.mul h2
  have h4 : HasFDerivAt (fun z => wf c z * u z ^ 2) _ z := h3
  refine ⟨h4.differentiableAt, ?_⟩
  rw [h4.fderiv, Hf]
  simp [wf]
  field_simp
  ring

lemma Hf_cont (hc : 0 ≤ c) (hG : ∀ t ∈ Icc 0 c, 0 < G 0 t) (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) :
    ContinuousOn (Hf c u) (closedBall 0 1) := by
  have c0 := hu.continuous
  have c1 := hu.continuous_fderiv one_ne_zero
  have c2 := c1.clm_apply continuous_id
  simp only [id] at c2
  have g0 := G_cont 0
  have g1 := G_cont 1
  have g2 := G_cont 2
  have ne : ∀ z ∈ closedBall (0:ℂ) 1, G 0 (c * ‖z‖^2) ≠ 0 := fun z hz => (hG _ (arg_mem hc hz)).ne'
  have w : ContinuousOn (wf c) (closedBall 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) ne
  unfold Hf
  refine (continuousOn_const.mul (w.mul (by fun_prop))).add (ContinuousOn.add ?_ (w.mul (by fun_prop)))
  exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => pow_ne_zero 2 (ne z hz)).mul (by fun_prop)

lemma intOn_ball' {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall

lemma energy_eq (hc : 0 ≤ c) (hG : ∀ t ∈ Icc 0 c, 0 < G 0 t) (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) :
    energy (ball 0 1) (2*π*bf c / perimeter (ball 0 1)) u =
      ∫ z in ball (0:ℂ) 1, (‖fderiv ℝ u z‖^2 + Hf c u z) := by
  have c0 := hu.continuous
  have c1 := hu.continuous_fderiv one_ne_zero
  have key := fun z hz => fderiv_f (c := c) u hu z (hG _ (arg_mem hc hz)).ne'
  have hco := Hf_cont hc hG u hu
  have h := disc_bdry (bf c) (fun z => u z ^ 2) (fun z => wf c z * u z ^ 2) (by fun_prop)
    (fun z hz => (key z hz).1) (hco.congr fun z hz => (key z hz).2)
    (fun z hz => by simp [wf, bf, hz])
  rw [energy, h, setIntegral_congr_fun measurableSet_ball fun z hz => (key z (ball_subset_closedBall hz)).2,
    ← integral_add (intOn_ball (by fun_prop)) (intOn_ball' hco)]

/-- `div(u² w X) = 4c u² - 2 u w (...)`, after the Bessel recurrence. -/
lemma Hf_eq (u : ℂ → ℝ) (z : ℂ) (h0 : G 0 (c * ‖z‖^2) ≠ 0) :
    Hf c u z = 4 * c * u z ^ 2 + wf c z ^ 2 * ‖z‖^2 * u z ^ 2 + 2 * wf c z * u z * fderiv ℝ u z z := by
  have r := G_rec (c * ‖z‖^2)
  rw [Hf, wf]
  set g0 := G 0 (c * ‖z‖^2)
  set g1 := G 1 (c * ‖z‖^2)
  set g2 := G 2 (c * ‖z‖^2)
  field_simp
  linear_combination (-4 * c * u z ^ 2 * g0) * r

lemma disc_ge (hc : 0 ≤ c) (hG : ∀ t ∈ Icc 0 c, 0 < G 0 t) (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) :
    4 * c * (∫ z in ball (0:ℂ) 1, u z ^ 2) ≤
      energy (ball 0 1) (2*π*bf c / perimeter (ball 0 1)) u := by
  have c0 := hu.continuous
  have c1 := hu.continuous_fderiv one_ne_zero
  rw [energy_eq hc hG u hu, ← integral_const_mul]
  refine setIntegral_mono_on (intOn_ball (by fun_prop))
    (intOn_ball' (ContinuousOn.add (by fun_prop) (Hf_cont hc hG u hu))) measurableSet_ball fun z hz => ?_
  rw [Hf_eq u z (hG _ (arg_mem hc (ball_subset_closedBall hz))).ne']
  have k := (fderiv ℝ u z).le_opNorm z
  rw [Real.norm_eq_abs] at k
  have k3 := mul_le_mul_of_nonneg_left k (abs_nonneg (wf c z * u z))
  rw [← abs_mul] at k3
  have k4 := neg_abs_le (wf c z * u z * fderiv ℝ u z z)
  nlinarith [sq_nonneg (‖fderiv ℝ u z‖ - |wf c z * u z| * ‖z‖), sq_abs (wf c z * u z)]

lemma Phi_contDiff (c : ℝ) : ContDiff ℝ 1 fun z : ℂ => G 0 (c * ‖z‖^2) := by
  have h : ContDiff ℝ 1 (G 0) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (G_hasDerivAt 0 t).differentiableAt, ?_⟩
    rw [show deriv (G 0) = fun t => -G 1 t from funext fun t => (G_hasDerivAt 0 t).deriv]
    exact (G_cont 1).neg
  exact h.comp (contDiff_const.mul (contDiff_norm_sq ℝ))

lemma disc_attained (hc : 0 ≤ c) (hG : ∀ t ∈ Icc 0 c, 0 < G 0 t) :
    energy (ball 0 1) (2*π*bf c / perimeter (ball 0 1)) (fun z => G 0 (c * ‖z‖^2)) =
      4 * c * ∫ z in ball (0:ℂ) 1, G 0 (c * ‖z‖^2) ^ 2 := by
  rw [energy_eq hc hG _ (Phi_contDiff c), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have h0 := (hG _ (arg_mem hc (ball_subset_closedBall hz))).ne'
  rw [Hf_eq _ z h0, (G_comp_fderiv 0 z).fderiv]
  have n1 : ‖(- G (0+1) (c * ‖z‖^2)) • (c • (2 • innerSL ℝ z))‖ ^ 2 =
      4 * c^2 * G 1 (c * ‖z‖^2)^2 * ‖z‖^2 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, norm_smul, norm_smul, innerSL_apply_norm, mul_pow, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    norm_num; ring
  have n2 : ((- G (0+1) (c * ‖z‖^2)) • (c • (2 • innerSL ℝ z))) z = -2 * c * G 1 (c * ‖z‖^2) * ‖z‖^2 := by
    simp; ring
  rw [n1, n2, wf]
  field_simp
  ring

lemma Phi_adm (hc : 0 ≤ c) (hG : ∀ t ∈ Icc 0 c, 0 < G 0 t) :
    Adm (ball 0 1) (fun z => G 0 (c * ‖z‖^2)) := by
  refine ⟨Phi_contDiff c, ?_⟩
  have hco := (Phi_contDiff c).continuous
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun z => sq_nonneg _)
    (intOn_ball (hco.pow 2))]
  refine lt_of_lt_of_le (measure_ball_pos volume (0:ℂ) one_pos) (measure_mono fun z hz => ⟨?_, hz⟩)
  exact pow_ne_zero 2 (hG _ (arg_mem hc (ball_subset_closedBall hz))).ne'

/-- The exact value on the disc. -/
theorem disc_exact (hc : 0 ≤ c) (hG : ∀ t ∈ Icc 0 c, 0 < G 0 t) :
    FE (ball 0 1) (2*π*bf c) = ((4*π*c : ℝ) : EReal) := by
  have hp := Real.pi_pos
  refine le_antisymm ?_ (le_iInf fun ⟨u, hu, hpos⟩ => EReal.coe_le_coe_iff.2 ?_)
  · have ad := Phi_adm hc hG
    refine (iInf_le (fun u : {u : ℂ → ℝ // Adm (ball 0 1) u} =>
      (quot (ball 0 1) (2*π*bf c) u.1 : EReal)) ⟨_, ad⟩).trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_))
    dsimp only
    rw [quot, disc_attained hc hG, area_ball, mul_div_cancel_right₀ _ ad.2.ne']; ring
  · dsimp only
    rw [quot, area_ball]
    have := (le_div_iff₀ hpos).2 (disc_ge hc hG u hu)
    calc 4*π*c = π*(4*c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hp.le

end RobinDisc
