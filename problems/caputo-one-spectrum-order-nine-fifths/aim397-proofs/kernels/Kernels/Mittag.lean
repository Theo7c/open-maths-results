import Kernels.Defs

/-! The Mittag-Leffler function `E_{α,b}`, `α > 1`, `b ≥ 1`: convergence, analyticity, size. -/

open MeasureTheory Set Filter Topology

namespace AIM397.Kernels

/-- The constant in `C k! ≤ Γ(αk + b)`. -/
noncomputable def cst (b : ℝ) : ℝ := min 1 (Real.Gamma b)

lemma cst_pos {b : ℝ} (hb : 1 ≤ b) : 0 < cst b :=
  lt_min one_pos (Real.Gamma_pos_of_pos (by linarith))

lemma gam_pos {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) (k : ℕ) : 0 < Real.Gamma (α * k + b) :=
  Real.Gamma_pos_of_pos (by positivity)

lemma cst_le {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) (k : ℕ) :
    cst b * k.factorial ≤ Real.Gamma (α * k + b) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h : cst b ≤ Real.Gamma b := min_le_right _ _
    simpa using h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k.factorial : ℝ) ≤ Real.Gamma (α * k + b) := by
    rw [← Real.Gamma_nat_eq_factorial]
    refine Real.Gamma_strictMonoOn_Ici.monotoneOn ?_ ?_ ?_
    · simp only [mem_Ici]; linarith
    · simp only [mem_Ici]; nlinarith
    · nlinarith
  calc _ ≤ 1 * (k.factorial : ℝ) := by gcongr; exact min_le_left _ _
    _ ≤ _ := by rwa [one_mul]

lemma ml_term_norm {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) (z : ℂ) (k : ℕ) :
    ‖z ^ k / ((Real.Gamma (α * k + b) : ℝ) : ℂ)‖ = ‖z‖ ^ k / Real.Gamma (α * k + b) := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (gam_pos hα hb k).le]

lemma ml_term_le {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / Real.Gamma (α * k + b) ≤ (cst b)⁻¹ * (x ^ k / k.factorial) := by
  have h0 := cst_pos hb
  have h1 : (0 : ℝ) < k.factorial := by positivity
  calc _ ≤ x ^ k / (cst b * k.factorial) := by
        gcongr; exact cst_le hα hb k
    _ = _ := by field_simp

lemma ml_summable_real {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) {x : ℝ} (hx : 0 ≤ x) :
    Summable fun k : ℕ => x ^ k / Real.Gamma (α * k + b) :=
  Summable.of_nonneg_of_le (fun k => div_nonneg (by positivity) (gam_pos hα hb k).le)
    (ml_term_le hα hb hx) ((Real.summable_pow_div_factorial x).mul_left _)

lemma ml_summable {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) (z : ℂ) :
    Summable fun k : ℕ => ‖z ^ k / ((Real.Gamma (α * k + b) : ℝ) : ℂ)‖ := by
  simp_rw [ml_term_norm hα hb]
  exact ml_summable_real hα hb (norm_nonneg z)

lemma ml_hasSum {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) (z : ℂ) :
    HasSum (fun k : ℕ => z ^ k / ((Real.Gamma (α * k + b) : ℝ) : ℂ)) (ML α b z) :=
  (ml_summable hα hb z).of_norm.hasSum

/-- `E_{α,b}` is entire. -/
theorem ML_differentiable {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) : Differentiable ℂ (ML α b) := by
  intro z
  have hz : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by simp
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun (k : ℕ) (z : ℂ) => z ^ k / ((Real.Gamma (α * k + b) : ℝ) : ℂ))
    (ml_summable_real hα hb (by positivity : 0 ≤ ‖z‖ + 1))
    (fun k => ((differentiable_id.pow k).div_const _).differentiableOn) Metric.isOpen_ball
    (fun k w hw => by
      rw [ml_term_norm hα hb]
      have : ‖w‖ ≤ ‖z‖ + 1 := (mem_ball_zero_iff.1 hw).le
      have := gam_pos hα hb k
      gcongr)
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

lemma ML_continuous {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) : Continuous (ML α b) :=
  (ML_differentiable hα hb).continuous

lemma ML_norm_le {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) (z : ℂ) :
    ‖ML α b z‖ ≤ (cst b)⁻¹ * Real.exp ‖z‖ := by
  have h1 : ‖ML α b z‖ ≤ ∑' k : ℕ, ‖z ^ k / ((Real.Gamma (α * k + b) : ℝ) : ℂ)‖ :=
    norm_tsum_le_tsum_norm (ml_summable hα hb z)
  refine h1.trans ?_
  simp_rw [ml_term_norm hα hb]
  have h2 : HasSum (fun k : ℕ => (cst b)⁻¹ * (‖z‖ ^ k / k.factorial))
      ((cst b)⁻¹ * Real.exp ‖z‖) := by
    refine HasSum.mul_left _ ?_
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖z‖
  exact (Summable.tsum_le_tsum (ml_term_le hα hb (norm_nonneg z))
    (ml_summable_real hα hb (norm_nonneg z)) h2.summable).trans h2.tsum_eq.le

/-- Real version of the series. -/
noncomputable def MLr (α b x : ℝ) : ℝ := ∑' k : ℕ, x ^ k / Real.Gamma (α * k + b)

lemma ML_ofReal (α b x : ℝ) : ML α b (x : ℂ) = (MLr α b x : ℂ) := by
  rw [ML, MLr, Complex.ofReal_tsum]; congr 1; ext k; push_cast; rfl

lemma MLr_continuous {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) : Continuous (MLr α b) := by
  have h : MLr α b = fun x : ℝ => (ML α b (x : ℂ)).re := by
    funext x; rw [ML_ofReal, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp ((ML_continuous hα hb).comp Complex.continuous_ofReal)

lemma MLr_nonneg {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ MLr α b x :=
  tsum_nonneg fun k => div_nonneg (by positivity) (gam_pos hα hb k).le

lemma MLr_mono {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    MLr α b x ≤ MLr α b y :=
  Summable.tsum_le_tsum (fun k => by have := gam_pos hα hb k; gcongr)
    (ml_summable_real hα hb hx) (ml_summable_real hα hb (hx.trans hxy))

/-- `|E_{α,b}(z)| ≤ E_{α,b}(|z|)`. -/
lemma ML_norm_le_real {α b : ℝ} (hα : 1 < α) (hb : 1 ≤ b) (z : ℂ) :
    ‖ML α b z‖ ≤ MLr α b ‖z‖ := by
  refine (norm_tsum_le_tsum_norm (ml_summable hα hb z)).trans (le_of_eq ?_)
  simp_rw [ml_term_norm hα hb]; rfl

end AIM397.Kernels
