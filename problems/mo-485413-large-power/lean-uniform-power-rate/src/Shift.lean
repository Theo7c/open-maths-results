/-
Lower bounds for truncated Gaussian averages: shifting a Gaussian vector (Cameron–Martin in finite
dimension) and symmetrising shows that a bilinear form which is large at one pair of points has a
large exponential average.  This replaces an `ε`-net in the low spectral subspace.
-/
import Mathlib
import GaussianE2Full
import Comparison

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

lemma gauss_shift_one (a : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f (y + a) * ex (-(y * a) - a * a / 2) ∂gaussianReal 0 1 = ∫⁻ y, f y ∂gaussianReal 0 1 := by
  have hp := measurable_gaussianPDF 0 1
  have hg : Measurable fun y => f (y + a) * ex (-(y * a) - a * a / 2) :=
    (hf.comp (measurable_add_const a)).mul (measurable_ex.comp (by fun_prop))
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ hp hg,
    lintegral_withDensity_eq_lintegral_mul _ hp hf,
    ← lintegral_add_right_eq_self (fun y => (gaussianPDF 0 1 * f) y) a]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  have e : gaussianPDF 0 1 (y + a) = gaussianPDF 0 1 y * ex (-(y * a) - a * a / 2) := by
    rw [gaussianPDF, gaussianPDF, ex, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      gaussianPDFReal, gaussianPDFReal]
    have e2 : ∀ c x y z : ℝ, x = y + z → c * Real.exp x = c * Real.exp y * Real.exp z := by
      intro c x y z h; rw [h, Real.exp_add, mul_assoc]
    congr 1
    refine e2 _ _ _ _ ?_
    simp only [NNReal.coe_one]; ring
  rw [e]; ring

/-- Shifting a standard Gaussian vector. -/
lemma gv_shift (a : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (z + a) * ex (-(z ⬝ᵥ a) - a ⬝ᵥ a / 2) ∂gv d = ∫⁻ z, f z ∂gv d := by
  set w : (Fin d → ℝ) → ℝ≥0∞ := fun z => ex (-(z ⬝ᵥ a) - a ⬝ᵥ a / 2) with hw
  have hwm : Measurable w := measurable_ex.comp (by unfold dotProduct; fun_prop)
  have hadd : Measurable fun z : Fin d → ℝ => z + a := by fun_prop
  have key : gv d = ((gv d).withDensity w).map (fun z => z + a) := by
    refine Measure.pi_eq fun s hs => ?_
    have hS : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
    rw [Measure.map_apply hadd hS, withDensity_apply _ (hadd hS),
      ← lintegral_indicator (hadd hS)]
    have e : ∀ z : Fin d → ℝ, ((fun z : Fin d → ℝ => z + a) ⁻¹' Set.pi Set.univ s).indicator w z
        = ∏ i, ((s i).indicator 1 (z i + a i) * ex (-(z i * a i) - a i * a i / 2)) := by
      intro z
      rw [Finset.prod_mul_distrib, ← ex_sum]
      have e1 : ∑ i, (-(z i * a i) - a i * a i / 2) = -(z ⬝ᵥ a) - a ⬝ᵥ a / 2 := by
        simp only [dotProduct, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_div]
      rw [e1]
      by_cases h : ∀ i, z i + a i ∈ s i
      · rw [Set.indicator_of_mem (by simpa [Set.mem_pi] using h),
          Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (h i) _]
        simp [hw]
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_pi] using h)]
        obtain ⟨i, hi⟩ := not_forall.1 h
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), zero_mul]
    simp_rw [e]
    rw [lint_pi_prod (gaussianReal 0 1)
      (fun i y => (s i).indicator 1 (y + a i) * ex (-(y * a i) - a i * a i / 2)) fun i => by
        exact ((measurable_one.indicator (hs i)).comp (measurable_add_const _)).mul
          (measurable_ex.comp (by fun_prop))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gauss_shift_one (a i) (measurable_one.indicator (hs i)), lintegral_indicator_one (hs i)]
  conv_rhs => rw [key]
  have hfa : Measurable fun z => f (z + a) := hf.comp hadd
  rw [lintegral_map hf hadd, lintegral_withDensity_eq_lintegral_mul _ hwm hfa]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  exact mul_comm _ _

lemma gv_neg : MeasurePreserving (fun z : Fin d → ℝ => -z) (gv d) (gv d) := by
  simpa using gv_isometry (n := d) (LinearIsometryEquiv.neg ℝ)

/-- `|Qz|² ≤ R`. -/
def qball (Q : Mat) (R : ℝ) : Set (Fin d → ℝ) := {z | (Q *ᵥ z) ⬝ᵥ (Q *ᵥ z) ≤ R}

lemma measurableSet_qball (Q : Mat) (R : ℝ) : MeasurableSet (qball Q R) :=
  (isClosed_le (by unfold dotProduct mulVec dotProduct; fun_prop) continuous_const).measurableSet

lemma even_lower {D : Set (Fin d → ℝ)} (hD : MeasurableSet D) (hs : ∀ z, -z ∈ D ↔ z ∈ D)
    (b : Fin d → ℝ) (c : ℝ) : gv d D * ex c ≤ ∫⁻ z in D, ex (c + z ⬝ᵥ b) ∂gv d := by
  have hm : ∀ b : Fin d → ℝ, Measurable fun z : Fin d → ℝ => ex (c + z ⬝ᵥ b) := fun b =>
    measurable_ex.comp (by unfold dotProduct; fun_prop)
  have h1 : ∫⁻ z in D, ex (c + z ⬝ᵥ b) ∂gv d = ∫⁻ z in D, ex (c - z ⬝ᵥ b) ∂gv d := by
    have := gv_neg.setLIntegral_comp_preimage hD (hm b)
    rw [← this, show (fun z : Fin d → ℝ => -z) ⁻¹' D = D from Set.ext hs]
    simp only [neg_dotProduct, sub_eq_add_neg]
  have h2 : 2 * (gv d D * ex c) ≤ 2 * ∫⁻ z in D, ex (c + z ⬝ᵥ b) ∂gv d := by
    calc 2 * (gv d D * ex c) = ∫⁻ _ in D, 2 * ex c ∂gv d := by rw [setLIntegral_const]; ring
      _ ≤ ∫⁻ z in D, (ex (c + z ⬝ᵥ b) + ex (c - z ⬝ᵥ b)) ∂gv d :=
          lintegral_mono fun z => two_ex_le (by linarith)
      _ = _ := by rw [lintegral_add_left (hm b), ← h1, two_mul]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

/-- A truncated exponential average is at least its value at a shifted centre. -/
lemma shift_lower (Q : Mat) {R : ℝ} (a b : Fin d → ℝ) (c : ℝ)
    (ha : (Q *ᵥ a) ⬝ᵥ (Q *ᵥ a) ≤ R / 4) (hhalf : 1 / 2 ≤ gv d (qball Q (R / 4))) :
    1 / 2 * ex (c + a ⬝ᵥ b - a ⬝ᵥ a / 2) ≤ ∫⁻ z in qball Q R, ex (c + z ⬝ᵥ b) ∂gv d := by
  have hm : Measurable fun z : Fin d → ℝ => ex (c + z ⬝ᵥ b) :=
    measurable_ex.comp (by unfold dotProduct; fun_prop)
  rw [← lintegral_indicator (measurableSet_qball Q R),
    ← gv_shift a (hm.indicator (measurableSet_qball Q R))]
  refine (mul_le_mul_left hhalf _).trans ?_
  refine (even_lower (measurableSet_qball Q (R / 4)) (fun z => by
    simp [qball, mulVec_neg]) (b - a) _).trans ?_
  rw [← lintegral_indicator (measurableSet_qball Q (R / 4))]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ qball Q (R / 4)
  · have hz' : z + a ∈ qball Q R := by
      change (Q *ᵥ z) ⬝ᵥ (Q *ᵥ z) ≤ R / 4 at hz
      change (Q *ᵥ (z + a)) ⬝ᵥ (Q *ᵥ (z + a)) ≤ R
      have h := dot_self_nonneg (Q *ᵥ z - Q *ᵥ a)
      rw [mulVec_add]
      simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h ⊢
      linarith
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz', ← ex_add]
    refine ex_mono (le_of_eq ?_)
    simp only [dotProduct_sub, add_dotProduct]; ring
  · rw [Set.indicator_of_notMem hz]; exact zero_le

/-- **Large value of a bilinear form gives a large truncated exponential average.** -/
theorem bilinear_lower (Q M : Mat) {R : ℝ} (l : ℝ) (a a' : Fin d → ℝ)
    (ha : (Q *ᵥ a) ⬝ᵥ (Q *ᵥ a) ≤ R / 4) (ha' : (Q *ᵥ a') ⬝ᵥ (Q *ᵥ a') ≤ R / 4)
    (hhalf : 1 / 2 ≤ gv d (qball Q (R / 4))) :
    1 / 4 * ex (l * ((Q *ᵥ a) ⬝ᵥ M *ᵥ (Q *ᵥ a')) - a ⬝ᵥ a / 2 - a' ⬝ᵥ a' / 2)
      ≤ ∫⁻ z in qball Q R, ∫⁻ z' in qball Q R,
        ex (l * ((Q *ᵥ z) ⬝ᵥ M *ᵥ (Q *ᵥ z'))) ∂gv d ∂gv d := by
  have e1 : ∀ z z' : Fin d → ℝ, l * ((Q *ᵥ z) ⬝ᵥ M *ᵥ (Q *ᵥ z'))
      = 0 + z' ⬝ᵥ (l • (M * Q)ᵀ *ᵥ (Q *ᵥ z)) := by
    intro z z'
    rw [zero_add, dotProduct_smul, smul_eq_mul, mulVec_mulVec, dot_mulVec_transpose,
      dotProduct_comm]
  have e2 : ∀ z : Fin d → ℝ, l * ((Q *ᵥ z) ⬝ᵥ M *ᵥ (Q *ᵥ a'))
      = z ⬝ᵥ (l • Qᵀ *ᵥ (M *ᵥ (Q *ᵥ a'))) := by
    intro z
    rw [dotProduct_smul, smul_eq_mul, dotProduct_mulVec z Qᵀ, vecMul_transpose]
  calc 1 / 4 * ex (l * ((Q *ᵥ a) ⬝ᵥ M *ᵥ (Q *ᵥ a')) - a ⬝ᵥ a / 2 - a' ⬝ᵥ a' / 2)
      = 1 / 2 * (1 / 2 * ex (-(a' ⬝ᵥ a' / 2) + a ⬝ᵥ (l • Qᵀ *ᵥ (M *ᵥ (Q *ᵥ a')))
          - a ⬝ᵥ a / 2)) := by
        rw [← e2, ← mul_assoc]
        congr 1
        · rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
              rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
            show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
              rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        · congr 1; ring
    _ ≤ 1 / 2 * ∫⁻ z in qball Q R, ex (-(a' ⬝ᵥ a' / 2) + z ⬝ᵥ (l • Qᵀ *ᵥ (M *ᵥ (Q *ᵥ a')))) ∂gv d :=
        mul_le_mul_right (shift_lower Q a _ _ ha hhalf) _
    _ = ∫⁻ z in qball Q R, 1 / 2 * ex (-(a' ⬝ᵥ a' / 2)
          + z ⬝ᵥ (l • Qᵀ *ᵥ (M *ᵥ (Q *ᵥ a')))) ∂gv d :=
        (lintegral_const_mul' _ _ (by simp)).symm
    _ ≤ _ := by
        refine lintegral_mono fun z => ?_
        simp_rw [e1 z]
        refine le_trans (le_of_eq ?_) (shift_lower Q a' _ 0 ha' hhalf)
        rw [← e1, ← e2]
        congr 2; ring

/-- Markov for `|Qz|²`. -/
lemma qball_half (Q : Mat) {R : ℝ} (hR0 : 0 < R) (hR : 64 * frobSq Q ≤ R) :
    1 / 2 ≤ gv d (qball Q (R / 4)) := by
  have h1 : ∀ q : Fin d → ℝ, ∫⁻ z, ENNReal.ofReal ((z ⬝ᵥ q) ^ 2) ∂gv d
      ≤ ENNReal.ofReal (8 * (q ⬝ᵥ q)) := by
    intro q
    have hq := dot_self_nonneg q
    have hs : (√(1 - 2 * (1 / 4) : ℝ))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    rcases hq.eq_or_lt with h0 | h0
    · have : q = 0 := dotProduct_self_eq_zero.1 h0.symm
      simp [this]
    · set L := √(q ⬝ᵥ q) with hL
      have hL0 : 0 < L := Real.sqrt_pos.2 h0
      have hL2 : L ^ 2 = q ⬝ᵥ q := Real.sq_sqrt hq
      set u : Fin d → ℝ := L⁻¹ • q with hu
      have hu1 : u ⬝ᵥ u ≤ 1 := by
        rw [hu, dotProduct_smul, smul_dotProduct, ← hL2, smul_eq_mul, smul_eq_mul]
        exact le_of_eq (by field_simp)
      have h2 := lint_sq_dot (θ := 1 / 4) (by norm_num) (by norm_num) u hu1
      calc _ ≤ ∫⁻ z, ENNReal.ofReal (4 * (q ⬝ᵥ q)) * ex (1 / 4 * (z ⬝ᵥ u) ^ 2) ∂gv d := by
            refine lintegral_mono fun z => ?_
            rw [ex, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h3 : z ⬝ᵥ q = L * (z ⬝ᵥ u) := by
              rw [hu, dotProduct_smul, smul_eq_mul]; field_simp
            have h4 := Real.add_one_le_exp (1 / 4 * (z ⬝ᵥ u) ^ 2)
            rw [h3, mul_pow, hL2]
            nlinarith
        _ ≤ ENNReal.ofReal (4 * (q ⬝ᵥ q)) * ENNReal.ofReal 2 := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
            exact h2.trans (ENNReal.ofReal_le_ofReal hs)
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hF := frobSq_nonneg Q
  have h2 : ∫⁻ z, ENNReal.ofReal ((Q *ᵥ z) ⬝ᵥ (Q *ᵥ z)) ∂gv d ≤ ENNReal.ofReal (8 * frobSq Q) := by
    have e : ∀ z : Fin d → ℝ, ENNReal.ofReal ((Q *ᵥ z) ⬝ᵥ (Q *ᵥ z))
        = ∑ i, ENNReal.ofReal ((z ⬝ᵥ fun j => Q i j) ^ 2) := by
      intro z
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      congr 1
      simp only [dotProduct, mulVec, sq, mul_comm]
    simp_rw [e]
    rw [lintegral_finsetSum _ fun i _ => by unfold dotProduct; fun_prop]
    refine (Finset.sum_le_sum fun i _ => h1 _).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by
      have := dot_self_nonneg fun j => Q i j; positivity, ← Finset.mul_sum]
    refine le_of_eq ?_
    simp only [frobSq, dotProduct, sq]
  have hm : Measurable fun z : Fin d → ℝ => ENNReal.ofReal ((Q *ᵥ z) ⬝ᵥ (Q *ᵥ z)) := by
    unfold dotProduct mulVec dotProduct; fun_prop
  have h3 : gv d (qball Q (R / 4))ᶜ ≤ 1 / 2 := by
    have h4 := (mul_meas_ge_le_lintegral hm (ENNReal.ofReal (R / 4)) (μ := gv d)).trans h2
    have h5 : ENNReal.ofReal (R / 4) * gv d (qball Q (R / 4))ᶜ ≤ ENNReal.ofReal (R / 4) * (1 / 2) := by
      refine (mul_le_mul_right (measure_mono fun z hz => ?_) _).trans (h4.trans ?_)
      · exact ENNReal.ofReal_le_ofReal (not_le.1 (show ¬ (Q *ᵥ z) ⬝ᵥ (Q *ᵥ z) ≤ R / 4 from hz)).le
      · rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (ENNReal.mul_le_mul_iff_right (by simpa using by positivity) ENNReal.ofReal_ne_top).1 h5
  have h6 : (1 : ℝ≥0∞) ≤ gv d (qball Q (R / 4)) + gv d (qball Q (R / 4))ᶜ := by
    rw [← measure_univ (μ := gv d), ← Set.union_compl_self (qball Q (R / 4))]
    exact measure_union_le _ _
  have h7 := h6.trans (add_le_add_right h3 _)
  nth_rewrite 1 [(ENNReal.add_halves 1).symm] at h7
  exact (ENNReal.add_le_add_iff_right (by simp)).1 h7

end B301

#print axioms B301.bilinear_lower
