/-
**(M4)** Fixed powers: `E tr A^s / d → α_s` and `E ‖A^s‖_F² / d → β_s` with `α_s > β_s` for every
`s ≥ 2`, where `A` is the product of the random projections.
-/
import Mathlib
import Limits
import StrictGap
import GaussianE1

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

lemma res_split {A : Mat} (hA : ‖A‖ ≤ 1) {x : ℝ} (hx : |x| ≤ 1 / 8) (n : ℕ) :
    res x A = ∑ m ∈ Finset.range n, x ^ m • A ^ m + x ^ n • (res x A * A ^ n) := by
  obtain ⟨-, h, -, -⟩ := res_facts hA hx
  have h1 : res x A = 1 + x • (res x A * A) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, sub_eq_iff_eq_add] at h
    exact h
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : x ^ n • (res x A * A ^ n) = x ^ n • A ^ n + x ^ (n + 1) • (res x A * A ^ (n + 1)) := by
      nth_rewrite 1 [h1]
      rw [Matrix.add_mul, Matrix.one_mul, smul_add, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
        ← pow_succ', ← pow_succ]
    rw [Finset.sum_range_succ, add_assoc, ← h2]
    exact ih

lemma norm_pow_le_one {A : Mat} (hA : ‖A‖ ≤ 1) (n : ℕ) : ‖A ^ n‖ ≤ 1 := by
  induction n with
  | zero => simpa using norm_one_mat_le
  | succ n ih =>
    rw [pow_succ]
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul ih hA (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

section Series
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

lemma int_ntr {M : α → Mat} (h : EM M) {K : ℝ} (hK : ∀ a, ‖M a‖ ≤ K) :
    Integrable (fun a => ntr (M a)) μ ∧ |∫ a, ntr (M a) ∂μ| ≤ K := by
  have hb : ∀ a, ‖ntr (M a)‖ ≤ K := fun a => (abs_ntr_le _).trans (hK a)
  refine ⟨Integrable.of_bound (m_ntr h).aestronglyMeasurable K (ae_of_all _ hb), ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)
  simpa using this

/-- The averaged resolvent trace is the power series of the averaged traces. -/
lemma series_eq {A N : α → Mat} (hA : EM A) (hN : EM N) (hA1 : ∀ a, ‖A a‖ ≤ 1) {K : ℝ}
    (hN1 : ∀ a, ‖N a‖ ≤ K) (hK : 0 ≤ K) {x : ℝ} (hx : |x| ≤ 1 / 8) :
    ∑' m, (∫ a, ntr (A a ^ m * N a) ∂μ) * x ^ m = ∫ a, ntr (res x (A a) * N a) ∂μ := by
  have b1 : ∀ m a, ‖A a ^ m * N a‖ ≤ K := fun m a => by
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ 1 * K := mul_le_mul (norm_pow_le_one (hA1 a) m) (hN1 a) (norm_nonneg _) zero_le_one
      _ = K := one_mul K
  have b2 : ∀ m a, ‖res x (A a) * A a ^ m * N a‖ ≤ 8 / 7 * K := fun m a => by
    rw [Matrix.mul_assoc]
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul (res_facts (hA1 a) hx).2.2.1 (b1 m a) (norm_nonneg _) (by norm_num)
  have i1 := fun m => int_ntr μ ((em_pow hA m).mul hN) (b1 m)
  have i2 := fun m => int_ntr μ (((em_res hA x).mul (em_pow hA m)).mul hN) (b2 m)
  have hsum : Summable fun m => (∫ a, ntr (A a ^ m * N a) ∂μ) * x ^ m := by
    refine Summable.of_norm_bounded (g := fun m => K * (1 / 8 : ℝ) ^ m)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    gcongr
    exact (i1 m).2
  have hpart : ∀ n, ∑ m ∈ Finset.range n, (∫ a, ntr (A a ^ m * N a) ∂μ) * x ^ m
      = ∫ a, ntr (res x (A a) * N a) ∂μ - x ^ n * ∫ a, ntr (res x (A a) * A a ^ n * N a) ∂μ := by
    intro n
    have e : ∀ a, ntr (res x (A a) * N a)
        = ∑ m ∈ Finset.range n, x ^ m * ntr (A a ^ m * N a)
          + x ^ n * ntr (res x (A a) * A a ^ n * N a) := by
      intro a
      conv_lhs => rw [res_split (hA1 a) hx n]
      rw [Matrix.add_mul, ntr_add, Finset.sum_mul, Matrix.smul_mul, ntr_smul]
      congr 1
      simp only [ntr, trace_sum, Finset.sum_div, Matrix.smul_mul, trace_smul, smul_eq_mul,
        mul_div_assoc]
    have j1 : Integrable (fun a => ∑ m ∈ Finset.range n, x ^ m * ntr (A a ^ m * N a)) μ :=
      integrable_finsetSum _ fun m _ => (i1 m).1.const_mul _
    simp only [e]
    rw [integral_add j1 ((i2 n).1.const_mul _), integral_const_mul,
      integral_finsetSum _ fun m _ => (i1 m).1.const_mul _]
    rw [mul_comm (x ^ n), add_sub_cancel_right]
    exact Finset.sum_congr rfl fun m _ => by rw [integral_const_mul, mul_comm]
  have t0 : Tendsto (fun n => x ^ n * ∫ a, ntr (res x (A a) * A a ^ n * N a) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (1 / 8 : ℝ) ^ n * (8 / 7 * K)) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_pow]
      gcongr
      exact (i2 n).2
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num)
        (by norm_num)).mul_const (8 / 7 * K)
  refine tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ?_
  simp only [hpart]
  simpa using tendsto_const_nhds.sub t0

end Series

lemma ntr_pow_tendsto (s : ℕ) :
    Tendsto (fun d : ℕ => ∫ z, ntr (pp z d ^ s) ∂colLaw d) atTop (𝓝 (limA s)) := by
  refine coeff_limit (a := fun d m => ∫ z, ntr (pp z d ^ m) ∂colLaw d) (fun d m =>
    (int_ntr (colLaw d) (em_pow (em_pp d) m) fun z => norm_pow_le_one (norm_pp_le z d) m).2)
    (fun p hp => (avg_res_tendsto hp).congr fun d => ?_) s
  have := series_eq (colLaw d) (em_pp d) (em_const 1) (fun z => norm_pp_le z d)
    (fun _ => norm_one_mat_le) zero_le_one (abs_xp_le hp)
  simp only [Matrix.mul_one] at this
  exact this.symm

lemma ntr_sq_tendsto (s : ℕ) :
    Tendsto (fun d : ℕ => ∫ z, ntr (pp z d ^ s * (pp z d)ᵀ ^ s) ∂colLaw d) atTop (𝓝 (limB s)) := by
  have hT : ∀ (d : ℕ) (z : Fin d → Fin d → ℝ), ‖(pp z d)ᵀ‖ ≤ 1 := fun d z => by
    rw [norm_transpose']; exact norm_pp_le z d
  refine coeff_limit2 (b := fun d m k => ∫ z, ntr (pp z d ^ m * (pp z d)ᵀ ^ k) ∂colLaw d)
    (fun d m k => ?_) (fun p q hp hq => (avg_res2_tendsto hp hq).congr fun d => ?_) s
  · refine (int_ntr (colLaw d) ((em_pow (em_pp d) m).mul (em_pow (em_pp d).tr k)) fun z => ?_).2
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (norm_pow_le_one (norm_pp_le z d) m)
          (norm_pow_le_one (hT d z) k) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have h1 := series_eq (colLaw d) (em_pp d) (em_res (em_pp d).tr (xp q)) (fun z => norm_pp_le z d)
      (fun z => (res_facts (hT d z) (abs_xp_le hq)).2.2.1) (by norm_num) (abs_xp_le hp)
    rw [← h1]
    refine tsum_congr fun m => ?_
    congr 1
    have h2 := series_eq (colLaw d) (em_pp d).tr (em_pow (em_pp d) m) (hT d)
      (fun z => norm_pow_le_one (norm_pp_le z d) m) zero_le_one (abs_xp_le hq)
    simp only [ntr_mul_comm (_ ^ _) (pp _ d ^ m)] at h2
    rw [h2]
    exact integral_congr_ae (ae_of_all _ fun z => ntr_mul_comm _ _)

section RandomMatrix
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Averages of functions of a Gaussian matrix may be computed with the column law. -/
lemma gaussian_integral {X : Ω → Mat} (hX : IsGaussianMatrix X P) (F : Mat → ℝ)
    (hF : Measurable fun z : Fin d → Fin d → ℝ => F (mat z)) :
    ∫ ω, F (X ω) ∂P = ∫ z, F (mat z) ∂colLaw d := by
  obtain ⟨h1, h2⟩ := map_columns hX
  rw [← h2, integral_map h1 (by rw [h2]; exact hF.aestronglyMeasurable)]
  rfl

end RandomMatrix

/-- **(M4)** For every fixed `s`, `E tr A^s / d → α_s` and `E ‖A^s‖_F² / d → β_s`. -/
theorem gaussian_power_limits {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {X : ∀ d, Ω d → Matrix (Fin d) (Fin d) ℝ} (hX : ∀ d, IsGaussianMatrix (X d) (P d)) (s : ℕ) :
    Tendsto (fun d : ℕ => (∫ ω, (projProduct (X d ω) ^ s).trace ∂P d) / d) atTop (𝓝 (limA s)) ∧
    Tendsto (fun d : ℕ => (∫ ω, frobSq (projProduct (X d ω) ^ s) ∂P d) / d) atTop
      (𝓝 (limB s)) := by
  have hd : ∀ (d : ℕ) (f : (Fin d → Fin d → ℝ) → ℝ),
      ∫ z, f z / d ∂colLaw d = (∫ z, f z ∂colLaw d) / d := fun d f => integral_div _ _
  constructor
  · refine (ntr_pow_tendsto s).congr fun d => ?_
    rw [gaussian_integral (hX d) (fun M => (projProduct M ^ s).trace) ?_]
    · simp only [ntr, pp_eq, hd]
    · simp only [← pp_eq, trace, diag_apply]
      exact Finset.measurable_fun_sum _ fun i _ => em_pow (em_pp d) s i i
  · refine (ntr_sq_tendsto s).congr fun d => ?_
    rw [gaussian_integral (hX d) (fun M => frobSq (projProduct M ^ s)) ?_]
    · simp only [ntr, pp_eq, hd, frobSq_eq_trace, transpose_pow]
      simp only [trace_mul_comm ((projProduct _)ᵀ ^ s)]
    · simp only [← pp_eq, frobSq]
      exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
        (em_pow (em_pp d) s i j).pow_const 2

/-- The averaged margin has a positive limit for every fixed `s ≥ 2`. -/
theorem margin_tendsto (s : ℕ) :
    Tendsto (fun d : ℕ => ∫ z, (ntr (pp z d ^ s) - ntr (pp z d ^ s * (pp z d)ᵀ ^ s)) ∂colLaw d)
      atTop (𝓝 (limA s - limB s)) := by
  refine ((ntr_pow_tendsto s).sub (ntr_sq_tendsto s)).congr fun d => ?_
  refine (integral_sub (int_ntr (colLaw d) (em_pow (em_pp d) s)
    fun z => norm_pow_le_one (norm_pp_le z d) s).1 (int_ntr (colLaw d) (K := 1)
      ((em_pow (em_pp d) s).mul (em_pow (em_pp d).tr s)) fun z => ?_).1).symm
  refine (norm_mul_le _ _).trans ?_
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (norm_pow_le_one (norm_pp_le z d) s)
        (norm_pow_le_one (by rw [norm_transpose']; exact norm_pp_le z d) s) (norm_nonneg _)
        zero_le_one
    _ = 1 := one_mul 1

end B301

#print axioms B301.gaussian_power_limits
#print axioms B301.margin_tendsto
#print axioms B301.limB_lt_limA
