/-
The strictly triangular part of `XᵀX` has norm at most `20 d`.
-/
import Mathlib
import GaussianBasic
import GaussianMart

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Metric
open scoped Matrix.Norms.L2Operator ENNReal RealInnerProductSpace

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-! ### The strictly triangular part of `XᵀX` -/

lemma partialSum_eq (v : Fin d → ℝ) (x : Fin d → Fin d → ℝ) (a : Fin d) :
    partialSum v x a = mat x *ᵥ fun b => if b < a then v b else 0 := by
  ext i
  simp only [partialSum, Finset.sum_apply, mulVec, dotProduct, mat, of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [mul_comm]

lemma lowerPart_form (u v : Fin d → ℝ) (x : Fin d → Fin d → ℝ) :
    u ⬝ᵥ (lowerPart x *ᵥ v) = ∑ a, u a * (x a ⬝ᵥ partialSum v x a) := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [partialSum, dotProduct_sum]
  simp only [mulVec, dotProduct, lowerPart, of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp

lemma expo_ge (x : Fin d → Fin d → ℝ) (u v : Fin d → ℝ) (hu : u ⬝ᵥ u ≤ 1) (hv : v ⬝ᵥ v ≤ 1) :
    u ⬝ᵥ (lowerPart x *ᵥ v) - ‖mat x‖ ^ 2 / 2 ≤ expo 1 u v x := by
  have h1 : ∀ a, partialSum v x a ⬝ᵥ partialSum v x a ≤ ‖mat x‖ ^ 2 := by
    intro a
    rw [partialSum_eq]
    refine (dot_mulVec_le _ _).trans ?_
    have : (fun b => if b < a then v b else 0) ⬝ᵥ (fun b => if b < a then v b else 0) ≤ 1 := by
      refine le_trans (Finset.sum_le_sum fun b _ => ?_) hv
      by_cases h : b < a
      · simp [h]
      · simpa [h] using mul_self_nonneg (v b)
    nlinarith [sq_nonneg ‖mat x‖]
  have h2 : ∑ a, u a ^ 2 * (partialSum v x a ⬝ᵥ partialSum v x a) ≤ ‖mat x‖ ^ 2 := by
    calc _ ≤ ∑ a, u a ^ 2 * ‖mat x‖ ^ 2 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) (sq_nonneg _)
      _ = (u ⬝ᵥ u) * ‖mat x‖ ^ 2 := by rw [← Finset.sum_mul]; simp [dotProduct, sq]
      _ ≤ _ := by nlinarith [sq_nonneg ‖mat x‖]
  rw [expo, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← lowerPart_form]
  linarith

/-- **The strictly triangular part of `XᵀX` has norm at most `20 d`** on `‖X‖² ≤ 5d`, outside
probability `e^{-d}`. -/
theorem lowerPart_tail (d : ℕ) :
    colLaw d {x | ‖mat x‖ ^ 2 ≤ 5 * d ∧ 20 * (d : ℝ) < ‖lowerPart x‖}
      ≤ ENNReal.ofReal (Real.exp (-(d : ℝ))) := by
  set B := closedBall (0 : Eu d) 1
  set V := volume B
  have hV0 : V ≠ 0 := (measure_closedBall_pos _ _ one_pos).ne'
  have hV : V ≠ ∞ := measure_closedBall_lt_top.ne
  have hc : Continuous fun p : ((Fin d → Fin d → ℝ) × Eu d) × Eu d =>
      expo 1 p.1.2.ofLp p.2.ofLp p.1.1 :=
    (continuous_expo 1).comp (f := fun p : ((Fin d → Fin d → ℝ) × Eu d) × Eu d =>
      ((p.1.2.ofLp, p.2.ofLp), p.1.1)) (by fun_prop)
  have hm : Measurable fun p : ((Fin d → Fin d → ℝ) × Eu d) × Eu d =>
      ex (expo 1 p.1.2.ofLp p.2.ofLp p.1.1) := measurable_ex.comp hc.measurable
  have hm2 : Measurable fun p : (Fin d → Fin d → ℝ) × Eu d =>
      ∫⁻ v in B, ex (expo 1 p.2.ofLp v.ofLp p.1) := hm.lintegral_prod_right'
  have hup : ∫⁻ x, (∫⁻ u in B, ∫⁻ v in B, ex (expo 1 u.ofLp v.ofLp x)) ∂colLaw d
      ≤ ENNReal.ofReal 1 * (V * V) := by
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    have : ∀ u : Eu d, ∫⁻ x, (∫⁻ v in B, ex (expo 1 u.ofLp v.ofLp x)) ∂colLaw d = V := by
      intro u
      rw [lintegral_lintegral_swap]
      · simp only [lint_expo, setLIntegral_const, one_mul]; rfl
      · exact (hm.comp (f := fun p : (Fin d → Fin d → ℝ) × Eu d => ((p.1, u), p.2))
          (by fun_prop)).aemeasurable
    simp only [this, setLIntegral_const]
    simp [V]
  set k : ℝ := (1 / 2) ^ d
  have hk : 0 < k := by positivity
  have hlow : ∀ x ∈ {x : Fin d → Fin d → ℝ | ‖mat x‖ ^ 2 ≤ 5 * d ∧ 20 * (d : ℝ) < ‖lowerPart x‖},
      ENNReal.ofReal (Real.exp (5 / 2 * d) * (k * k)) * (V * V)
        ≤ ∫⁻ u in B, ∫⁻ v in B, ex (expo 1 u.ofLp v.ofLp x) := by
    rintro x ⟨hx1, hx2⟩
    obtain ⟨u₀, v₀, hu₀, hv₀, h0⟩ := exists_bilinear_witness _ (by positivity) hx2
    set L := lowerPart x
    have hB : ∀ u ∈ B, u.ofLp ⬝ᵥ u.ofLp ≤ 1 := fun u hu => by
      rw [← inner_dot, real_inner_self_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hu)
    have e1 : ∀ u v : Eu d, u.ofLp ⬝ᵥ (L *ᵥ v.ofLp) = ⟪WithLp.toLp 2 (Lᵀ *ᵥ u.ofLp), v⟫ := by
      intro u v
      rw [inner_dot, dotProduct_mulVec, ← mulVec_transpose]
    have e2 : ∀ u : Eu d, ⟪WithLp.toLp 2 (Lᵀ *ᵥ u.ofLp), v₀⟫ / 2
        = ⟪WithLp.toLp 2 ((1 / 2 : ℝ) • (L *ᵥ v₀.ofLp)), u⟫ := by
      intro u
      rw [← e1, inner_dot, smul_dotProduct, dotProduct_comm, smul_eq_mul]; ring
    calc ENNReal.ofReal (Real.exp (5 / 2 * d) * (k * k)) * (V * V)
        = ex (-(5 / 2 * d)) * (ex (5 * d) * (ENNReal.ofReal k * V) * (ENNReal.ofReal k * V)) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hk.le]
          have : ENNReal.ofReal (Real.exp (5 / 2 * d)) = ex (-(5 / 2 * d)) * ex (5 * d) := by
            rw [← ex_add, ex]; congr 2; ring
          rw [this]; ring
      _ ≤ ex (-(5 / 2 * d)) * (∫⁻ u in B,
            ex (⟪WithLp.toLp 2 (Lᵀ *ᵥ u.ofLp), v₀⟫ / 2) * (ENNReal.ofReal k * V)) := by
          rw [lintegral_mul_const _ (by simp_rw [e2]; fun_prop)]
          simp_rw [e2]
          gcongr
          refine le_trans ?_ (avg_linear _ u₀ hu₀.le)
          gcongr
          refine ex_mono ?_
          rw [← e2, ← e1]
          linarith
      _ ≤ ex (-(5 / 2 * d)) * (∫⁻ u in B, ∫⁻ v in B, ex (u.ofLp ⬝ᵥ (L *ᵥ v.ofLp))) := by
          gcongr with u
          simp_rw [e1]
          exact avg_linear _ v₀ hv₀.le
      _ = ∫⁻ u in B, ∫⁻ v in B, ex (-(5 / 2 * d)) * ex (u.ofLp ⬝ᵥ (L *ᵥ v.ofLp)) := by
          rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
          refine lintegral_congr fun u => ?_
          rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
      _ ≤ _ := by
          refine setLIntegral_mono_ae' measurableSet_closedBall (ae_of_all _ fun u hu => ?_)
          refine setLIntegral_mono_ae' measurableSet_closedBall (ae_of_all _ fun v hv => ?_)
          rw [← ex_add]
          refine ex_mono (le_trans ?_ (expo_ge x _ _ (hB u hu) (hB v hv)))
          linarith
  refine (markov_ball _ (hm2.lintegral_prod_right'.aemeasurable) (mul_ne_zero hV0 hV0)
    (ENNReal.mul_ne_top hV hV) (by positivity) hup hlow).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ (by positivity), ← mul_assoc, ← Real.exp_add]
  have h4 : (4 : ℝ) ≤ Real.exp 1.5 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have e : Real.exp (-(d : ℝ) + 5 / 2 * d) = Real.exp 1.5 ^ d := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e, ← mul_pow, ← mul_pow]
  exact one_le_pow₀ (by linarith)

end B301
