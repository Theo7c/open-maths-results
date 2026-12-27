/-
`‖X‖² ≤ 5d` for a square Gaussian matrix, outside probability `2 exp(-d/200)`.
-/
import Mathlib
import GaussianBasic

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Metric
open scoped Matrix.Norms.L2Operator ENNReal RealInnerProductSpace

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-! ### `‖X‖² ≤ 5d` -/

lemma sq_transpose_mulVec (x : Fin d → Fin d → ℝ) (u : Fin d → ℝ) :
    ((mat x)ᵀ *ᵥ u) ⬝ᵥ ((mat x)ᵀ *ᵥ u) = ∑ j, (x j ⬝ᵥ u) ^ 2 := by
  simp [dotProduct, mulVec, mat, sq]

lemma norm_transpose' (M : Mat) : ‖Mᵀ‖ = ‖M‖ := by
  simpa [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose M

lemma exp_num : (13.329 : ℝ) ≤ Real.exp 2.59 := by
  have h1 : (1.8039 : ℝ) ≤ Real.exp 0.59 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2 : (7.38905 : ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith
  have e : Real.exp 2.59 = Real.exp 2 * Real.exp 0.59 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

/-- The numerical inequality behind the constant `5`. -/
lemma rate_num : (√(1 - 2 * 0.36))⁻¹ / (Real.exp 1.3005 * 0.5186) ≤ Real.exp (-(1 / 200)) := by
  have hs : 0 < √(1 - 2 * 0.36 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : √(1 - 2 * 0.36 : ℝ) ^ 2 = 0.28 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [div_le_iff₀ (by positivity), inv_le_iff_one_le_mul₀ hs, ← mul_assoc, ← Real.exp_add]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, hs2, ← Real.exp_nat_mul]
  have : Real.exp 2.59 ≤ Real.exp ((2 : ℕ) * (-(1 / 200) + 1.3005)) :=
    Real.exp_le_exp.2 (by norm_num)
  nlinarith [exp_num]

/-- Lower bound for the ball average when some direction has `|Xᵀu₀|² ≥ s`. -/
lemma quadratic_lower (x : Fin d → Fin d → ℝ) (u₀ : Eu d) (hu₀ : ‖u₀‖ = 1) {θ t r ε s : ℝ}
    (hθ : 0 ≤ θ) (ht : 0 ≤ t) (hr : 0 < r) (hε : 0 < ε) (h1 : t ^ 2 + 2 * t * ε + r ^ 2 ≤ 1)
    (hd : 2 * r ^ 2 ≤ d * ε ^ 2) (hs : s ≤ ∑ j, (x j ⬝ᵥ u₀.ofLp) ^ 2) :
    ENNReal.ofReal (Real.exp (θ * (t ^ 2 * s)) * r ^ d / 2) * volume (closedBall (0 : Eu d) 1)
      ≤ ∫⁻ u in closedBall (0 : Eu d) 1, ex (θ * ∑ j, (x j ⬝ᵥ u.ofLp) ^ 2) := by
  have hslab := slab_volume u₀ hu₀ hr hε hd
  set S := closedBall (0 : Eu d) r ∩ {w | |⟪u₀, w⟫| ≤ ε}
  have hSm : MeasurableSet S :=
    measurableSet_closedBall.inter (measurableSet_le (by fun_prop) measurable_const)
  have h3 : ex (θ * (t ^ 2 * s)) * volume S
      ≤ ∫⁻ u in closedBall (0 : Eu d) 1, ex (θ * ∑ j, (x j ⬝ᵥ u.ofLp) ^ 2) := by
    refine avg_lower (fun u => θ * ∑ j, (x j ⬝ᵥ u.ofLp) ^ 2) (by unfold dotProduct; fun_prop)
      (t • u₀) hSm measurableSet_closedBall
      (fun w hw => ⟨by simpa using hw.1, by simpa using hw.2⟩) (fun w _ => ?_) fun w hw => ?_
    · have e : ∑ j, (x j ⬝ᵥ (t • u₀ + w).ofLp) ^ 2 + ∑ j, (x j ⬝ᵥ (t • u₀ - w).ofLp) ^ 2
          = 2 * (t ^ 2 * ∑ j, (x j ⬝ᵥ u₀.ofLp) ^ 2 + ∑ j, (x j ⬝ᵥ w.ofLp) ^ 2) := by
        simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, dotProduct_add,
          dotProduct_sub, dotProduct_smul, smul_eq_mul]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h5 : 0 ≤ ∑ j, (x j ⬝ᵥ w.ofLp) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h6 : t ^ 2 * s ≤ t ^ 2 * ∑ j, (x j ⬝ᵥ u₀.ofLp) ^ 2 :=
        mul_le_mul_of_nonneg_left hs (sq_nonneg t)
      rw [← mul_add, e]
      nlinarith [mul_le_mul_of_nonneg_left (h6.trans (le_add_of_nonneg_right h5)) hθ]
    · rw [mem_closedBall_zero_iff]
      have hw1 : ‖w‖ ≤ r := mem_closedBall_zero_iff.1 hw.1
      have hw2 : ⟪u₀, w⟫ ≤ ε := (abs_le.1 hw.2).2
      have e := norm_add_sq_real (t • u₀) w
      rw [norm_smul, hu₀, real_inner_smul_left, mul_one, Real.norm_of_nonneg ht] at e
      refine le_of_sq_le_sq ?_ zero_le_one
      have h7 := pow_le_pow_left₀ (norm_nonneg w) hw1 2
      have h8 := mul_le_mul_of_nonneg_left hw2 ht
      rw [e]; linarith
  refine le_trans ?_ h3
  rw [vol_ball _ hr.le] at hslab
  have h4 : ENNReal.ofReal (r ^ d / 2) * volume (closedBall (0 : Eu d) 1) ≤ volume S := by
    have e : ENNReal.ofReal (r ^ d) = 2 * ENNReal.ofReal (r ^ d / 2) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [e, mul_assoc] at hslab
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 hslab
  rw [mul_div_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  exact mul_le_mul_right h4 _

/-- **`‖X‖² ≤ 5d` with overwhelming probability**, by averaging `exp(0.36|Xᵀu|²)` over the unit
ball. No covering net, Gordon/Slepian comparison or concentration theorem is used. -/
theorem norm_tail (hd : 22000 ≤ d) :
    colLaw d {x | 5 * (d : ℝ) < ‖mat x‖ ^ 2} ≤ ENNReal.ofReal (2 * Real.exp (-(d / 200 : ℝ))) := by
  set B := closedBall (0 : Eu d) 1
  set V := volume B
  have hV0 : V ≠ 0 := (measure_closedBall_pos _ _ one_pos).ne'
  have hV : V ≠ ∞ := measure_closedBall_lt_top.ne
  let g : (Fin d → Fin d → ℝ) → Eu d → ℝ := fun x u => 0.36 * ∑ j, (x j ⬝ᵥ u.ofLp) ^ 2
  have hgc : Continuous fun p : (Fin d → Fin d → ℝ) × Eu d => g p.1 p.2 := by
    simp only [g, dotProduct]; fun_prop
  have hgm : Measurable (Function.uncurry fun x u => ex (g x u)) :=
    measurable_ex.comp hgc.measurable
  set q : ℝ := (√(1 - 2 * 0.36))⁻¹
  have hq : 0 ≤ q := by positivity
  have hup : ∫⁻ x, (∫⁻ u in B, ex (g x u)) ∂colLaw d ≤ ENNReal.ofReal (q ^ d) * V := by
    rw [lintegral_lintegral_swap hgm.aemeasurable]
    calc _ ≤ ∫⁻ _ in B, ENNReal.ofReal (q ^ d) := by
          refine setLIntegral_mono measurable_const fun u hu => ?_
          have hu1 : u.ofLp ⬝ᵥ u.ofLp ≤ 1 := by
            rw [← inner_dot, real_inner_self_eq_norm_sq]
            exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hu)
          simp only [g, Finset.mul_sum, ex_sum]
          rw [lint_pi_prod (gv d) (fun _ y => ex (0.36 * (y ⬝ᵥ u.ofLp) ^ 2))
            fun _ => by unfold dotProduct; fun_prop, ENNReal.ofReal_pow hq]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          gcongr
          exact lint_sq_dot (by norm_num) (by norm_num) _ hu1
      _ = _ := by rw [setLIntegral_const]
  have hd0 : (22000 : ℝ) ≤ d := by exact_mod_cast hd
  have hlow : ∀ x ∈ {x : Fin d → Fin d → ℝ | 5 * (d : ℝ) < ‖mat x‖ ^ 2},
      ENNReal.ofReal (Real.exp (1.3005 * d) * 0.5186 ^ d / 2) * V ≤ ∫⁻ u in B, ex (g x u) := by
    intro x hx
    have hx0 : 5 * (d : ℝ) < ‖mat x‖ ^ 2 := hx
    have hx1 : √(5 * d) < ‖(mat x)ᵀ‖ := by
      rw [norm_transpose', ← Real.sqrt_sq (norm_nonneg (mat x))]
      exact Real.sqrt_lt_sqrt (by positivity) hx0
    obtain ⟨u₀, hu₀, h1⟩ := exists_witness _ (Real.sqrt_nonneg _) hx1
    have h2 : 5 * (d : ℝ) ≤ ∑ j, (x j ⬝ᵥ u₀.ofLp) ^ 2 := by
      rw [← sq_transpose_mulVec, dot_eq_norm, ← Real.sq_sqrt (by positivity : 0 ≤ 5 * (d : ℝ))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1.le 2
    have h3 := quadratic_lower x u₀ hu₀ (θ := 0.36) (t := 0.85) (r := 0.5186) (ε := 0.005)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by nlinarith) h2
    have e : (1.3005 : ℝ) * d = 0.36 * (0.85 ^ 2 * (5 * d)) := by ring
    rw [e]
    exact h3
  refine (markov_ball _ (hgm.lintegral_prod_right'.aemeasurable) hV0 hV (by positivity) hup
    hlow).trans (ENNReal.ofReal_le_ofReal ?_)
  have e : q ^ d / (Real.exp (1.3005 * d) * 0.5186 ^ d / 2)
      = 2 * (q / (Real.exp 1.3005 * 0.5186)) ^ d := by
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_comm (d : ℝ)]
    field_simp
  have e2 : Real.exp (-(d / 200 : ℝ)) = Real.exp (-(1 / 200)) ^ d := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e, e2]
  gcongr
  exact rate_num

end B301
