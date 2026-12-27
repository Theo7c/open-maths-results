/-
The random path used for (E3).  `F(W,u,v) = uᵀ (σ ∘ W) v` with `σ` the sign pattern of `S`
(zero on the at most three middle coordinates) changes sign when the coordinates are reversed.
`rotP θ = 1 + sin θ J - (1 - cos θ) Q` joins `1` to that reversal; `J` is built from an
orthogonal matrix `O`, and the derivative of `F` along the path is linear in `J`.
-/
import Mathlib
import Orth

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d n : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-! ### Jensen along a path -/

lemma path_jensen {f f' : ℝ → ℝ} (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hc : Continuous f') (l : ℝ) :
    ex (l * (f 0 - f Real.pi) / 2) * ENNReal.ofReal Real.pi
      ≤ ∫⁻ θ in Set.Icc 0 Real.pi, ex (-(l * Real.pi / 2) * f' θ) := by
  set m := l * (f 0 - f Real.pi) / 2 with hm
  set y : ℝ → ℝ := fun θ => -(l * Real.pi / 2) * f' θ with hy
  have hyc : Continuous y := continuous_const.mul hc
  have hint : ∫ θ in (0 : ℝ)..Real.pi, f' θ = f Real.pi - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hf θ) (hc.intervalIntegrable _ _)
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, Real.exp m * (1 + (y θ - m)) = Real.pi * Real.exp m := by
    have e : ∀ θ, Real.exp m * (1 + (y θ - m))
        = Real.exp m * (1 - m) + (Real.exp m * -(l * Real.pi / 2)) * f' θ := by
      intro θ; simp only [hy]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((show Continuous fun θ => Real.exp m * -(l * Real.pi / 2) * f' θ from
        continuous_const.mul hc).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul (Real.exp m * -(l * Real.pi / 2)) f', hint]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hm]
    ring
  have h2 : Real.pi * Real.exp m ≤ ∫ θ in (0 : ℝ)..Real.pi, Real.exp (y θ) := by
    rw [← h1]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => ?_
    have := Real.add_one_le_exp (y θ - m)
    calc _ ≤ Real.exp m * Real.exp (y θ - m) := by gcongr; linarith
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc] at h2
  rw [ex, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
  exact ofReal_integral_eq_lintegral_ofReal
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)

/-! ### The path of rotations -/

/-- `1 + sin θ J - (1 - cos θ) Q`. -/
noncomputable def rotP (J Q : Mat) (θ : ℝ) : Mat :=
  1 + Real.sin θ • J - (1 - Real.cos θ) • Q

/-- `J` is a skew complex structure on the range of the projection `Q`. -/
structure CStr (J Q : Mat) : Prop where
  skewJ : Jᵀ = -J
  symQ : Qᵀ = Q
  JJ : J * J = -Q
  JQ : J * Q = J
  QJ : Q * J = J

lemma CStr.QQ {J Q : Mat} (h : CStr J Q) : Q * Q = Q := by
  have := congrArg (fun M => -(J * M)) h.JQ
  simp only [← Matrix.mul_assoc, h.JJ, Matrix.neg_mul, neg_neg] at this
  exact this

lemma rotP_zero (J Q : Mat) : rotP J Q 0 = 1 := by simp [rotP]

lemma rotP_pi (J Q : Mat) : rotP J Q Real.pi = 1 - (2 : ℝ) • Q := by
  simp only [rotP, Real.sin_pi, Real.cos_pi]; norm_num

lemma rotP_orth {J Q : Mat} (h : CStr J Q) (θ : ℝ) : rotP J Q θ * (rotP J Q θ)ᵀ = 1 := by
  have hs := Real.sin_sq_add_cos_sq θ
  simp only [rotP, transpose_add, transpose_sub, transpose_smul, transpose_one, h.skewJ, h.symQ]
  set s := Real.sin θ
  set c := Real.cos θ
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, h.JJ, h.JQ, h.QJ, h.QQ,
    smul_neg]
  have e : s • s • Q = (1 - c * c) • Q := by rw [smul_smul]; congr 1; nlinarith
  simp only [smul_add, smul_sub, smul_neg, e]
  module

lemma J_mul_rotP {J Q : Mat} (h : CStr J Q) (θ : ℝ) :
    J * rotP J Q θ = Real.cos θ • J - Real.sin θ • Q := by
  simp only [rotP, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h.JJ, h.JQ]
  module

lemma hasDerivAt_rotP {J Q : Mat} (h : CStr J Q) (θ : ℝ) (i j : Fin d) :
    HasDerivAt (fun θ => rotP J Q θ i j) ((J * rotP J Q θ) i j) θ := by
  rw [J_mul_rotP h]
  simp only [rotP, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 := ((Real.hasDerivAt_sin θ).mul_const (J i j)).const_add ((1 : Mat) i j)
  have h2 := ((Real.hasDerivAt_cos θ).const_sub 1).mul_const (Q i j)
  convert h1.sub h2 using 1
  ring

/-! ### The form and its derivative -/

/-- `uᵀ (σ ∘ W) v`. -/
def sForm (σ W : Mat) (u v : Fin d → ℝ) : ℝ := u ⬝ᵥ (σ ⊙ W) *ᵥ v

/-- Gradient of `sForm` along rotations. -/
def grad (σ W : Mat) (u v : Fin d → ℝ) : Mat :=
  vecMulVec ((σ ⊙ W) *ᵥ v) u + vecMulVec ((σ ⊙ W)ᵀ *ᵥ u) v
    + (σ ⊙ vecMulVec u v) * Wᵀ - Wᵀ * (σ ⊙ vecMulVec u v)

lemma sForm_eq (σ W : Mat) (u v : Fin d → ℝ) :
    sForm σ W u v = ∑ a, ∑ b, u a * (σ a b * W a b) * v b := by
  simp only [sForm, dotProduct, mulVec, hadamard_apply, Finset.mul_sum, mul_assoc]

lemma ip_vecMulVec (a b : Fin d → ℝ) (J : Mat) : ip (vecMulVec a b) J = a ⬝ᵥ J *ᵥ b := by
  simp only [ip, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma ip_add (a b J : Mat) : ip (a + b) J = ip a J + ip b J := by
  simp only [ip, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma ip_sub (a b J : Mat) : ip (a - b) J = ip a J - ip b J := by
  simp only [ip, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma ip_grad (σ W J : Mat) (u v : Fin d → ℝ) :
    ip (grad σ W u v) J = sForm σ W (J *ᵥ u) v + sForm σ (J * W - W * J) u v
      + sForm σ W u (J *ᵥ v) := by
  have h1 : ip ((σ ⊙ vecMulVec u v) * Wᵀ) J = ip (σ ⊙ vecMulVec u v) (J * W) := by
    have := ip_mul (σ ⊙ vecMulVec u v) 1 J W
    simpa using this.symm
  have h2 : ip (Wᵀ * (σ ⊙ vecMulVec u v)) J = ip (σ ⊙ vecMulVec u v) (W * J) := by
    have := ip_mul (σ ⊙ vecMulVec u v) W J 1
    simpa using this.symm
  have h3 : ∀ K : Mat, ip (σ ⊙ vecMulVec u v) K = sForm σ K u v := by
    intro K
    rw [sForm_eq]
    simp only [ip, hadamard_apply, vecMulVec_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h4 : sForm σ (J * W - W * J) u v = sForm σ (J * W) u v - sForm σ (W * J) u v := by
    simp only [sForm_eq, Matrix.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h5 : ((σ ⊙ W)ᵀ *ᵥ u) ⬝ᵥ J *ᵥ v = sForm σ W u (J *ᵥ v) := by
    rw [sForm, dot_mulVec_transpose (σ ⊙ W)]
  rw [grad, ip_sub, ip_add, ip_add, ip_vecMulVec, ip_vecMulVec, h1, h2, h3, h3, h4, h5,
    dotProduct_comm]
  simp only [sForm]; ring

/-- The point of the path at `θ`. -/
noncomputable def pathF (σ W : Mat) (u v : Fin d → ℝ) (J Q : Mat) (θ : ℝ) : ℝ :=
  sForm σ (rotP J Q θ * W * (rotP J Q θ)ᵀ) (rotP J Q θ *ᵥ u) (rotP J Q θ *ᵥ v)

noncomputable def pathG (σ W : Mat) (u v : Fin d → ℝ) (J Q : Mat) (θ : ℝ) : ℝ :=
  ip (grad σ (rotP J Q θ * W * (rotP J Q θ)ᵀ) (rotP J Q θ *ᵥ u) (rotP J Q θ *ᵥ v)) J

lemma hasDerivAt_pathF (σ W : Mat) (u v : Fin d → ℝ) {J Q : Mat} (h : CStr J Q) (θ : ℝ) :
    HasDerivAt (pathF σ W u v J Q) (pathG σ W u v J Q θ) θ := by
  set V := rotP J Q θ with hV
  have hvec : ∀ (w : Fin d → ℝ) (a : Fin d), HasDerivAt (fun θ => (rotP J Q θ *ᵥ w) a)
      ((J *ᵥ (V *ᵥ w)) a) θ := by
    intro w a
    rw [mulVec_mulVec]
    simp only [mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_rotP h θ a j).mul_const _
  have hmat : ∀ a b : Fin d, HasDerivAt (fun θ => (rotP J Q θ * W * (rotP J Q θ)ᵀ) a b)
      ((J * (V * W * Vᵀ) - V * W * Vᵀ * J) a b) θ := by
    intro a b
    have e : J * (V * W * Vᵀ) - V * W * Vᵀ * J = J * V * W * Vᵀ + V * W * (J * V)ᵀ := by
      rw [transpose_mul, h.skewJ]
      simp only [Matrix.mul_assoc, Matrix.mul_neg]; abel
    rw [e]
    simp only [Matrix.add_apply, mul_apply (M := _ * W), mul_apply (N := W), transpose_apply]
    rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun j _ => (HasDerivAt.fun_sum fun i _ =>
      (hasDerivAt_rotP h θ a i).mul_const (W i j)).mul (hasDerivAt_rotP h θ b j)
  have h1 : HasDerivAt (fun θ => ∑ a, ∑ b, (rotP J Q θ *ᵥ u) a
        * (σ a b * (rotP J Q θ * W * (rotP J Q θ)ᵀ) a b) * (rotP J Q θ *ᵥ v) b)
      (∑ a, ∑ b, (((J *ᵥ (V *ᵥ u)) a * (σ a b * (V * W * Vᵀ) a b)
        + (V *ᵥ u) a * (σ a b * (J * (V * W * Vᵀ) - V * W * Vᵀ * J) a b)) * (V *ᵥ v) b
        + (V *ᵥ u) a * (σ a b * (V * W * Vᵀ) a b) * (J *ᵥ (V *ᵥ v)) b)) θ :=
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      ((hvec u a).mul ((hmat a b).const_mul _)).mul (hvec v b)
  have e1 : pathF σ W u v J Q = fun θ => ∑ a, ∑ b, (rotP J Q θ *ᵥ u) a
        * (σ a b * (rotP J Q θ * W * (rotP J Q θ)ᵀ) a b) * (rotP J Q θ *ᵥ v) b := by
    funext θ; rw [pathF, sForm_eq]
  rw [e1]
  convert h1 using 1
  rw [pathG, ip_grad, sForm_eq, sForm_eq, sForm_eq]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Reversal of coordinates by an involution under which `σ` is odd. -/
lemma sForm_odd (σ W : Mat) (u v : Fin d → ℝ) (ρ : Equiv.Perm (Fin d))
    (hσ : ∀ a b, σ (ρ a) (ρ b) = -σ a b) (V : Mat) (hV : ∀ a b, V a b = if b = ρ a then 1 else 0) :
    sForm σ (V * W * Vᵀ) (V *ᵥ u) (V *ᵥ v) = -sForm σ W u v := by
  have h1 : ∀ (w : Fin d → ℝ) a, (V *ᵥ w) a = w (ρ a) := by
    intro w a; simp [mulVec, dotProduct, hV]
  have h2 : ∀ a b, (V * W * Vᵀ) a b = W (ρ a) (ρ b) := by
    intro a b; simp [mul_apply, hV]
  rw [sForm_eq, sForm_eq]
  simp only [h1, h2]
  rw [← Equiv.sum_comp ρ fun a => ∑ b, u a * (σ a b * W a b) * v b, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp ρ fun b => u (ρ a) * (σ (ρ a) b * W (ρ a) b) * v b,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hσ]; ring

/-! ### Size of the gradient -/

lemma frobSq_vecMulVec (a b : Fin d → ℝ) : frobSq (vecMulVec a b) = (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  simp only [frobSq, vecMulVec_apply, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma frobSq_grad_le (σ W : Mat) (hσ : ∀ a b, |σ a b| ≤ 1) (u v : Fin d → ℝ) :
    frobSq (grad σ W u v) ≤ 8 * (‖σ ⊙ W‖ ^ 2 + ‖W‖ ^ 2) * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := by
  set M := σ ⊙ vecMulVec u v with hM
  have hu := dot_self_nonneg u
  have hv := dot_self_nonneg v
  have h4 : ∀ A B C D : Mat, frobSq (A + B + C - D)
      ≤ 4 * (frobSq A + frobSq B + frobSq C + frobSq D) := by
    intro A B C D
    simp only [frobSq, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.add_apply, Matrix.sub_apply]
    nlinarith [sq_nonneg (A i j - B i j), sq_nonneg (A i j - C i j), sq_nonneg (A i j + D i j),
      sq_nonneg (B i j - C i j), sq_nonneg (B i j + D i j), sq_nonneg (C i j + D i j)]
  have hMf : frobSq M ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    rw [← frobSq_vecMulVec]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [hM, hadamard_apply, mul_pow]
    have : σ i j ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hσ i j)
    exact mul_le_of_le_one_left (sq_nonneg _) this
  have a1 : frobSq (vecMulVec ((σ ⊙ W) *ᵥ v) u) ≤ ‖σ ⊙ W‖ ^ 2 * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := by
    rw [frobSq_vecMulVec]
    nlinarith [mul_le_mul_of_nonneg_right (dot_mulVec_le (σ ⊙ W) v) hu]
  have a2 : frobSq (vecMulVec ((σ ⊙ W)ᵀ *ᵥ u) v) ≤ ‖σ ⊙ W‖ ^ 2 * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := by
    rw [frobSq_vecMulVec]
    have := dot_mulVec_le (σ ⊙ W)ᵀ u
    rw [norm_transpose'] at this
    nlinarith [mul_le_mul_of_nonneg_right this hv]
  have a3 : frobSq (M * Wᵀ) ≤ ‖W‖ ^ 2 * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := by
    have := frobSq_mul_le' M Wᵀ
    rw [norm_transpose'] at this
    nlinarith [mul_le_mul_of_nonneg_right hMf (sq_nonneg ‖W‖)]
  have a4 : frobSq (Wᵀ * M) ≤ ‖W‖ ^ 2 * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := by
    have := frobSq_mul_le Wᵀ M
    rw [norm_transpose'] at this
    nlinarith [mul_le_mul_of_nonneg_right hMf (sq_nonneg ‖W‖)]
  refine (h4 _ _ _ _).trans ?_
  linarith

end B301
