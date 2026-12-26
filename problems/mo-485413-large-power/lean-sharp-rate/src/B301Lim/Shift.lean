/- F2, step 2. The substitution `b = (x, x + μ₁, x + μ₂, …)` in the integral of `kapW (-1/2)`. The
factor `μ₂ - μ₁` is gone from the density, so the weight becomes `wishW 2 μ · ∏ (μ_j + x)^{-1/2}`. -/
import B301Sharp.Gap

open MeasureTheory Set Matrix
open scoped ENNReal BigOperators

namespace B301Lim

open B301Sharp

variable {m : ℕ}

/-- `(x, x + μ₁, x + μ₂, …)`. -/
def sh (x : ℝ) (μ : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.cons x fun j => μ j + x

lemma sh_zero (x : ℝ) (μ : Fin m → ℝ) : sh x μ 0 = x := Fin.cons_zero _ _

lemma sh_succ (x : ℝ) (μ : Fin m → ℝ) (j : Fin m) : sh x μ j.succ = μ j + x := Fin.cons_succ _ _ _

lemma sh_mem {x : ℝ} {μ : Fin m → ℝ} : sh x μ ∈ ordPos (m + 1) ↔ 0 < x ∧ μ ∈ ordPos m := by
  constructor
  · intro h
    have h0 : 0 < sh x μ 0 := h.2 0
    rw [sh_zero] at h0
    refine ⟨h0, fun i j hij => ?_, fun j => ?_⟩
    · have h1 : sh x μ i.succ < sh x μ j.succ := h.1 (Fin.succ_lt_succ_iff.2 hij)
      rw [sh_succ, sh_succ] at h1
      linarith
    · have h1 : sh x μ 0 < sh x μ j.succ := h.1 (Fin.succ_pos j)
      rw [sh_zero, sh_succ] at h1
      linarith
  · rintro ⟨hx, hμ⟩
    constructor
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ j with hj | ⟨j, hj⟩
      · rw [hj] at hij
        exact absurd hij (Fin.not_lt_zero _)
      · rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i, hi⟩
        · rw [hi, hj, sh_zero, sh_succ]
          linarith [hμ.2 j]
        · rw [hi, hj] at hij
          rw [hi, hj, sh_succ, sh_succ]
          linarith [hμ.1 (Fin.succ_lt_succ_iff.1 hij)]
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i, hi⟩
      · rw [hi, sh_zero]
        exact hx
      · rw [hi, sh_succ]
        linarith [hμ.2 i]

lemma lint_shift {F : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ b, F b = ∫⁻ x : ℝ, ∫⁻ μ : Fin m → ℝ, F (sh x μ) := by
  have hm : Measurable (Function.uncurry fun (c : Fin m → ℝ) (t : ℝ) =>
      F (Fin.cons t c : Fin (m + 1) → ℝ)) := hF.comp (measurable_consP.comp measurable_swap)
  refine (lintegral_cons_symm hF).trans ((lintegral_lintegral_swap hm.aemeasurable).trans ?_)
  refine lintegral_congr fun x => ?_
  exact (lintegral_add_right_eq_self (μ := (volume : Measure (Fin m → ℝ)))
    (fun c => F (Fin.cons x c : Fin (m + 1) → ℝ)) fun _ => x).symm

lemma rpow_mhalf {y : ℝ} (hy : 0 ≤ y) : y ^ (-1 / 2 : ℝ) = (√y)⁻¹ := by
  have h : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
  rw [h, Real.rpow_neg hy, Real.sqrt_eq_rpow]

lemma sqrt_prod {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) : √(∏ i, f i) = ∏ i, √(f i) := by
  have h : ∏ i, f i = (∏ i, √(f i)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => (Real.sq_sqrt (hf i)).symm
  rw [h, Real.sqrt_sq (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)]

/-- `kapW` after the substitution. -/
lemma kapW_sh {x : ℝ} (hx : 0 < x) {μ : Fin m → ℝ} (hμ : μ ∈ ordPos m) :
    kapW (-1 / 2) (sh x μ) = x / 2 * Real.exp (-(((m : ℝ) + 2) * x / 2)) *
      (wishW 2 μ * ∏ j, (√(μ j + x))⁻¹) := by
  have hpos : ∀ j, 0 < μ j + x := fun j => by linarith [hμ.2 j]
  have hA : 0 < ∏ j, μ j := Finset.prod_pos fun j _ => hμ.2 j
  have hQ : 0 < ∏ j, (μ j + x) := Finset.prod_pos fun j _ => hpos j
  have h1 : ∏ i, sh x μ i = x * ∏ j, (μ j + x) := by
    rw [Fin.prod_univ_succ]
    simp only [sh_zero, sh_succ]
  have h2 : ∑ i, sh x μ i = x + (∑ j, μ j + m * x) := by
    rw [Fin.sum_univ_succ]
    simp only [sh_zero, sh_succ]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ∏ j : Fin m, (sh x μ j.succ - x) = ∏ j, μ j :=
    Finset.prod_congr rfl fun j _ => by rw [sh_succ, add_sub_cancel_right]
  have h4 : |(vandermonde (sh x μ)).det| = (∏ j, μ j) * |(vandermonde μ).det| := by
    have h5 : (vandermonde (sh x μ)).det =
        (∏ j, (μ j + x - x)) * (vandermonde fun j => μ j + x).det :=
      det_vand_cons x fun j => μ j + x
    have h6 : ∏ j, (μ j + x - x) = ∏ j, μ j :=
      Finset.prod_congr rfl fun j _ => add_sub_cancel_right _ _
    rw [h5, h6, det_vandermonde_add, abs_mul, abs_of_pos hA]
  have h7 : (√(∏ j, (μ j + x)))⁻¹ = ∏ j, (√(μ j + x))⁻¹ := by
    rw [sqrt_prod fun j => (hpos j).le, Finset.prod_inv_distrib]
  have he : Real.exp (-x / 2) * Real.exp (-(x + (∑ j, μ j + m * x)) / 2) =
      Real.exp (-(((m : ℝ) + 2) * x / 2)) * Real.exp (-(∑ j, μ j) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine congrArg Real.exp ?_
    ring
  have hs : x * ((√x)⁻¹ * (√x)⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hx.le]
    exact mul_inv_cancel₀ hx.ne'
  unfold kapW wishG wishW
  rw [sh_zero, h3, h1, h2, h4, rpow_mhalf hx.le, rpow_mhalf (mul_pos hx hQ).le,
    Real.sqrt_mul hx.le, mul_inv, h7, Real.rpow_two]
  set A := ∏ j, μ j
  set Q := ∏ j, (√(μ j + x))⁻¹
  set V := |(vandermonde μ).det|
  set e1 := Real.exp (-x / 2)
  set e2 := Real.exp (-(x + (∑ j, μ j + m * x)) / 2)
  linear_combination (x / 2 * e1 * e2 * A ^ 2 * V * Q) * hs + (x / 2 * A ^ 2 * V * Q) * he

lemma measurable_kapW (p : ℝ) : Measurable fun b : Fin (m + 1) → ℝ => kapW p b := by
  have h1 : Measurable fun b : Fin (m + 1) → ℝ => b 0 ^ 2 / 2 := by fun_prop
  have h2 : Measurable fun b : Fin (m + 1) → ℝ =>
      b 0 ^ p * Real.exp (-(b 0) / 2) * ∏ j : Fin m, (b j.succ - b 0) := by fun_prop
  exact h1.mul (h2.mul (measurable_wishW p))

/-- **The integral of `kapW` in the new variables.** -/
theorem kap_shift (m : ℕ) :
    ∫⁻ b in ordPos (m + 1), ENNReal.ofReal (kapW (-1 / 2) b) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x / 2 * Real.exp (-(((m : ℝ) + 2) * x / 2))) *
        ∫⁻ μ in ordPos m, ENNReal.ofReal (wishW 2 μ * ∏ j, (√(μ j + x))⁻¹) := by
  let K : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun b => ENNReal.ofReal (kapW (-1 / 2) b)
  let c : ℝ → ℝ := fun x => x / 2 * Real.exp (-(((m : ℝ) + 2) * x / 2))
  let J : ℝ → (Fin m → ℝ) → ℝ≥0∞ := fun x μ =>
    ENNReal.ofReal (wishW 2 μ * ∏ j, (√(μ j + x))⁻¹)
  let R : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (c x) * ∫⁻ μ in ordPos m, J x μ
  have hK : Measurable K := (measurable_kapW _).ennreal_ofReal
  have hS := measurableSet_ordPos (m + 1)
  change ∫⁻ b in ordPos (m + 1), K b = ∫⁻ x in Ioi (0 : ℝ), R x
  rw [← lintegral_indicator hS K, lint_shift (hK.indicator hS),
    ← lintegral_indicator measurableSet_Ioi R]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · have hx0 : 0 < x := hx
    rw [Set.indicator_of_mem hx R]
    change _ = ENNReal.ofReal (c x) * ∫⁻ μ in ordPos m, J x μ
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (measurableSet_ordPos m)]
    refine lintegral_congr fun μ => ?_
    by_cases hμ : μ ∈ ordPos m
    · rw [Set.indicator_of_mem (sh_mem.2 ⟨hx0, hμ⟩) K, Set.indicator_of_mem hμ]
      change ENNReal.ofReal (kapW (-1 / 2) (sh x μ)) = ENNReal.ofReal (c x) * J x μ
      have hc : 0 ≤ c x := mul_nonneg (by linarith) (Real.exp_pos _).le
      rw [kapW_sh hx0 hμ]
      exact ENNReal.ofReal_mul hc
    · rw [Set.indicator_of_notMem (fun h => hμ (sh_mem.1 h).2) K, Set.indicator_of_notMem hμ]
  · rw [Set.indicator_of_notMem hx R]
    have h1 : ∀ μ : Fin m → ℝ, (ordPos (m + 1)).indicator K (sh x μ) = 0 := fun μ =>
      Set.indicator_of_notMem (fun h => hx (sh_mem.1 h).1) K
    rw [lintegral_congr h1]
    exact lintegral_zero

end B301Lim

#print axioms B301Lim.kap_shift
