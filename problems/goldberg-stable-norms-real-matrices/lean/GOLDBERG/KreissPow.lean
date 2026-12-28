import GOLDBERG.Kreiss
import GOLDBERG.Mean

/-! # The Kreiss theorem with constant `12 n² 2ⁿ` -/

open Complex MeasureTheory Polynomial
open scoped Real

namespace GOLDBERG

/-- `(1/M) ∑_{j<M} (l/z)^j` on the circle of radius `r`. -/
noncomputable def avg (l : ℂ) (r : ℝ) (M : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Finset.range M, ((M : ℂ)⁻¹ * (l / r) ^ j) * exp (-(j * I * θ))

theorem coef_le {l : ℂ} (hl : ‖l‖ ≤ 1) {r : ℝ} (hr : 1 < r) (M j : ℕ) :
    ‖(M : ℂ)⁻¹ * (l / r) ^ j‖ ≤ (M : ℝ)⁻¹ := by
  have h1 : ‖l / r‖ ≤ 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg (by linarith), div_le_one (by linarith)]
    linarith
  rw [norm_mul, norm_inv, norm_natCast, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) h1)

theorem avg_le {l : ℂ} (hl : ‖l‖ ≤ 1) {r : ℝ} (hr : 1 < r) {M : ℕ} (hM : 0 < M) (θ : ℝ) :
    ‖avg l r M θ‖ ≤ 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ j ∈ Finset.range M, (M : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun j _ => ?_
        have : -(j * I * θ : ℂ) = ((-(j * θ) : ℝ) : ℂ) * I := by push_cast; ring
        rw [norm_mul, this, norm_exp_ofReal_mul_I, mul_one]
        exact coef_le hl hr M j
    _ = 1 := by simp [hM'.ne']

theorem avg_cont (l : ℂ) (r : ℝ) (M : ℕ) : Continuous (avg l r M) := by
  unfold avg; fun_prop

theorem avg_int {l : ℂ} (hl : ‖l‖ ≤ 1) {r : ℝ} (hr : 1 < r) {M : ℕ} (hM : 0 < M) :
    (∫ θ in (0 : ℝ)..2 * π, ‖avg l r M θ‖ ^ 2) ≤ 2 * π * (M : ℝ)⁻¹ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  unfold avg
  rw [parseval M fun j => (M : ℂ)⁻¹ * (l / r) ^ j]
  gcongr
  calc _ ≤ ∑ j ∈ Finset.range M, ((M : ℝ)⁻¹) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := coef_le hl hr M j
        gcongr
    _ = _ := by simp; field_simp

/-- `z^q` times the average, as a polynomial. -/
noncomputable def hp (l : ℂ) (q : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (q + 1), Polynomial.C (((q + 1 : ℕ) : ℂ)⁻¹ * l ^ j) * X ^ (q - j)

theorem hp_self (l : ℂ) (q : ℕ) : (hp l q).eval l = l ^ q := by
  have hq : ((q + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast q.succ_ne_zero
  rw [hp, eval_finsetSum]
  have : ∀ j ∈ Finset.range (q + 1),
      (Polynomial.C (((q + 1 : ℕ) : ℂ)⁻¹ * l ^ j) * X ^ (q - j)).eval l
        = ((q + 1 : ℕ) : ℂ)⁻¹ * l ^ q := by
    intro j hj
    have hj' : j ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_assoc, ← pow_add, Nat.add_sub_cancel' hj']
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hq, one_mul]

theorem hp_circle (l : ℂ) (q : ℕ) {r : ℝ} (hr : 1 < r) (θ : ℝ) :
    (hp l q).eval (circleMap 0 r θ) = circleMap 0 r θ ^ q * avg l r (q + 1) θ := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
  rw [hp, eval_finsetSum, avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [eval_mul, eval_C, eval_pow, eval_X]
  have e1 : circleMap 0 r θ ^ q = circleMap 0 r θ ^ (q - j) * circleMap 0 r θ ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj']
  have e2 : circleMap 0 r θ ^ j * ((l / r) ^ j * exp (-(j * I * θ))) = l ^ j := by
    have : exp (-(j * I * θ)) = (exp (θ * I))⁻¹ ^ j := by
      rw [← exp_neg, ← exp_nat_mul]; congr 1; ring
    rw [this, circleMap_zero, ← mul_pow, ← mul_pow]
    congr 1
    have := exp_ne_zero (θ * I)
    field_simp
  rw [e1, ← e2]; ring

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {a : 𝔸} {K : ℝ}

theorem kreiss_aux {n q N : ℕ} (hqN : n * (2 * q) ≤ N) (l : Fin n → ℂ) (hl : ∀ i, ‖l i‖ ≤ 1)
    (hp0 : aeval a (∏ i, (X - Polynomial.C (l i))) = 0) (h : ResCond a K) {r : ℝ} (hr : 1 < r) :
    ‖a ^ N‖ ≤ r * (K / (r - 1)) * (r ^ N * (2 ^ n * (n * ((q + 1 : ℕ) : ℝ)⁻¹))) := by
  set G : ℂ[X] := X ^ (N - n * (2 * q)) * ∏ i, (X ^ (2 * q) - hp (l i) q ^ 2) with hG
  have hdvd : (∏ i, (X - Polynomial.C (l i))) ∣ G := by
    refine Dvd.dvd.mul_left (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_) _
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_pow, hp_self]; ring
  have hGa : aeval a G = 0 := by
    obtain ⟨R, hR⟩ := hdvd
    rw [hR, map_mul, hp0, zero_mul]
  have hW : aeval a (X ^ N - G) = a ^ N := by rw [map_sub, hGa, sub_zero, map_pow, aeval_X]
  have hev : ∀ θ : ℝ, ‖(X ^ N - G).eval (circleMap 0 r θ)‖
      ≤ r ^ N * (2 ^ n * ∑ i, ‖avg (l i) r (q + 1) θ‖ ^ 2) := by
    intro θ
    set z := circleMap 0 r θ with hz
    have hzn : ‖z‖ = r := by simp [hz, abs_of_pos (by linarith : (0:ℝ) < r)]
    have e : (X ^ N - G).eval z = z ^ N * (1 - ∏ i, (1 - avg (l i) r (q + 1) θ ^ 2)) := by
      have e1 : ∀ i, (X ^ (2 * q) - hp (l i) q ^ 2).eval z
          = z ^ (2 * q) * (1 - avg (l i) r (q + 1) θ ^ 2) := by
        intro i
        rw [eval_sub, eval_pow, eval_X, eval_pow, hz, hp_circle _ _ hr]; ring
      rw [eval_sub, eval_pow, eval_X, hG, eval_mul, eval_pow, eval_X, eval_prod]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, ← mul_assoc, ← pow_add]
      have : N - n * (2 * q) + 2 * q * n = N := by
        rw [mul_comm (2 * q) n]; exact Nat.sub_add_cancel hqN
      rw [this]; ring
    rw [e, norm_mul, norm_pow, hzn]
    gcongr
    have := (prod_bound Finset.univ (fun i => avg (l i) r (q + 1) θ ^ 2) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (avg_le (hl i) hr q.succ_pos θ)).2
    simpa [norm_pow] using this
  have hK : 0 ≤ r * (K / (r - 1)) := by
    have := (h (r : ℂ) (by rw [norm_real, Real.norm_of_nonneg (by linarith)]; exact hr)).2
    rw [norm_real, Real.norm_of_nonneg (by linarith)] at this
    exact mul_nonneg (by linarith) ((norm_nonneg _).trans this)
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hcont : ∀ i, Continuous fun θ => ‖avg (l i) r (q + 1) θ‖ ^ 2 :=
    fun i => (avg_cont _ _ _).norm.pow 2
  have main : 2 * π * ‖a ^ N‖ ≤ 2 * π *
      (r * (K / (r - 1)) * (r ^ N * (2 ^ n * (n * ((q + 1 : ℕ) : ℝ)⁻¹)))) := by
    rw [← hW]
    refine (norm_aeval_le h hr _).trans ?_
    calc _ ≤ ∫ θ in (0 : ℝ)..2 * π, r * (K / (r - 1)) *
            (r ^ N * (2 ^ n * ∑ i, ‖avg (l i) r (q + 1) θ‖ ^ 2)) := by
          apply intervalIntegral.integral_mono_on hπ.le
          · apply Continuous.intervalIntegrable
            exact continuous_const.mul
              ((X ^ N - G).continuous.comp (continuous_circleMap 0 r)).norm
          · apply Continuous.intervalIntegrable
            exact continuous_const.mul (continuous_const.mul (continuous_const.mul
              (continuous_finsetSum _ fun i _ => hcont i)))
          · intro θ _
            exact mul_le_mul_of_nonneg_left (hev θ) hK
      _ = r * (K / (r - 1)) * (r ^ N * (2 ^ n *
            ∑ i, ∫ θ in (0 : ℝ)..2 * π, ‖avg (l i) r (q + 1) θ‖ ^ 2)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
          intro i _
          exact (hcont i).intervalIntegrable _ _
      _ ≤ r * (K / (r - 1)) * (r ^ N * (2 ^ n *
            ∑ _i : Fin n, 2 * π * ((q + 1 : ℕ) : ℝ)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK
          gcongr with i _
          exact avg_int (hl i) hr q.succ_pos
      _ = _ := by simp; ring
  exact le_of_mul_le_mul_left main hπ

/-- **Kreiss theorem** (some constant depending on `n`). -/
theorem kreiss {n : ℕ} (hn : 1 ≤ n) (l : Fin n → ℂ) (hl : ∀ i, ‖l i‖ ≤ 1)
    (hp0 : aeval a (∏ i, (X - Polynomial.C (l i))) = 0) (h : ResCond a K) {N : ℕ} (hN : 1 ≤ N) :
    ‖a ^ N‖ ≤ 12 * n ^ 2 * 2 ^ n * K := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (h 2 (by norm_num)).2
    norm_num at this; exact this
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set q := N / (2 * n) with hq
  have h1 : n * (2 * q) ≤ N := by
    have := Nat.mul_div_le N (2 * n)
    calc n * (2 * q) = 2 * n * (N / (2 * n)) := by rw [hq]; ring
      _ ≤ N := this
  have h2 : N < 2 * n * (q + 1) := Nat.lt_mul_div_succ N (by omega)
  have h2' : (N : ℝ) ≤ 2 * n * ((q + 1 : ℕ) : ℝ) := by exact_mod_cast h2.le
  have hM : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by exact_mod_cast q.succ_pos
  have h3 : ((q + 1 : ℕ) : ℝ)⁻¹ ≤ 2 * n / N := by
    rw [inv_le_iff_one_le_mul₀ hM, div_mul_eq_mul_div, le_div_iff₀ hN', one_mul]; exact h2'
  have hr : (1 : ℝ) < 1 + 1 / N := by have : (0 : ℝ) < 1 / N := by positivity
                                      linarith
  have h4 : (1 + 1 / (N : ℝ)) ^ N ≤ 3 := by
    have e1 : (1 + 1 / (N : ℝ)) ≤ Real.exp (1 / N) := by
      have := Real.add_one_le_exp (1 / (N : ℝ)); linarith
    calc _ ≤ Real.exp (1 / N) ^ N := by gcongr
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h5 : 1 + 1 / (N : ℝ) ≤ 2 := by
    have : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN']; exact_mod_cast hN
    linarith
  refine (kreiss_aux h1 l hl hp0 h hr).trans ?_
  have h6 : K / (1 + 1 / (N : ℝ) - 1) = K * N := by rw [add_sub_cancel_left]; field_simp
  rw [h6]
  calc _ ≤ 2 * (K * N) * (3 * (2 ^ n * (n * (2 * n / N)))) := by gcongr
    _ = _ := by field_simp; ring

end GOLDBERG
