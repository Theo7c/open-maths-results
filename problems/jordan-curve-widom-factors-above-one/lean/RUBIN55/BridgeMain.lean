import RUBIN55.Bridge
import RUBIN55.Parseval

/-! `CoefIneq` from `AreaIneq`: Parseval on `|w| = r`, then `r → 1`. A step towards Problem 5.5,
not a proof of it. -/

open Set Filter Topology Bornology

namespace RUBIN55

/-- Exponents of `w^m + ∑ B_k w^{-(k+1)}`. -/
def ex (m : ℕ) : ℕ → ℤ
  | 0 => m
  | k + 1 => -((k : ℤ) + 1)

/-- Coefficients of `w^m + ∑ B_k w^{-(k+1)}`. -/
def co (B : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => B k

lemma ex_inj (m : ℕ) : Function.Injective (ex m) := by
  rintro (_ | a) (_ | b) h <;> simp only [ex] at h <;> omega

lemma zpow_le_ends {a t b : ℝ} (ha : 0 < a) (h1 : a ≤ t) (h2 : t ≤ b) (n : ℤ) :
    t ^ n ≤ a ^ n + b ^ n := by
  have ht : 0 < t := ha.trans_le h1
  have hb : 0 < b := ht.trans_le h2
  have pa : 0 < a ^ n := zpow_pos ha n
  have pb : 0 < b ^ n := zpow_pos hb n
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · have : t ^ k ≤ b ^ k := pow_le_pow_left₀ ht.le h2 k
    simp only [zpow_natCast] at *
    linarith
  · have : (t ^ k)⁻¹ ≤ (a ^ k)⁻¹ :=
      inv_anti₀ (pow_pos ha k) (pow_le_pow_left₀ ha.le h1 k)
    simp only [zpow_neg, zpow_natCast] at *
    linarith

lemma hasSum_co {G : ℂ → ℂ} {m : ℕ} {B : ℕ → ℂ} {w : ℂ}
    (h : HasSum (fun k : ℕ => B k * w⁻¹ ^ (k + 1)) (G w - w ^ m)) :
    HasSum (fun k => co B k * w ^ ex m k) (G w) := by
  rw [← hasSum_nat_add_iff' 1]
  have e : ∀ k : ℕ, co B (k + 1) * w ^ ex m (k + 1) = B k * w⁻¹ ^ (k + 1) := fun k => by
    simp only [co, ex]
    rw [zpow_neg, inv_pow]
    norm_cast
  simp only [e, Finset.sum_range_one]
  simpa only [co, ex, one_mul, zpow_natCast] using h

/-- `w G'(w)` termwise. -/
lemma hasSum_deriv {G : ℂ → ℂ} {m : ℕ} {B : ℕ → ℂ}
    (h : ∀ w : ℂ, 1 < ‖w‖ → HasSum (fun k => co B k * w ^ ex m k) (G w)) {w : ℂ} (hw : 1 < ‖w‖) :
    HasSum (fun k => (ex m k : ℂ) * co B k * w ^ ex m k) (w * deriv G w) := by
  obtain ⟨a, ha1, haw⟩ := exists_between hw
  have ha0 : 0 < a := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  set b := ‖w‖ + 1 with hb
  let U : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hs : ∀ t : ℝ, 1 < t → Summable fun k => ‖co B k‖ * t ^ ex m k := fun t ht => by
    have ht0 : 0 < t := by linarith
    have := (h (t : ℂ) (by simpa [abs_of_pos ht0] using ht)).summable.norm
    simpa [norm_zpow, abs_of_pos ht0] using this
  have hu := (hs a ha1).add (hs b (by linarith))
  have hwU : w ∈ U := ⟨haw, by linarith⟩
  have key := Complex.hasSum_deriv_of_summable_norm (F := fun k z => co B k * z ^ ex m k) hu
    (fun k z hz => ((differentiableAt_zpow.2
      (Or.inl (norm_pos_iff.1 (ha0.trans hz.1)))).const_mul _).differentiableWithinAt) hU
    (fun k z hz => by
      rw [norm_mul, norm_zpow, ← mul_add]
      exact mul_le_mul_of_nonneg_left (zpow_le_ends ha0 hz.1.le hz.2.le _) (norm_nonneg _)) hwU
  have hG : deriv (fun z => ∑' k, co B k * z ^ ex m k) w = deriv G w := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hU.mem_nhds hwU] with z hz
    exact (h z (ha1.trans hz.1)).tsum_eq
  rw [hG] at key
  refine (key.mul_left w).congr_fun fun k => ?_
  rw [deriv_const_mul _ (differentiableAt_zpow.2 (Or.inl hw0)), deriv_zpow, zpow_sub_one₀ hw0]
  field_simp

/-- The inequality on `|w| = r`. -/
lemma coef_r {ψ : ℂ → ℂ} {F : Polynomial ℂ} {m : ℕ} {B : ℕ → ℂ}
    (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖}) (hi : InjOn ψ {w | 1 < ‖w‖})
    (ht : Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0))
    (hB : ∀ w : ℂ, 1 < ‖w‖ →
      HasSum (fun k : ℕ => B k * w⁻¹ ^ (k + 1)) (F.eval (ψ w) - w ^ m))
    {r : ℝ} (hr : 1 < r) (N : ℕ) :
    (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ‖B k‖ ^ 2 * (r⁻¹ ^ (k + 1)) ^ 2)
      ≤ (m : ℝ) * (r ^ m) ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hG : ∀ w : ℂ, 1 < ‖w‖ → HasSum (fun k => co B k * w ^ ex m k) (F.eval (ψ w)) :=
    fun w hw => hasSum_co (G := fun w => F.eval (ψ w)) (hB w hw)
  have hG' := fun w hw => hasSum_deriv (G := fun w => F.eval (ψ w)) hG (w := w) hw
  have hrn : 1 < ‖(r : ℂ)‖ := by simpa [abs_of_pos hr0] using hr
  have hcn : ∀ θ, 1 < ‖circleMap 0 r θ‖ := fun θ => by rwa [norm_circleMap_zero, abs_of_pos hr0]
  have hz : ∀ (θ : ℝ) (n : ℤ), circleMap 0 r θ ^ n = (r : ℂ) ^ n * Complex.exp (n * θ * Complex.I) :=
    fun θ n => by rw [circleMap_zero, mul_zpow, ← Complex.exp_int_mul, mul_assoc]
  have hP := parseval (ex_inj m) (hG _ hrn).summable.norm (hG' _ hrn).summable.norm
    (g := fun θ => F.eval (ψ (circleMap 0 r θ)))
    (h := fun θ => circleMap 0 r θ * deriv (fun w => F.eval (ψ w)) (circleMap 0 r θ))
    (fun θ => by simpa only [hz, mul_assoc] using hG _ (hcn θ))
    (fun θ => by simpa only [hz, mul_assoc] using hG' _ (hcn θ))
  have hA := areaIneq ψ F r hr hd hi ht
  set I : ℂ := ∫ θ in (0 : ℝ)..2 * Real.pi, (starRingEnd ℂ) (F.eval (ψ (circleMap 0 r θ))) *
    (circleMap 0 r θ * deriv (fun w => F.eval (ψ w)) (circleMap 0 r θ)) with hI
  have hre : 0 ≤ I.re := by
    by_cases hint : IntervalIntegrable (fun θ => (starRingEnd ℂ) (F.eval (ψ (circleMap 0 r θ))) *
        (circleMap 0 r θ * deriv (fun w => F.eval (ψ w)) (circleMap 0 r θ)))
        MeasureTheory.volume 0 (2 * Real.pi)
    · have := Complex.reCLM.intervalIntegral_comp_comm hint
      simp only [Complex.reCLM_apply] at this
      rw [hI, ← this]; exact hA
    · rw [hI, intervalIntegral.integral_undef hint]; simp
  have hterm : ∀ k, ((starRingEnd ℂ) (co B k * (r : ℂ) ^ ex m k) *
      ((ex m k : ℂ) * co B k * (r : ℂ) ^ ex m k) * (2 * Real.pi)).re
      = 2 * Real.pi * ((ex m k : ℝ) * ‖co B k‖ ^ 2 * (r ^ ex m k) ^ 2) := fun k => by
    have e : (starRingEnd ℂ) (co B k * (r : ℂ) ^ ex m k) *
      ((ex m k : ℂ) * co B k * (r : ℂ) ^ ex m k) * (2 * Real.pi)
      = ((2 * Real.pi * ((ex m k : ℝ) * ‖co B k‖ ^ 2 * (r ^ ex m k) ^ 2) : ℝ) : ℂ) := by
      have h1 : (starRingEnd ℂ) (co B k) * co B k = ((‖co B k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [map_mul, map_zpow₀, Complex.conj_ofReal]
      push_cast at h1 ⊢
      linear_combination (ex m k : ℂ) * ((r : ℂ) ^ ex m k) ^ 2 * (2 * Real.pi) * h1
    rw [e, Complex.ofReal_re]
  have hS : HasSum (fun k => 2 * Real.pi * ((ex m k : ℝ) * ‖co B k‖ ^ 2 * (r ^ ex m k) ^ 2)) I.re :=
    (Complex.hasSum_re hP).congr_fun fun k => (hterm k).symm
  have hle := sum_le_hasSum (Finset.range (N + 1)) (fun k hk => ?_) hS.neg
  · rw [Finset.sum_range_succ'] at hle
    have e0 : 2 * Real.pi * ((ex m 0 : ℝ) * ‖co B 0‖ ^ 2 * (r ^ ex m 0) ^ 2)
        = 2 * Real.pi * ((m : ℝ) * (r ^ m) ^ 2) := by simp [ex, co]
    have e1 : ∀ k : ℕ, -(2 * Real.pi * ((ex m (k + 1) : ℝ) * ‖co B (k + 1)‖ ^ 2 *
        (r ^ ex m (k + 1)) ^ 2))
        = 2 * Real.pi * (((k : ℝ) + 1) * ‖B k‖ ^ 2 * (r⁻¹ ^ (k + 1)) ^ 2) := fun k => by
      have : r ^ (-((k : ℤ) + 1)) = r⁻¹ ^ (k + 1) := by
        rw [zpow_neg, inv_pow]; norm_cast
      simp only [ex, co, this]; push_cast; ring
    simp only [e1, e0, ← Finset.mul_sum] at hle
    have h2 : 2 * Real.pi * (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ‖B k‖ ^ 2 * (r⁻¹ ^ (k + 1)) ^ 2)
        ≤ 2 * Real.pi * ((m : ℝ) * (r ^ m) ^ 2) := by linarith
    exact le_of_mul_le_mul_left h2 Real.two_pi_pos
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
    have : (0 : ℝ) ≤ 2 * Real.pi * (((j : ℝ) + 1) * ‖co B (j + 1)‖ ^ 2 * (r ^ ex m (j + 1)) ^ 2) := by
      positivity
    have e : (ex m (j + 1) : ℝ) = -((j : ℝ) + 1) := by simp only [ex]; push_cast; ring
    rw [e]; linarith

theorem coefIneq : CoefIneq := by
  intro ψ F m B hd hi ht hB N
  have h1 : ContinuousAt (fun r : ℝ => ∑ k ∈ Finset.range N,
      ((k : ℝ) + 1) * ‖B k‖ ^ 2 * (r⁻¹ ^ (k + 1)) ^ 2) 1 := by
    have : ContinuousAt (fun r : ℝ => r⁻¹) 1 := continuousAt_inv₀ one_ne_zero
    fun_prop
  have h2 : ContinuousAt (fun r : ℝ => (m : ℝ) * (r ^ m) ^ 2) 1 := by fun_prop
  have := le_of_tendsto_of_tendsto (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
    (h2.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun r hr => coef_r hd hi ht hB hr N)
  simpa using this

end RUBIN55

#print axioms RUBIN55.coefIneq
