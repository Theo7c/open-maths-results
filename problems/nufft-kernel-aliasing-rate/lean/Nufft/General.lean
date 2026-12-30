import Nufft.Construct
import Nufft.Quotient
/-!
# A generator for every `σ > 1`

Start from `cos (πθ √(s - e))`, `e = (1-b)²`, with `θ` so large that two consecutive zeros
`z < z'` lie in the unused gap `((1+b)², (2-b)²)`, and multiply by
`1 - ε (s - m) / ((s - z)(s - z'))` with `b² < m < e`. On the aliased bands the factor lies in
`[-1, 1]`; on the wanted band it is larger than 1.
-/
open Filter Topology

namespace Nufft

private lemma aux_low {z z' α s : ℝ} (h1 : s ≤ α) (h2 : α < z) (h3 : z < z') :
    (z - α)^2 ≤ (s - z) * (s - z') := by
  have e : (s - z) * (s - z') = (z - s) * (z' - s) := by ring
  rw [e, sq]
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

private lemma aux_zero {z z' s : ℝ} (h0 : 0 ≤ s) (h1 : s < z) (h3 : z < z') :
    0 < (s - z) * (s - z') ∧ (s - z) * (s - z') ≤ z * z' := by
  have e : (s - z) * (s - z') = (z - s) * (z' - s) := by ring
  rw [e]
  exact ⟨mul_pos (by linarith) (by linarith),
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)⟩

set_option maxHeartbeats 1600000 in
-- one long proof with many local definitions
theorem exists_generator {b : ℝ} (hb0 : 0 < b) (hb : b < 1/2) :
    ∃ θ κ : ℝ, 0 < θ ∧ Real.pi * θ * Real.sqrt (1 - 2 * b) < κ ∧ Nonempty (Generator b θ κ) := by
  have hpi := Real.pi_pos
  set e := (1 - b)^2 with he
  set α := (1 + b)^2 with hα
  set β := (2 - b)^2 with hβ
  have heα : e < α := by nlinarith
  have hαβ : α < β := by nlinarith
  have hbe : b^2 < e := by nlinarith
  have he0 : 0 < e := by nlinarith
  set p := Real.sqrt (α - e)
  set q := Real.sqrt (β - e)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hpq : p < q := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hp2 : p^2 = α - e := Real.sq_sqrt (by linarith)
  have hq2 : q^2 = β - e := Real.sq_sqrt (by linarith)
  set θ := 3 / (q - p) with hθ
  have hqp : 0 < q - p := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθq : θ * q = θ * p + 3 := by rw [hθ]; field_simp; ring
  set k := ⌈θ * p⌉₊ with hk
  have hk1 : θ * p ≤ k := Nat.le_ceil _
  have hk2 : (k:ℝ) < θ * p + 1 := Nat.ceil_lt_add_one (by positivity)
  set z := e + ((k + 1/2) / θ)^2 with hz
  set z' := e + ((k + 1 + 1/2) / θ)^2 with hz'
  have hzα : α < z := by
    have : p < (k + 1/2) / θ := by rw [lt_div_iff₀ hθ0]; linarith
    have := pow_lt_pow_left₀ this hp0 two_ne_zero
    linarith
  have hzz : z < z' := by
    have : (k + 1/2) / θ < (k + 1 + 1/2) / θ := by gcongr; linarith
    have := pow_lt_pow_left₀ this (by positivity) two_ne_zero
    linarith
  have hzβ : z' < β := by
    have : (k + 1 + 1/2) / θ < q := by rw [div_lt_iff₀ hθ0]; linarith
    have := pow_lt_pow_left₀ this (by positivity) two_ne_zero
    linarith
  set τ := Real.pi * θ with hτ
  have hτ0 : 0 < τ := by positivity
  have zero0 : cosq (τ^2 * (z - e)) = 0 := by
    have : τ^2 * (z - e) = (Real.pi * (k + 1/2))^2 := by rw [hτ, hz]; field_simp; ring
    rw [this, cosq_half_int]
  have zero1 : cosq (τ^2 * (z' - e)) = 0 := by
    have : τ^2 * (z' - e) = (Real.pi * ((k + 1 : ℕ) + 1/2))^2 := by
      rw [hτ, hz']; push_cast; field_simp; ring
    rw [this, cosq_half_int]
  -- the correction factor
  set m := (b^2 + e) / 2 with hm
  have hm1 : b^2 < m := by linarith
  have hm2 : m < e := by linarith
  have hm0 : 0 < m := lt_of_le_of_lt (sq_nonneg b) hm1
  set v := β - z'
  have hv : 0 < v := by simp only [v]; linarith
  have hz0 : 0 < z := by linarith
  have hz'0 : 0 < z' := by linarith
  set M₁ := α / (z - α)^2
  set M₂ := (1 + z' / v) / v
  have hzα' : 0 < z - α := by linarith
  have hα0 : 0 < α := by linarith
  have hM1 : 0 < M₁ := by positivity
  have hM2 : 0 < M₂ := by positivity
  set ε := 1 / (M₁ + M₂) with hε
  have hε0 : 0 < ε := by positivity
  have low : ∀ s, e ≤ s → s ≤ α → 0 < (s - z) * (s - z') ∧
      s - m ≤ (M₁ + M₂) * ((s - z) * (s - z')) := by
    intro s h1 h2
    have h3 : (z - α)^2 ≤ (s - z) * (s - z') := aux_low h2 hzα hzz
    have h4 : 0 < (z - α)^2 := by positivity
    refine ⟨by linarith, ?_⟩
    have : M₁ * (z - α)^2 = α := by simp only [M₁]; field_simp
    calc s - m ≤ M₁ * (z - α)^2 := by linarith
      _ ≤ (M₁ + M₂) * ((s - z) * (s - z')) := by gcongr; linarith
  have high : ∀ s, β ≤ s → 0 < (s - z) * (s - z') ∧
      s - m ≤ (M₁ + M₂) * ((s - z) * (s - z')) := by
    intro s h1
    have hs : v ≤ s - z' := by simp only [v]; linarith
    have hs' : v ≤ s - z := by linarith
    have hpos : 0 < (s - z) * (s - z') := mul_pos (by linarith) (by linarith)
    refine ⟨hpos, ?_⟩
    have h2 : M₂ * v = 1 + z' / v := by simp only [M₂]; field_simp
    have h3 : z' ≤ z' / v * (s - z') := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hv]; gcongr
    calc s - m ≤ (1 + z' / v) * (s - z') := by linarith
      _ = M₂ * (v * (s - z')) := by rw [← mul_assoc, h2]
      _ ≤ (M₁ + M₂) * ((s - z) * (s - z')) := by
          have : 0 < s - z' := by linarith
          gcongr; linarith
  obtain ⟨f, fr, fd, freal, -, fgrow, fform⟩ := exists_quotient (d := e) (τ := τ) (z₀ := z)
    (z₁ := z') (-(z + z') - ε) (z * z' + ε * m) he0.le hτ0.le zero0 zero1 hzz.ne
  have form : ∀ s, 0 < (s - z) * (s - z') → fr s = cosq (τ^2 * (s - e)) *
      (1 - ε * ((s - m) / ((s - z) * (s - z')))) := by
    intro s hs
    have a : s - z ≠ 0 := left_ne_zero_of_mul hs.ne'
    have a' : s - z' ≠ 0 := right_ne_zero_of_mul hs.ne'
    rw [fform s (sub_ne_zero.mp a) (sub_ne_zero.mp a')]
    congr 1
    field_simp
    ring
  have small : ∀ s, e ≤ s → 0 < (s - z) * (s - z') →
      s - m ≤ (M₁ + M₂) * ((s - z) * (s - z')) → |fr s| ≤ 1 := by
    intro s h1 h2 h3
    rw [form s h2, abs_mul]
    have h4 : |cosq (τ^2 * (s - e))| ≤ 1 := abs_cosq_le (mul_nonneg (by positivity) (by linarith))
    have h5 : 0 ≤ (s - m) / ((s - z) * (s - z')) := div_nonneg (by linarith) h2.le
    have h6 : (s - m) / ((s - z) * (s - z')) ≤ M₁ + M₂ := by rwa [div_le_iff₀ h2]
    have h7 : ε * ((s - m) / ((s - z) * (s - z'))) ≤ 1 := by
      calc _ ≤ ε * (M₁ + M₂) := by gcongr
        _ = 1 := by rw [hε]; field_simp
    have h8 : |1 - ε * ((s - m) / ((s - z) * (s - z')))| ≤ 1 := by
      have := mul_nonneg hε0.le h5
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ (1:ℝ) * 1 := by gcongr
      _ = 1 := one_mul 1
  set η := ε * ((m - b^2) / (z * z')) with hη
  have hη0 : 0 < η := mul_pos hε0 (div_pos (by linarith) (by positivity))
  set r := Real.sqrt (1 - 2 * b)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = e - b^2 := by
    rw [Real.sq_sqrt (by linarith)]; rw [he]; ring
  set X := Real.cosh (τ * r) * (1 + η)
  have hX : Real.cosh (τ * r) < X := by
    have := Real.cosh_pos (τ * r)
    have := mul_pos this hη0
    simp only [X]; linarith
  have hX1 : 1 ≤ X := (Real.one_le_cosh _).trans hX.le
  refine ⟨θ, Real.arcosh X, hθ0, ?_, ⟨⟨f, fr, fd, freal, fgrow, ?_, ?_, ?_⟩⟩⟩
  · by_contra hc
    push Not at hc
    have : Real.cosh (Real.arcosh X) ≤ Real.cosh (τ * r) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (Real.arcosh_nonneg hX1), abs_of_nonneg (by positivity)]
      exact hc
    rw [Real.cosh_arcosh hX1] at this
    linarith
  · intro s h1 h2
    exact small s h1 (low s h1 h2).1 (low s h1 h2).2
  · intro s h1
    exact small s (by linarith) (high s h1).1 (high s h1).2
  · intro s h1 h2
    rw [Real.cosh_arcosh hX1]
    have hpos : 0 < (s - z) * (s - z') := (aux_zero h1 (by linarith) hzz).1
    rw [form s hpos]
    have hc : Real.cosh (τ * r) ≤ cosq (τ^2 * (s - e)) := by
      have h3 : 0 ≤ e - s := by linarith
      have : τ^2 * (s - e) = -(τ * Real.sqrt (e - s))^2 := by
        rw [mul_pow τ, Real.sq_sqrt h3]; ring
      rw [this, cosq_neg_sq, Real.cosh_le_cosh, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      gcongr
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hfac : 1 + η ≤ 1 - ε * ((s - m) / ((s - z) * (s - z'))) := by
      have : (m - b^2) / (z * z') ≤ (m - s) / ((s - z) * (s - z')) := by
        have : (s - z) * (s - z') ≤ z * z' := (aux_zero h1 (by linarith) hzz).2
        have h5 : 0 ≤ m - s := by linarith
        gcongr
      have h6 : (s - m) / ((s - z) * (s - z')) = -((m - s) / ((s - z) * (s - z'))) := by
        rw [← neg_div]; congr 1; ring
      rw [h6, hη]
      have := mul_le_mul_of_nonneg_left this hε0.le
      linarith
    have := Real.cosh_pos (τ * r)
    exact mul_le_mul hc hfac (by linarith) (this.le.trans hc)

end Nufft
