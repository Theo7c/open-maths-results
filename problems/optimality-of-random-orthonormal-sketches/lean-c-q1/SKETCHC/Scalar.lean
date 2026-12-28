import Mathlib

/-! The scalar inequality: `l0 ≥ l1 ≥ l2 > 0` are the eigenvalues, `p0, p1, p2 > 0` the squared
coordinates of the Gaussian vector in the eigenbasis. -/

namespace SKETCHC

/-- Size of the part of `H` that Nyström misses. -/
noncomputable def sN (l0 l1 l2 p0 p1 p2 : ℝ) : ℝ :=
  (p0 + p1 + p2) / (p0 / l0 + p1 / l1 + p2 / l2)

/-- The correction, computable from the data. -/
noncomputable def gN (l0 l1 l2 p0 p1 p2 : ℝ) : ℝ :=
  (l0 * l1 * l2 * (p0 / l0 + p1 / l1 + p2 / l2)) /
    ((p0 + p1 + p2) * (l0 + l1 + l2) - (p0 * l0 + p1 * l1 + p2 * l2))

variable {l0 l1 l2 p0 p1 p2 : ℝ}

theorem sN_lower (h2 : 0 < l2) (h12 : l2 ≤ l1) (h01 : l1 ≤ l0) (q0 : 0 < p0) (q1 : 0 < p1)
    (q2 : 0 < p2) : l2 ≤ sN l0 l1 l2 p0 p1 p2 := by
  have h1 : 0 < l1 := by linarith
  have h0 : 0 < l0 := by linarith
  rw [sN, le_div_iff₀ (by positivity)]
  have e0 : l2 * (p0 / l0) ≤ p0 := by
    rw [← mul_div_assoc, div_le_iff₀ h0]; nlinarith
  have e1 : l2 * (p1 / l1) ≤ p1 := by
    rw [← mul_div_assoc, div_le_iff₀ h1]; nlinarith
  have e2 : l2 * (p2 / l2) = p2 := by field_simp
  nlinarith

theorem sN_upper (h2 : 0 < l2) (h12 : l2 ≤ l1) (h01 : l1 ≤ l0) (q0 : 0 < p0) (q1 : 0 < p1)
    (q2 : 0 < p2) : sN l0 l1 l2 p0 p1 p2 + (l1 - l2) ^ 2 / l1 * (p1 * p2 / (p1 + p2) ^ 2) ≤
      l1 * ((p0 + p1 + p2) * p1 / (p1 + p2) ^ 2) + l2 * ((p0 + p1 + p2) * p2 / (p1 + p2) ^ 2) := by
  have h1 : 0 < l1 := by linarith
  have h0 : 0 < l0 := by linarith
  have hd : 0 < p1 * l2 + p2 * l1 := by positivity
  have a : sN l0 l1 l2 p0 p1 p2 ≤ (p0 + p1 + p2) * (l1 * l2) / (p1 * l2 + p2 * l1) := by
    have : (p0 + p1 + p2) * (l1 * l2) / (p1 * l2 + p2 * l1) =
        (p0 + p1 + p2) / (p1 / l1 + p2 / l2) := by field_simp
    rw [this, sN]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : 0 < p0 / l0 := by positivity
    linarith
  have b : l1 * ((p0 + p1 + p2) * p1 / (p1 + p2) ^ 2) + l2 * ((p0 + p1 + p2) * p2 / (p1 + p2) ^ 2)
      - (p0 + p1 + p2) * (l1 * l2) / (p1 * l2 + p2 * l1) =
      ((l1 - l2) ^ 2 * (p1 * p2 / (p1 + p2) ^ 2)) * ((p0 + p1 + p2) / (p1 * l2 + p2 * l1)) := by
    field_simp; ring
  have c : 1 / l1 ≤ (p0 + p1 + p2) / (p1 * l2 + p2 * l1) := by
    rw [div_le_div_iff₀ h1 hd]; nlinarith
  have d := mul_le_mul_of_nonneg_left c
    (by positivity : 0 ≤ (l1 - l2) ^ 2 * (p1 * p2 / (p1 + p2) ^ 2))
  have e : (l1 - l2) ^ 2 / l1 * (p1 * p2 / (p1 + p2) ^ 2) =
    (l1 - l2) ^ 2 * (p1 * p2 / (p1 + p2) ^ 2) * (1 / l1) := by ring
  linarith

theorem gN_bounds (h2 : 0 < l2) (h12 : l2 ≤ l1) (h01 : l1 ≤ l0) (q0 : 0 < p0) (q1 : 0 < p1)
    (q2 : 0 < p2) : l2 / 2 ≤ gN l0 l1 l2 p0 p1 p2 ∧ gN l0 l1 l2 p0 p1 p2 ≤ l1 := by
  have h1 : 0 < l1 := by linarith
  have h0 : 0 < l0 := by linarith
  have hn : l0 * l1 * l2 * (p0 / l0 + p1 / l1 + p2 / l2) =
      p0 * (l1 * l2) + p1 * (l0 * l2) + p2 * (l0 * l1) := by field_simp
  have hd : (p0 + p1 + p2) * (l0 + l1 + l2) - (p0 * l0 + p1 * l1 + p2 * l2) =
      p0 * (l1 + l2) + p1 * (l0 + l2) + p2 * (l0 + l1) := by ring
  rw [gN, hn, hd]
  constructor
  · rw [div_le_div_iff₀ two_pos (by positivity)]
    have a : 0 ≤ p0 * (l2 * (l1 - l2)) :=
      mul_nonneg q0.le (mul_nonneg h2.le (by linarith))
    have b : 0 ≤ p1 * (l2 * (l0 - l2)) :=
      mul_nonneg q1.le (mul_nonneg h2.le (by linarith))
    have c : 0 ≤ p2 * (l0 * (l1 - l2) + l1 * (l0 - l2)) :=
      mul_nonneg q2.le (add_nonneg (mul_nonneg h0.le (by linarith)) (mul_nonneg h1.le (by linarith)))
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have a : 0 ≤ p0 * (l1 * l1) := by positivity
    have b : 0 ≤ p1 * (l1 * l2 + l0 * (l1 - l2)) :=
      mul_nonneg q1.le (add_nonneg (by positivity) (mul_nonneg h0.le (by linarith)))
    have c : 0 ≤ p2 * (l1 * l1) := by positivity
    nlinarith

/-- Error of the corrected algorithm. -/
noncomputable def eN (c l0 l1 l2 p0 p1 p2 : ℝ) : ℝ :=
  |sN l0 l1 l2 p0 p1 p2 - c * gN l0 l1 l2 p0 p1 p2|

/-- `l2` not small: the correction never overshoots. -/
theorem eN_big {c : ℝ} (hc : 0 ≤ c) (h2 : 0 < l2) (h12 : l2 ≤ l1) (h01 : l1 ≤ l0) (q0 : 0 < p0)
    (q1 : 0 < p1) (q2 : 0 < p2) (h : c * l1 ≤ l2) :
    eN c l0 l1 l2 p0 p1 p2 + c * l2 / 2 ≤
      l1 * ((p0 + p1 + p2) * p1 / (p1 + p2) ^ 2) + l2 * ((p0 + p1 + p2) * p2 / (p1 + p2) ^ 2) := by
  have a := sN_lower h2 h12 h01 q0 q1 q2
  have b := sN_upper h2 h12 h01 q0 q1 q2
  obtain ⟨g1, g2⟩ := gN_bounds h2 h12 h01 q0 q1 q2
  have h1 : 0 < l1 := by linarith
  have p : 0 ≤ (l1 - l2) ^ 2 / l1 * (p1 * p2 / (p1 + p2) ^ 2) := by positivity
  have := mul_le_mul_of_nonneg_left g1 hc
  have := mul_le_mul_of_nonneg_left g2 hc
  rw [eN, abs_of_nonneg (by linarith)]
  linarith

/-- `l2` small: Nyström alone is already better. -/
theorem eN_small {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (h2 : 0 < l2) (h12 : l2 ≤ l1) (h01 : l1 ≤ l0)
    (q0 : 0 < p0) (q1 : 0 < p1) (q2 : 0 < p2) (h : l2 ≤ c * l1) :
    eN c l0 l1 l2 p0 p1 p2 + (1 - c) ^ 2 * l1 * (p1 * p2 / (p1 + p2) ^ 2) ≤
      l1 * ((p0 + p1 + p2) * p1 / (p1 + p2) ^ 2) + l2 * ((p0 + p1 + p2) * p2 / (p1 + p2) ^ 2)
        + c * l1 := by
  have a := sN_lower h2 h12 h01 q0 q1 q2
  have b := sN_upper h2 h12 h01 q0 q1 q2
  obtain ⟨g1, g2⟩ := gN_bounds h2 h12 h01 q0 q1 q2
  have h1 : 0 < l1 := by linarith
  have g3 := mul_le_mul_of_nonneg_left g2 hc
  have g4 : 0 ≤ c * gN l0 l1 l2 p0 p1 p2 := mul_nonneg hc (by linarith)
  have e : eN c l0 l1 l2 p0 p1 p2 ≤ sN l0 l1 l2 p0 p1 p2 + c * l1 := by
    rw [eN, abs_le]; constructor <;> linarith
  have k : (1 - c) ^ 2 * l1 ≤ (l1 - l2) ^ 2 / l1 := by
    rw [le_div_iff₀ h1]
    have : ((1 - c) * l1) ^ 2 ≤ (l1 - l2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) h1.le) (by linarith) 2
    nlinarith
  have := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ p1 * p2 / (p1 + p2) ^ 2)
  linarith

end SKETCHC
