import TCHSH.Curve
/-! Shared steps for the patches around the zero curves. -/
open Matrix Real Finset
noncomputable section
namespace TCHSH
theorem half_sq : (1 / √2) ^ 2 = 1 / 2 := by rw [half2]; linear_combination r2_sq / 4
theorem be_pos {p : ℝ} (h0 : 0 < p) (h1 : p ≤ π / 2) : 0 < arcsin (Real.sin p * (1 / √2)) :=
  Real.arcsin_pos.mpr (by have := sg_pos h0 h1; positivity)
theorem sin_be (p : ℝ) : Real.sin (arcsin (Real.sin p * (1 / √2))) = Real.sin p * (1 / √2) := by
  have := Real.neg_one_le_sin p; have := Real.sin_le_one p; have := sqrt2_lo; have := sqrt2_hi
  exact Real.sin_arcsin (by rw [half2]; nlinarith) (by rw [half2]; nlinarith)
theorem ratio_key {be : ℝ} (hb : 0 < be) (hb' : be < π) (u : ℝ) :
    Real.sin be * (u * Real.cos be * Real.sinc (u * be) * (Real.sinc be)⁻¹) = Real.cos be * Real.sin (u * be) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have h := (Real.sin_pos_of_pos_of_lt_pi hb hb').ne'
    rw [Real.sinc_of_ne_zero hb.ne', Real.sinc_of_ne_zero (mul_ne_zero hu hb.ne')]; field_simp
theorem cos_lin (k : ℝ) : HasDerivAt (fun t => Real.cos (t * k)) 0 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const k).cos
theorem sin_lin (k : ℝ) : HasDerivAt (fun t => Real.sin (t * k)) k 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const k).sin
end TCHSH
