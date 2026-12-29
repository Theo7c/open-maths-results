import TCHSH.PatchP1L
import TCHSH.PatchP1R
import TCHSH.PatchP2
import TCHSH.RunI
import TCHSH.RunIr
import TCHSH.RunIIA
import TCHSH.RunIIB
import TCHSH.RunIIBt
import TCHSH.RunIICn
import TCHSH.RunIICt
/-! The charts describe the operator of the paper. -/
open Matrix Real
noncomputable section
namespace TCHSH
/-- Bob's ideal angle at `α = 2 cos t` -/
def be (t : ℝ) : ℝ := arcsin (Real.sin t * (1 / √2))
/-- the operator of the paper as a real matrix, `α = 2 cos t` -/
def RR (t a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  FF t (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b) (g a) (g (h (Real.cos t * 2) b)) (decide (h (Real.cos t * 2) b ≤ π / 4))
theorem g_eq (x : ℝ) : g x = (Real.cos x + Real.sin x - 1) * (1 + √2) := by unfold g; ring
theorem g_flip (x : ℝ) : g (π / 2 - x) = (Real.cos x + Real.sin x - 1) * (1 + √2) := by
  unfold g; rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; ring
theorem be_lt {t : ℝ} (h1 : t < π / 2) (h0 : 0 < t) : be t < π / 4 := by
  have hs : Real.sin t < 1 := by rw [← Real.sin_pi_div_two]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl h1
  have hr : (0 : ℝ) < 1 / √2 := by positivity
  have e : arcsin (1 / √2) = π / 4 := by
    rw [half2, ← Real.sin_pi_div_four]; exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [← e]; unfold be
  have := sin_be t; have hh := sqrt2_lo; have hh2 := sqrt2_hi
  exact Real.strictMonoOn_arcsin ⟨by have := sg_pos h0 h1.le; nlinarith, by rw [half2]; nlinarith⟩ ⟨by linarith, by rw [half2]; linarith⟩ (by nlinarith)
section
variable {t a b : ℝ} (h0 : 0 < t) (h1 : t < π / 2)
include h0 h1
theorem hL (hb : b ≤ be t) : h (Real.cos t * 2) b = b / be t * (π / 4) := by
  unfold h; rw [bs_eq h0 h1.le, show arcsin (Real.sin t * (1 / √2)) = be t from rfl, if_pos hb]; ring
theorem hR (hb : be t < b) : h (Real.cos t * 2) b = π / 2 - (π / 2 - b) * (π / 4) * (π / 2 - be t)⁻¹ := by
  have hp := be_lt h1 h0
  have h3 : 0 < π / 2 - be t := by linarith [Real.pi_pos]
  unfold h; rw [bs_eq h0 h1.le, show arcsin (Real.sin t * (1 / √2)) = be t from rfl, if_neg (not_le.mpr hb)]
  have h4 : 0 < π - 2 * be t := by linarith
  field_simp
/-- left of the ideal angle Bob dephases along `X` -/
theorem RR_left (hb : b ≤ be t) : RR t a b = FF t (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b) (g a) (g (b / be t * (π / 4))) true := by
  have hp : 0 < be t := be_pos h0 h1.le
  have : b / be t ≤ 1 := by rw [div_le_one hp]; exact hb
  unfold RR; rw [hL h0 h1 hb]; congr 1
  simp only [decide_eq_true_eq]; nlinarith [Real.pi_pos]
/-- right of the ideal angle he dephases along `Z` -/
theorem RR_right (hb : be t < b) : RR t a b = FF t (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b) ((Real.cos a + Real.sin a - 1) * (1 + √2))
    ((Real.cos ((π / 2 - b) * (π / 4) * (π / 2 - be t)⁻¹) + Real.sin ((π / 2 - b) * (π / 4) * (π / 2 - be t)⁻¹) - 1) * (1 + √2)) false := by
  have hp := be_lt h1 h0
  have h3 : 0 < π / 2 - be t := by linarith [Real.pi_pos]
  have : (π / 2 - b) * (π / 2 - be t)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one h3]; linarith
  unfold RR; rw [hR h0 h1 hb, g_flip, g_eq]; congr 1
  simp only [decide_eq_false_iff_not, not_le]; nlinarith [Real.pi_pos]

/-- the bounded formula right of the ideal angle, with a free first term -/
def VV (t a b first : ℝ) : ℝ :=
  coreV (Real.cos a) (Real.sin a) (Real.cos a * Real.sin a * 2) ((Real.cos a - Real.sin a) * (Real.cos a + Real.sin a)) (Real.cos b) (Real.sin b)
    ((Real.cos a + Real.sin a - 1) * (1 + √2))
    ((Real.cos ((π / 2 - b) * (π / 4) * (π / 2 - be t)⁻¹) + Real.sin ((π / 2 - b) * (π / 4) * (π / 2 - be t)⁻¹) - 1) * (1 + √2)) (Real.cos t) (Real.sin t) first false
theorem det_right {first : ℝ} (hb : be t < b)
    (hf : first * (Real.sin t ^ 2 / 2) ^ 2 = (2 * Real.cos a * Real.sin a) ^ 2 * (Real.sin b ^ 2 - Real.sin t ^ 2 / 2) ^ 2
      + (1 - (2 * Real.cos a * Real.sin a) ^ 2) * (Real.sin t ^ 2 / 2) ^ 2) : (RR t a b).det = s (Real.cos t * 2) ^ 3 * VV t a b first := by
  rw [RR_right h0 h1 hb, det_FF h0 h1.le (Real.cos_sq_add_sin_sq a) (Real.cos_sq_add_sin_sq b) hf]; unfold VV
  congr 2 <;> ring
theorem VV_mono {f f' : ℝ} (hf : f ≤ f') : VV t a b f ≤ VV t a b f' := by
  have hbr := br_pos h0 h1.le; have hw := w_pos t; have hc := cg_nonneg h0 h1.le
  unfold VV coreV coreF; dsimp only
  have k : 0 ≤ (√(Real.cos t ^ 2 + 1) * (2 * √2) + Real.cos t * 2 + 2) * (√(Real.cos t ^ 2 + 1) * (2 * √2) * 3 - Real.sin t * 2 - Real.cos t * (2 * √2))
      * ((Real.cos t + 1) / 2) ^ 2 * (√(Real.cos t ^ 2 + 1) * (2 * √2) * 16)⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left hf k
  linarith
omit h1 in
/-- `ρ = (sin b* / sin b)²` -/
theorem rho_sq (hb : 0 < Real.sin b) : (Real.sin t * (1 / √2) * (Real.sin b)⁻¹) ^ 2 * Real.sin b ^ 2 = Real.sin t ^ 2 / 2 := by
  rw [show (Real.sin t * (1 / √2) * (Real.sin b)⁻¹) ^ 2 * Real.sin b ^ 2 = Real.sin t ^ 2 * (1 / √2) ^ 2 * (Real.sin b * (Real.sin b)⁻¹) ^ 2 by ring,
    mul_inv_cancel₀ hb.ne', half_sq]; ring
/-- the first term in terms of `n = sin 2a / ρ` -/
theorem first_n {n ρ : ℝ} (hr : ρ * Real.sin b ^ 2 = Real.sin t ^ 2 / 2) (hn : n * ρ = 2 * Real.cos a * Real.sin a) :
    (n ^ 2 * (1 - ρ * 2) + 1) * (Real.sin t ^ 2 / 2) ^ 2 = (2 * Real.cos a * Real.sin a) ^ 2 * (Real.sin b ^ 2 - Real.sin t ^ 2 / 2) ^ 2
      + (1 - (2 * Real.cos a * Real.sin a) ^ 2) * (Real.sin t ^ 2 / 2) ^ 2 := by rw [← hr, ← hn]; ring
end
/-- the half-angle expressions of the charts -/
theorem half_angle {a x : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ π / 4) (hx : x = 2 * Real.cos a * Real.sin a) :
    √(1 - x ^ 2) = (Real.cos a - Real.sin a) * (Real.cos a + Real.sin a) ∧ √((√(1 - x ^ 2) + 1) * (1 / 2)) = Real.cos a ∧ x * (Real.cos a * 2)⁻¹ = Real.sin a := by
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have e1 : √(1 - x ^ 2) = (Real.cos a - Real.sin a) * (Real.cos a + Real.sin a) := by
    have h2 : 0 ≤ (Real.cos a - Real.sin a) * (Real.cos a + Real.sin a) := by
      have := Real.cos_nonneg_of_mem_Icc (x := 2 * a) ⟨by linarith [Real.pi_pos], by linarith⟩
      rw [Real.cos_two_mul'] at this; nlinarith
    rw [← Real.sqrt_sq h2, hx]; congr 1
    linear_combination (-(Real.cos a ^ 2 + Real.sin a ^ 2 + 1)) * Real.cos_sq_add_sin_sq a
  refine ⟨e1, ?_, ?_⟩
  · rw [e1, ← Real.sqrt_sq hc.le]; congr 1; rw [Real.sqrt_sq hc.le]; linear_combination (-1 / 2) * Real.cos_sq_add_sin_sq a
  · rw [hx]; field_simp
end TCHSH
#print axioms TCHSH.det_right
#print axioms TCHSH.VV_mono
#print axioms TCHSH.half_angle
