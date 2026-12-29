import TCHSH.Base
/-! The two curves where the determinant is zero: the known zero vectors. -/
open Matrix Real Finset
noncomputable section
namespace TCHSH

/-- the zero vector on the first curve `a = π/4, b = b*` -/
def ψP (c sn w R : ℝ) : Fin 4 → ℝ := ![R * w + R * c - sn, 2 * c + w, R * c + sn, w - R * sn]
section
variable {c sn w R wi : ℝ} (h1 : sn ^ 2 + c ^ 2 - 1 = 0) (h2 : w ^ 2 - c ^ 2 - 1 = 0) (h3 : R ^ 2 - 2 = 0) (h4 : w * wi - 1 = 0)
include h1 h2 h3 h4
theorem rows1 (S : ℝ) (L : Bool) (i : Fin 4) :
    ∑ j, (S • matM (c * 2) (w * (2 * R)) (R / 2) (R / 2) (w * (R / 2)) (sn * (R / 2)) - matK (R / 2) (c * wi * R) (sn * wi) 1 1 L) i j * ψP c sn w R j = 0 := by
  have h5 : wi * c ^ 2 + wi - w = 0 := by linear_combination w * h4 - wi * h2
  cases L <;> fin_cases i <;> simp only [Fin.sum_univ_four, matK, matM, matG, mat4, ψP, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val, ite_self, Bool.false_eq_true, if_true, if_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (-R^2*S + R*wi/2) * h1 + (R^2*S) * h2 + (R*S*sn*w + R*c^2*wi/4 + R*c*w*wi/8 - sn*w*wi/8 - sn/8) * h3 + (R*c/2 - sn/2) * h4 + (R/2) * h5
  · linear_combination (-R^3*S/2 + R^2*wi/8 + wi/4) * h1 + (-R^3*S/2 + 2*R*S) * h2 + (-R*S*c*w - R*S - R*c*sn*wi/8 + 3*c^2*wi/8 + c*w*wi/2 + c/4 + w/8 + wi/8) * h3 + (c) * h4 + (1/2) * h5
  · linear_combination (-R*S*c*sn - R*S*sn*w + R*c*w*wi/8 - c*sn*wi/4 + sn*w*wi/8 + sn/8) * h3 + (R*c/2 + sn/2) * h4
  · linear_combination (-R^3*S/2 + R^2*wi/8 + wi/4) * h1 + (-R^3*S/2 + 2*R*S) * h2 + (-R*S + R*c*sn*wi/8 + 3*c^2*wi/8 + w/8 + wi/8) * h3 + (-R*sn/2) * h4 + (1/2) * h5
  · linear_combination (-R^2*S + R*wi/2) * h1 + (R^2*S) * h2 + (R*S*sn*w + R*c^2*wi/4 + R*c*w*wi/8 - sn*w*wi/8 - sn/8) * h3 + (R*c/2 - sn/2) * h4 + (R/2) * h5
  · linear_combination (-R^3*S/2 + R^2*wi/8 + wi/4) * h1 + (-R^3*S/2 + 2*R*S) * h2 + (-R*S*c*w - R*S - R*c*sn*wi/8 + 3*c^2*wi/8 + c*w*wi/2 + c/4 + w/8 + wi/8) * h3 + (c) * h4 + (1/2) * h5
  · linear_combination (-R*S*c*sn - R*S*sn*w + R*c*w*wi/8 - c*sn*wi/4 + sn*w*wi/8 + sn/8) * h3 + (R*c/2 + sn/2) * h4
  · linear_combination (-R^3*S/2 + R^2*wi/8 + wi/4) * h1 + (-R^3*S/2 + 2*R*S) * h2 + (-R*S + R*c*sn*wi/8 + 3*c^2*wi/8 + w/8 + wi/8) * h3 + (-R*sn/2) * h4 + (1/2) * h5
theorem quad1 (S a1 e1 : ℝ) :
    ∑ i, ∑ j, ψP c sn w R i * (S • mat4 0 (-(c * 2 * (R / 2 * a1))) (-(c * 2 * -(R / 2 * a1))) 0 (-((R / 2 * a1 * (w * (R / 2)) + R / 2 * (sn * (R / 2) * e1)) * 2))
      (-((-(R / 2 * a1) * (w * (R / 2)) + R / 2 * (sn * (R / 2) * e1)) * 2)) (-((R / 2 * a1 * (sn * (R / 2)) + R / 2 * -(w * (R / 2) * e1)) * 2))
      ((-(R / 2 * a1) * (sn * (R / 2)) + R / 2 * -(w * (R / 2) * e1)) * 2) 0 : Matrix (Fin 4) (Fin 4) ℝ) i j * ψP c sn w R j = 0 := by
  have h5 : wi * c ^ 2 + wi - w = 0 := by linear_combination w * h4 - wi * h2
  simp only [Fin.sum_univ_four, mat4, ψP, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val]
  linear_combination (-R^4*S*a1*sn/2 + R^4*S*e1*w/2 - R^3*S*a1*c - 2*R^3*S*e1*sn + R^2*S*a1*sn + R^2*S*e1*w + 2*R*S*a1*c) * h1 + (R^4*S*a1*sn/2 - R^4*S*e1*w/2 + R^3*S*a1*c + 2*R^3*S*e1*sn - R^2*S*a1*sn - R^2*S*e1*w - 2*R*S*a1*c) * h2
end

theorem dFF_zero (p ca sa cb sb ca' sa' cb' sb' : ℝ) (L : Bool) : dFF p ca sa cb sb 1 1 ca' sa' cb' sb' 0 0 L
    = s (Real.cos p * 2) • mat4 0 (-(Real.cos p * 2 * ca')) (-(Real.cos p * 2 * sa')) 0 (-((ca' * cb + ca * cb') * 2)) (-((sa' * cb + sa * cb') * 2))
      (-((ca' * sb + ca * sb') * 2)) ((sa' * sb + sa * sb') * 2) 0 := by
  unfold dFF; dsimp only
  ext i j; cases L <;> fin_cases i <;> fin_cases j <;> simp [mat4]

theorem cbe_eq (p : ℝ) : Real.cos (arcsin (Real.sin p * (1 / √2))) = √(Real.cos p ^ 2 + 1) * (1 / √2) := by
  rw [Real.cos_arcsin, half2, Real.sqrt_eq_iff_mul_self_eq (by nlinarith [Real.sin_sq_le_one p, r2_sq]) (by positivity)]
  linear_combination -(√2 ^ 2 / 4) * w_sq p - √2 ^ 2 / 4 * Real.sin_sq_add_cos_sq p - 1 / 2 * r2_sq
theorem psi1_pos (p : ℝ) (hc : 0 ≤ Real.cos p) : ψP (Real.cos p) (Real.sin p) √(Real.cos p ^ 2 + 1) √2 0 ≠ 0 := by
  have h2 := sqrt2_lo; have hw : 1 ≤ √(Real.cos p ^ 2 + 1) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (Real.cos p)])
  have h3 := Real.sin_le_one p
  have : 0 < √2 * √(Real.cos p ^ 2 + 1) + √2 * Real.cos p - Real.sin p := by nlinarith [mul_nonneg (Real.sqrt_nonneg 2) hc]
  exact this.ne'

/-- on the first curve, along any smooth path with these first derivatives, the determinant has zero value and derivative -/
theorem curve1 {p a1 e1 : ℝ} (hc : 0 ≤ Real.cos p) {ca sa cb sb ga gb : ℝ → ℝ} (L : Bool)
    (v1 : ca 0 = 1 / √2) (v2 : sa 0 = 1 / √2) (v3 : cb 0 = √(Real.cos p ^ 2 + 1) * (1 / √2)) (v4 : sb 0 = Real.sin p * (1 / √2)) (v5 : ga 0 = 1) (v6 : gb 0 = 1)
    (d1 : HasDerivAt ca (1 / √2 * a1) 0) (d2 : HasDerivAt sa (-(1 / √2 * a1)) 0) (d3 : HasDerivAt cb (Real.sin p * (1 / √2) * e1) 0)
    (d4 : HasDerivAt sb (-(√(Real.cos p ^ 2 + 1) * (1 / √2) * e1)) 0) (d5 : HasDerivAt ga 0 0) (d6 : HasDerivAt gb 0 0) :
    (FF p (ca 0) (sa 0) (cb 0) (sb 0) (ga 0) (gb 0) L).det = 0 ∧ HasDerivAt (fun t => (FF p (ca t) (sa t) (cb t) (sb t) (ga t) (gb t) L).det) 0 0 := by
  have r1 : Real.sin p ^ 2 + Real.cos p ^ 2 - 1 = 0 := by linear_combination Real.sin_sq_add_cos_sq p
  have r2 : √(Real.cos p ^ 2 + 1) ^ 2 - Real.cos p ^ 2 - 1 = 0 := by linear_combination w_sq p
  have r3 : √2 ^ 2 - 2 = 0 := by linear_combination r2_sq
  have r4 : √(Real.cos p ^ 2 + 1) * (√(Real.cos p ^ 2 + 1))⁻¹ - 1 = 0 := by rw [mul_inv_cancel₀ (w_pos p).ne', sub_self]
  refine det_deriv (F := fun t => FF p (ca t) (sa t) (cb t) (sb t) (ga t) (gb t) L) (hasDerivAt_FF p L d1 d2 d3 d4 d5 d6) (FF_symm _ _ _ _ _ _ _ _)
    (ψP (Real.cos p) (Real.sin p) √(Real.cos p ^ 2 + 1) √2) (psi1_pos p hc) ?_ ?_
  · intro i; rw [v1, v2, v3, v4, v5, v6]; unfold FF; rw [half2]; exact rows1 r1 r2 r3 r4 _ L i
  · rw [v1, v2, v3, v4, v5, v6, dFF_zero, half2]; exact quad1 r1 r2 r3 r4 _ a1 e1

theorem curve2_key {p : ℝ} (h0 : 0 < p) (h1 : p ≤ π / 2) : s (Real.cos p * 2) * (√(Real.cos p ^ 2 + 1) * (2 * √2) - Real.cos p * 2 - 2)
    = 3 / 4 - Real.cos p * (√(Real.cos p ^ 2 + 1))⁻¹ / 4 - Real.sin p * (√(Real.cos p ^ 2 + 1))⁻¹ * (√2 / 2) / 4 := by
  have h2 := w_sq p; have hw := w_pos p; have h3 := r2_sq; have h4 : 0 < 1 - Real.cos p := by linarith [cg_lt h0 h1]
  have h6 : 0 < √2 := by positivity
  rw [s_eq h0 h1]
  generalize √(Real.cos p ^ 2 + 1) = w at *; generalize √2 = R at *; generalize Real.cos p = c at *; generalize Real.sin p = sn at *
  have e : (w * (2 * R) + c * 2 + 2) * (w * (2 * R) - c * 2 - 2) = 4 * (1 - c) ^ 2 := by linear_combination 4 * R ^ 2 * h2 + 4 * (c ^ 2 + 1) * h3
  have e2 : (w * (2 * R) + c * 2 + 2) * (w * (2 * R) * 3 - sn * 2 - c * (2 * R)) / (16 * (1 - c) ^ 2 * (w * (2 * R))) * (w * (2 * R) - c * 2 - 2)
      = (w * (2 * R) * 3 - sn * 2 - c * (2 * R)) / (4 * (w * (2 * R))) := by
    rw [div_mul_eq_mul_div, show (w * (2 * R) + c * 2 + 2) * (w * (2 * R) * 3 - sn * 2 - c * (2 * R)) * (w * (2 * R) - c * 2 - 2)
      = (4 * (1 - c) ^ 2) * (w * (2 * R) * 3 - sn * 2 - c * (2 * R)) by rw [← e]; ring]
    field_simp; ring
  rw [e2]; field_simp; linear_combination sn * h3
/-- the same on the second curve `a = 0, b = π/2` -/
theorem curve2 {p a1 b1 e1 f1 : ℝ} (h0 : 0 < p) (h1 : p ≤ π / 2) {ca sa cb sb ga gb : ℝ → ℝ}
    (v1 : ca 0 = 1) (v2 : sa 0 = 0) (v3 : cb 0 = 0) (v4 : sb 0 = 1) (v5 : ga 0 = 0) (v6 : gb 0 = 0)
    (d1 : HasDerivAt ca 0 0) (d2 : HasDerivAt sa a1 0) (d3 : HasDerivAt cb e1 0) (d4 : HasDerivAt sb 0 0) (d5 : HasDerivAt ga b1 0) (d6 : HasDerivAt gb f1 0) :
    (FF p (ca 0) (sa 0) (cb 0) (sb 0) (ga 0) (gb 0) false).det = 0 ∧ HasDerivAt (fun t => (FF p (ca t) (sa t) (cb t) (sb t) (ga t) (gb t) false).det) 0 0 := by
  refine det_deriv (F := fun t => FF p (ca t) (sa t) (cb t) (sb t) (ga t) (gb t) false) (hasDerivAt_FF p false d1 d2 d3 d4 d5 d6) (FF_symm _ _ _ _ _ _ _ _)
    ![1, 0, 1, 0] (by simp) ?_ ?_
  · intro i; rw [v1, v2, v3, v4, v5, v6]; unfold FF; rw [half2]
    have k := curve2_key h0 h1; have h3 := r2_sq
    fin_cases i <;> simp only [Fin.sum_univ_four, matK, matM, matG, mat4, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val, Bool.false_eq_true, if_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination k + Real.cos p * (√(Real.cos p ^ 2 + 1))⁻¹ / 8 * h3
    · ring
    · linear_combination k + Real.cos p * (√(Real.cos p ^ 2 + 1))⁻¹ / 8 * h3
    · ring
  · rw [v1, v2, v3, v4, v5, v6]; unfold dFF
    simp only [Fin.sum_univ_four, mat4, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val, Bool.false_eq_true, if_false]
    ring
end TCHSH
#print axioms TCHSH.curve1
#print axioms TCHSH.curve2
