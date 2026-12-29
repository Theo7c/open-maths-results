import TCHSH.CornerDef
import TCHSH.Right
/-! The corners: a checked block form gives a positive definite operator. -/
open Matrix Real
noncomputable section
namespace TCHSH
theorem quad4 (d xi zi ix xx zx xz zz yy : ℝ) (x : Fin 4 → ℝ) : x ⬝ᵥ (mat4 d xi zi ix xx zx xz zz yy *ᵥ x) =
    d * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + zi * (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) + zz * (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2)
      + 2 * ix * (x 0 * x 1 + x 2 * x 3) + 2 * zx * (x 0 * x 1 - x 2 * x 3) + 2 * xi * (x 0 * x 2 + x 1 * x 3) + 2 * xz * (x 0 * x 2 - x 1 * x 3)
      + 2 * xx * (x 0 * x 3 + x 1 * x 2) + 2 * yy * (x 1 * x 2 - x 0 * x 3) := by
  simp only [mat4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val]; ring
theorem mat4_sub (s al q ca sa cb sb r0 r1 r2 ga gb : ℝ) (L : Bool) :
    s • matM al q ca sa cb sb - matK r0 r1 r2 ga gb L = mat4 (s * q - 3 / 4) (r1 * r0 / 4 - s * al * ca) (r1 * r0 * ga / 4 - s * al * sa) (r1 * (if L then 1 else gb) / 4)
      (r0 * (if L then 1 else gb) / 4 - s * (ca * cb * 2)) (r0 * ga * (if L then 1 else gb) / 4 - s * (sa * cb * 2)) (r2 * r0 * (if L then gb else 1) / 4 - s * (ca * sb * 2))
      (s * (sa * sb * 2) - r2 * r0 * ga * (if L then gb else 1) / 4) (r2 * ga * gb / 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matM, matK, matG, mat4] <;> ring
theorem mat4_symm (d xi zi ix xx zx xz zz yy : ℝ) : (mat4 d xi zi ix xx zx xz zz yy).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- what is used about the constants -/
structure Consts (A : At) : Prop where
  cg : 0 ≤ A.cg
  iw0 : 0 < A.iw
  iw1 : A.iw ≤ 1
  c : A.c = A.cg * A.iw * √2
  S : A.S ≤ 1
  s : 1 / 4 ≤ A.s
  al : A.al = A.cg * 2
  low : A.s * (A.q - A.al - 2) = 3 / 4 - A.S * (1 / √2) / 4 - A.c * (1 / √2) / 4
theorem consts {D r p t : ℝ} (h0 : 0 < t) (h1 : t ≤ π / 2) : Consts (cAt D r p t) ∧ (cAt D r p t).s = s (Real.cos t * 2) := by
  have hc := cg_nonneg h0 h1; have hc1 := cg_lt h0 h1; have hw := w_pos t; have hw2 := w_sq t; have hs := sg_pos h0 h1
  have hbr := br_pos h0 h1; have hsc := Real.sin_sq_add_cos_sq t; have r2 := r2_sq
  have es : (cAt D r p t).s = s (Real.cos t * 2) := by rw [s_eq h0 h1]; simp only [cAt]; rw [div_eq_mul_inv]; congr 2; ring
  have hd : 0 < 1 - Real.cos t := by linarith
  have w1 : 1 ≤ √(Real.cos t ^ 2 + 1) := by nlinarith
  have wi : √(Real.cos t ^ 2 + 1) * (√(Real.cos t ^ 2 + 1))⁻¹ = 1 := mul_inv_cancel₀ hw.ne'
  have low : (cAt D r p t).s * ((cAt D r p t).q - (cAt D r p t).al - 2) = 3 / 4 - (cAt D r p t).S * (1 / √2) / 4 - (cAt D r p t).c * (1 / √2) / 4 := by
    simp only [cAt]
    generalize √(Real.cos t ^ 2 + 1) = w at *
    have hr : (0 : ℝ) < √2 := by positivity
    have k : (w * (2 * √2) + Real.cos t * 2 + 2) * (w * (2 * √2) - Real.cos t * 2 - 2) = 4 * (1 - Real.cos t) ^ 2 := by
      linear_combination 4 * w ^ 2 * r2 + 8 * hw2
    rw [show ∀ x y z u : ℝ, x * y * z * u = (x * u) * (y * z) by intros; ring, k]
    field_simp
    ring
  have S2 : (Real.sin t * (√(Real.cos t ^ 2 + 1))⁻¹) ^ 2 + (Real.cos t * (√(Real.cos t ^ 2 + 1))⁻¹ * √2) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, mul_pow, r2, wi_sq, Real.sin_sq]; field_simp; ring
  have S1 : Real.sin t * (√(Real.cos t ^ 2 + 1))⁻¹ ≤ 1 := by nlinarith [sq_nonneg (Real.cos t * (√(Real.cos t ^ 2 + 1))⁻¹ * √2)]
  refine ⟨⟨hc, inv_pos.mpr hw, inv_le_one_of_one_le₀ w1, rfl, S1, ?_, rfl, low⟩, es⟩
  have sp : 0 < (cAt D r p t).s := es ▸ s_pos h0 h1
  have x1 : (Real.sin t * (√(Real.cos t ^ 2 + 1))⁻¹ + Real.cos t * (√(Real.cos t ^ 2 + 1))⁻¹ * √2) * (1 / √2) ≤ 1 := by
    have hh := half_sq
    generalize Real.sin t * (√(Real.cos t ^ 2 + 1))⁻¹ = x at *
    generalize Real.cos t * (√(Real.cos t ^ 2 + 1))⁻¹ * √2 = y at *
    generalize 1 / √2 = z at *
    nlinarith [sq_nonneg ((x + y) * z - 1), sq_nonneg (x - y), mul_nonneg (sq_nonneg (x - y)) (sq_nonneg z)]
  have q4 : (cAt D r p t).q ≤ 4 := by
    change √(Real.cos t ^ 2 + 1) * (2 * √2) ≤ 4
    have : √(Real.cos t ^ 2 + 1) ≤ √2 := Real.sqrt_le_sqrt (by nlinarith)
    nlinarith [Real.sqrt_nonneg 2]
  have a0 : 0 ≤ (cAt D r p t).al := by change 0 ≤ Real.cos t * 2; linarith
  have x2 : (cAt D r p t).S * (1 / √2) + (cAt D r p t).c * (1 / √2) ≤ 1 := by rw [← add_mul]; exact x1
  nlinarith [mul_nonneg sp.le (by linarith : 0 ≤ 4 - (cAt D r p t).q + (cAt D r p t).al)]

section
variable {A : At} (H : Consts A) {k : ℝ}
include H
theorem e3a_nn : 0 ≤ A.e3a := by
  have := H.cg; have := H.iw0; have := H.S; have h : 0 ≤ A.c := by rw [H.c]; positivity
  have : 0 ≤ (1 - A.S) * (1 / √2) := mul_nonneg (by linarith) (by positivity)
  unfold At.e3a; linarith
theorem e3b_nn : 0 ≤ A.e3b := by
  have h1 := H.cg; have h2 := H.iw0; have h3 := H.iw1; have h4 := H.s; have h5 := sqrt2_hi
  have e : A.e3b = A.cg * (A.s * 4 - A.iw * (√2 / 4 + 1 / 2)) := by unfold At.e3b; rw [H.c]; ring
  rw [e]; refine mul_nonneg h1 ?_
  nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ √2 / 4 + 1 / 2)]
theorem e2b_nn : 0 ≤ A.e2b := by
  have h1 := H.cg; have h3 := H.iw1; have h4 := H.s
  have e : A.e2b = A.cg * (A.s * 4 - A.iw / 2) := by unfold At.e2b; ring
  rw [e]; exact mul_nonneg h1 (by linarith)
/-- near `(0,0)`: the operator is the block form plus a nonnegative square -/
theorem form3 (hr : 0 < A.r) (hk : k * A.r ^ 2 = 1) (h1 : A.ca = 1 - A.r ^ 2 * A.qa) (h2 : A.cd = 1 - A.r ^ 2 * A.qd) (x : Fin 4 → ℝ) :
    x ⬝ᵥ ((A.s • matM A.al A.q A.ca (A.r * A.saR) A.cd (A.r * A.sdR) - matK (1 / √2) A.c A.S (A.r * A.gaR) (A.r * A.gbR) true) *ᵥ x) =
      (A.bl3 k).form (A.r * ((x 0 + x 1 + x 2 + x 3) / 2)) (A.r * ((x 0 - x 1 - x 2 + x 3) / 2)) ((x 0 + x 1 - x 2 - x 3) / 2) ((x 0 - x 1 + x 2 - x 3) / 2)
        + (1 - A.S) * (1 / √2) / 4 * ((x 0 - x 1 - x 2 + x 3) / 2) ^ 2 := by
  have h3 := H.low; have h4 := H.al; have h5 := H.c
  have h6 : A.cg * A.iw = A.c * (1 / √2) := by rw [h5]; have : √2 * (1 / √2) = 1 := by field_simp
                                               linear_combination (-(A.cg * A.iw)) * this
  rw [mat4_sub, quad4]
  simp only [if_true, Bl.form, At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY]
  rw [h6, h1, h2]; clear h1 h2 h5 h6
  generalize 1 / √2 = r0 at *
  rw [h4] at h3 ⊢
  linear_combination (((x 0 + x 1 + x 2 + x 3) / 2) ^ 2 + ((x 0 - x 1 - x 2 + x 3) / 2) ^ 2) * h3
    - (((A.c + (1 - A.S) * r0) / 4) * ((x 0 + x 1 + x 2 + x 3) / 2) ^ 2 + (A.cg * A.s * 4 - A.c / 4 - A.c * r0 / 2) * ((x 0 - x 1 - x 2 + x 3) / 2) ^ 2) * hk
/-- near `(0,π/2)` -/
theorem form2 (hr : 0 < A.r) (hk : k * A.r ^ 2 = 1) (h1 : A.ca = 1 - A.r ^ 2 * A.qa) (h2 : A.cd = 1 - A.r ^ 2 * A.qd) (x : Fin 4 → ℝ) :
    x ⬝ᵥ ((A.s • matM A.al A.q A.ca (A.r * A.saR) (A.r * A.sdR) A.cd - matK (1 / √2) A.c A.S (A.r * A.gaR) (A.r * A.gbR) false) *ᵥ x) =
      (A.bl2 k).form (A.r * ((x 0 + x 2) * (1 / √2))) (A.r * ((x 1 - x 3) * (1 / √2))) ((x 0 - x 2) * (1 / √2)) ((x 1 + x 3) * (1 / √2)) := by
  have h3 := H.low; have h4 := H.al; have h5 := H.c
  have h6 : A.cg * A.iw = A.c * (1 / √2) := by rw [h5]; have : √2 * (1 / √2) = 1 := by field_simp
                                               linear_combination (-(A.cg * A.iw)) * this
  have h7 := half_sq
  rw [mat4_sub, quad4]
  have e : ∀ u1 u2 v1 v2 z : ℝ, (A.bl2 k).form (A.r * (u1 * z)) (A.r * (u2 * z)) (v1 * z) (v2 * z) = z ^ 2 * (A.bl2 k).form (A.r * u1) (A.r * u2) v1 v2 := by
    intros; unfold Bl.form; ring
  rw [e, h7]
  simp only [Bool.false_eq_true, if_false, Bl.form, At.bl2, At.l11, At.l22, At.mix, At.base, At.e2b, At.ZI, At.ZZ2, At.IX2, At.XX2, At.ZX2, At.YY]
  rw [h6, h1, h2]; clear h1 h2 h5 h6 h7
  generalize 1 / √2 = r0 at *
  rw [h4] at h3 ⊢
  linear_combination (1 / 2 * ((x 0 + x 2) ^ 2 + (x 1 - x 3) ^ 2)) * h3 - (1 / 2 * (A.cg * A.s * 4 - A.c * r0 / 2) * (x 1 - x 3) ^ 2) * hk
end
end TCHSH
#print axioms TCHSH.consts
#print axioms TCHSH.form3
#print axioms TCHSH.form2
