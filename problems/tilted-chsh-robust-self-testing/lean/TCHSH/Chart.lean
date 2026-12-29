import TCHSH.Link
import TCHSH.Core
/-! The determinant of the paper's operator equals `s^3` times the bounded formula. -/
open Matrix Real
open scoped Kronecker ComplexOrder
noncomputable section
namespace TCHSH

section
variable {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π / 2)
include h0 h1
theorem cg_nonneg : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
theorem sg_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
theorem cg_lt : Real.cos t < 1 := by
  have := sg_pos h0 h1; nlinarith [Real.sin_sq_add_cos_sq t, Real.cos_le_one t]
omit h0 h1 in
theorem w_sq (t : ℝ) : √(Real.cos t ^ 2 + 1) ^ 2 = Real.cos t ^ 2 + 1 := Real.sq_sqrt (by positivity)
omit h0 h1 in
theorem w_pos (t : ℝ) : 0 < √(Real.cos t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
omit h0 h1 in
theorem r2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

omit h0 h1 in
theorem wi_sq (t : ℝ) : (√(Real.cos t ^ 2 + 1))⁻¹ ^ 2 = (Real.cos t ^ 2 + 1)⁻¹ := by rw [inv_pow, w_sq]

omit h0 h1 in
theorem q_eq : q (Real.cos t * 2) = √(Real.cos t ^ 2 + 1) * (2 * √2) := by
  unfold q; rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  linear_combination (-4 * √(Real.cos t ^ 2 + 1) ^ 2) * r2_sq - 8 * w_sq t
theorem s1_eq : √(4 - (Real.cos t * 2) ^ 2) = Real.sin t * 2 := by
  have hs := (sg_pos h0 h1).le
  rw [show 4 - (Real.cos t * 2) ^ 2 = (Real.sin t * 2) ^ 2 by linear_combination -4 * Real.sin_sq_add_cos_sq t]
  exact Real.sqrt_sq (by positivity)
theorem bs_eq : bStar (Real.cos t * 2) = arcsin (Real.sin t * (1 / √2)) := by
  have hs := (sg_pos h0 h1).le
  unfold bStar; congr 1
  rw [show (4 - (Real.cos t * 2) ^ 2) / 8 = (Real.sin t * (1 / √2)) ^ 2 by
    rw [half2]; linear_combination (-1 / 2) * Real.sin_sq_add_cos_sq t - Real.sin t ^ 2 / 4 * r2_sq]
  exact Real.sqrt_sq (by positivity)
theorem c_eq : √(2 * (Real.cos t * 2) ^ 2 / (4 + (Real.cos t * 2) ^ 2)) = Real.cos t * (√(Real.cos t ^ 2 + 1))⁻¹ * √2 := by
  have hc := cg_nonneg h0 h1; have hw := w_pos t
  rw [show 2 * (Real.cos t * 2) ^ 2 / (4 + (Real.cos t * 2) ^ 2) = (Real.cos t * (√(Real.cos t ^ 2 + 1))⁻¹ * √2) ^ 2 by
    rw [show (Real.cos t * (√(Real.cos t ^ 2 + 1))⁻¹ * √2) ^ 2 = Real.cos t ^ 2 * (√(Real.cos t ^ 2 + 1))⁻¹ ^ 2 * √2 ^ 2 by ring, wi_sq, r2_sq]
    field_simp; ring]
  exact Real.sqrt_sq (by positivity)
theorem S_eq' : √((4 - (Real.cos t * 2) ^ 2) / (4 + (Real.cos t * 2) ^ 2)) = Real.sin t * (√(Real.cos t ^ 2 + 1))⁻¹ := by
  have hs := (sg_pos h0 h1).le; have hw := w_pos t
  rw [show (4 - (Real.cos t * 2) ^ 2) / (4 + (Real.cos t * 2) ^ 2) = (Real.sin t * (√(Real.cos t ^ 2 + 1))⁻¹) ^ 2 by
    rw [show (Real.sin t * (√(Real.cos t ^ 2 + 1))⁻¹) ^ 2 = Real.sin t ^ 2 * (√(Real.cos t ^ 2 + 1))⁻¹ ^ 2 by ring, wi_sq, Real.sin_sq]
    field_simp; ring]
  exact Real.sqrt_sq (by positivity)
theorem br_pos : 0 < √(Real.cos t ^ 2 + 1) * (2 * √2) * 3 - Real.sin t * 2 - Real.cos t * (2 * √2) := by
  have h2 := sqrt2_lo; have hw : 1 ≤ √(Real.cos t ^ 2 + 1) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (Real.cos t)])
  have := Real.sin_le_one t; have := Real.cos_le_one t
  nlinarith [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 2 * √2), mul_le_mul_of_nonneg_right (Real.cos_le_one t) (by positivity : 0 ≤ 2 * √2)]
theorem s_eq : s (Real.cos t * 2) = (√(Real.cos t ^ 2 + 1) * (2 * √2) + Real.cos t * 2 + 2)
    * (√(Real.cos t ^ 2 + 1) * (2 * √2) * 3 - Real.sin t * 2 - Real.cos t * (2 * √2))
    / (16 * (1 - Real.cos t) ^ 2 * (√(Real.cos t ^ 2 + 1) * (2 * √2))) := by
  unfold s; rw [q_eq, s1_eq h0 h1]; congr 1 <;> ring
theorem s_pos : 0 < s (Real.cos t * 2) := by
  have := cg_nonneg h0 h1; have h2 := cg_lt h0 h1; have := w_pos t; have := br_pos h0 h1
  have h3 : 0 < 1 - Real.cos t := by linarith
  rw [s_eq h0 h1]; positivity

theorem det_coreV {a b first : ℝ} {L : Bool} (ha : a ≤ π / 4) (hL : L = decide (h (Real.cos t * 2) b ≤ π / 4))
    (hf : first * (Real.sin t ^ 2 / 2) ^ 2 = (2 * Real.cos a * Real.sin a) ^ 2 * (Real.sin b ^ 2 - Real.sin t ^ 2 / 2) ^ 2
      + (1 - (2 * Real.cos a * Real.sin a) ^ 2) * (Real.sin t ^ 2 / 2) ^ 2) :
    (T (Real.cos t * 2) a b).det = ((s (Real.cos t * 2) ^ 3 * coreV (Real.cos a) (Real.sin a) (2 * Real.cos a * Real.sin a)
      (Real.cos a ^ 2 - Real.sin a ^ 2) (Real.cos b) (Real.sin b) (g a) (g (h (Real.cos t * 2) b)) (Real.cos t) (Real.sin t) first L : ℝ) : ℂ) := by
  have e := T_entry (Real.cos t * 2) a b ha L hL
  rw [c_eq h0 h1, S_eq' h0 h1, q_eq] at e
  have hv : (4 - (Real.cos t * 2) ^ 2) / 8 = Real.sin t ^ 2 / 2 := by linear_combination (-1 / 2) * Real.sin_sq_add_cos_sq t
  have hbr := br_pos h0 h1; have hw := w_pos t; have hc := cg_nonneg h0 h1
  have hc1 : 0 < 1 - Real.cos t := by linarith [cg_lt h0 h1]
  have hs := s_eq h0 h1
  have key := det_core (al := Real.cos t * 2) (q := √(Real.cos t ^ 2 + 1) * (2 * √2)) (ca := Real.cos a) (sa := Real.sin a)
    (cb := Real.cos b) (sb := Real.sin b) (s := s (Real.cos t * 2)) (first := first)
    (S0 := (√(Real.cos t ^ 2 + 1) * (2 * √2) + Real.cos t * 2 + 2) * (√(Real.cos t ^ 2 + 1) * (2 * √2) * 3 - Real.sin t * 2 - Real.cos t * (2 * √2))
      * ((Real.cos t + 1) / 2) ^ 2 * (√(Real.cos t ^ 2 + 1) * (2 * √2) * 16)⁻¹)
    (sig := √(Real.cos t ^ 2 + 1) * (2 * √2) * 16 * (1 - Real.cos t) ^ 2
      * ((√(Real.cos t ^ 2 + 1) * (2 * √2) + Real.cos t * 2 + 2) * (√(Real.cos t ^ 2 + 1) * (2 * √2) * 3 - Real.sin t * 2 - Real.cos t * (2 * √2)))⁻¹)
    (Real.cos_sq_add_sin_sq a) (Real.cos_sq_add_sin_sq b)
    (by linear_combination (4 * √(Real.cos t ^ 2 + 1) ^ 2) * r2_sq + 8 * w_sq t)
    (by
      rw [hv, hs]
      have e4 : (Real.sin t ^ 2 / 2) ^ 2 = (1 - Real.cos t) ^ 2 * (1 + Real.cos t) ^ 2 / 4 := by rw [Real.sin_sq]; ring
      generalize √(Real.cos t ^ 2 + 1) * (2 * √2) * 3 - Real.sin t * 2 - Real.cos t * (2 * √2) = br at *
      have hq : 0 < √(Real.cos t ^ 2 + 1) * (2 * √2) := by positivity
      generalize √(Real.cos t ^ 2 + 1) * (2 * √2) = qq at *
      rw [e4]; field_simp; ring)
    (by
      rw [hs]
      have hq : 0 < √(Real.cos t ^ 2 + 1) * (2 * √2) := by positivity
      generalize √(Real.cos t ^ 2 + 1) * (2 * √2) * 3 - Real.sin t * 2 - Real.cos t * (2 * √2) = br at *
      generalize √(Real.cos t ^ 2 + 1) * (2 * √2) = qq at *
      field_simp)
    (by rw [hv]; exact hf)
  obtain ⟨N, hN⟩ : ∃ N, N = s (Real.cos t * 2) • matM (Real.cos t * 2) (√(Real.cos t ^ 2 + 1) * (2 * √2)) (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b)
      - matK (1 / √2) (Real.cos t * (√(Real.cos t ^ 2 + 1))⁻¹ * √2) (Real.sin t * (√(Real.cos t ^ 2 + 1))⁻¹) (g a) (g (h (Real.cos t * 2) b)) L := ⟨_, rfl⟩
  rw [← hN] at e
  have eT : T (Real.cos t * 2) a b = (N.map Complex.ofRealHom).submatrix finProdFinEquiv finProdFinEquiv := by
    ext p r; rw [e p r]; rfl
  have eN : N.det = s (Real.cos t * 2) ^ 3 * coreV (Real.cos a) (Real.sin a) (2 * Real.cos a * Real.sin a)
      (Real.cos a ^ 2 - Real.sin a ^ 2) (Real.cos b) (Real.sin b) (g a) (g (h (Real.cos t * 2) b)) (Real.cos t) (Real.sin t) first L := by
    rw [hN]; exact key _ _ _ _ _ _ _ _
  rw [eT, Matrix.det_submatrix_equiv_self, ← eN]
  exact (RingHom.map_det Complex.ofRealHom N).symm
end
end TCHSH
#print axioms TCHSH.det_coreV
