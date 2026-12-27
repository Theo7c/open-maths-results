/-
Step M2, second part: for one equivariant, measurable `Q` of Hilbert–Schmidt norm `O(1)`, the form
`uᵀ(σ∘W)v` is `O(√(k/d))` on unit vectors fixed by `Q`, outside probability `16 e^{-k}`.
The argument is `badK_tail` of `../lean-e3/GaussianE3.lean` with another `Q`.
-/
import EigProj

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

noncomputable def cV : ℝ := 1 / 42500

/-- The bad event for `Q`: a large value of the form on two unit vectors fixed by `Q`. -/
def BadV (Q : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (x : Fin d → Fin d → ℝ) :
    Prop :=
  x ∈ goodX d ∧ frobSq (Q x) ≤ 2 ∧ ∃ u v : Fin d → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧
    Q x *ᵥ u = u ∧ Q x *ᵥ v = v ∧ 127500 * √(k / d) < u ⬝ᵥ (sig d ⊙ wmat x) *ᵥ v

lemma badV_lower (hd : 0 < d) {Q : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {k : ℕ}
    (hk : 32 ≤ k) {x : Fin d → Fin d → ℝ} (hx : BadV Q k x) :
    1 / 4 * ex (2 * k) ≤ ∫⁻ z in qball (Q x) (4 * k), ∫⁻ z' in qball (Q x) (4 * k),
        ex (cV * √(d / k) * ((Q x *ᵥ z) ⬝ᵥ (sig d ⊙ wmat x) *ᵥ (Q x *ᵥ z'))) ∂gv d ∂gv d := by
  obtain ⟨-, h2, u, v, hu, hv, hQu, hQv, h3⟩ := hx
  have hk32 : (32 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsk : √(k : ℝ) * √k = k := Real.mul_self_sqrt hk0.le
  have haa : ∀ w : Fin d → ℝ, w ⬝ᵥ w = 1 → (√(k : ℝ) • w) ⬝ᵥ (√(k : ℝ) • w) = k := by
    intro w hw
    rw [smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul, mul_one, hsk]
  have hQa : ∀ w : Fin d → ℝ, Q x *ᵥ w = w → Q x *ᵥ (√(k : ℝ) • w) = √(k : ℝ) • w := by
    intro w hw; rw [mulVec_smul, hw]
  have key := bilinear_lower (Q x) (sig d ⊙ wmat x) (R := 4 * k) (cV * √(d / k))
    (√(k : ℝ) • u) (√(k : ℝ) • v) (by rw [hQa u hQu, haa u hu]; linarith)
    (by rw [hQa v hQv, haa v hv]; linarith) (qball_half _ (by linarith) (by linarith))
  refine le_trans (mul_le_mul_right (ex_mono ?_) _) key
  rw [hQa u hQu, hQa v hQv, haa u hu, haa v hv, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  set s := u ⬝ᵥ (sig d ⊙ wmat x) *ᵥ v
  have e2 : √(d / k : ℝ) * √(k / d) = 1 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hk0.ne', div_self hd0.ne', Real.sqrt_one]
  have hc : 0 < cV := by unfold cV; norm_num
  have h6 : 3 * (k : ℝ) ≤ cV * √(d / k) * (k * s) := by
    calc 3 * (k : ℝ) = cV * 127500 * k * (√(d / k : ℝ) * √(k / d)) := by
          rw [e2, cV]; ring
      _ = cV * √(d / k) * (k * (127500 * √(k / d))) := by ring
      _ ≤ _ := by gcongr
  have e3 : √(k : ℝ) * (√(k : ℝ) * s) = k * s := by rw [← mul_assoc, hsk]
  rw [e3]
  linarith

/-- **Tail for one `Q`.** -/
theorem badV_tail (hd : 88000 ≤ d) {Q : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (hQ : EM Q)
    (hQe : ∀ V : Mat, V * Vᵀ = 1 → ∀ x, Q (act V x) = V * Q x * Vᵀ) {k : ℕ}
    (hk : 32 ≤ k) (hkd : k ≤ d) :
    colLaw d {x | BadV Q k x} ≤ ENNReal.ofReal (16 * Real.exp (-k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  obtain ⟨I, hIm, hI, hIle⟩ := avg_fun (R := 4 * k) hd hQ hQe (by positivity) (cV * √(d / k))
  set a : ℝ := 2600 * (cV * √(d / k)) ^ 2 * (4 * k) ^ 2 / d with had
  have ha : a = 41600 / 1806250000 * k := by
    rw [had, mul_pow, Real.sq_sqrt (by positivity), cV]; field_simp; norm_num
  have h1 : ∫⁻ x, I x ∂colLaw d ≤ 4 * ex k := by
    refine hIle.trans ?_
    have e : ∀ x : Fin d → Fin d → ℝ, 2 * ex (a * (‖sig d ⊙ wmat x‖ ^ 2 + 25))
        = 2 * ex (25 * a) * ex (a * ‖sig d ⊙ wmat x‖ ^ 2) := by
      intro x; rw [mul_assoc, ← ex_add]; congr 2; ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) (ex_ne_top _))]
    have h2 := sig_sq_mgf (d := d) (by omega) (a := a) (by rw [ha]; positivity) (by rw [ha]; linarith)
    calc _ ≤ 2 * ex (25 * a) * (2 * ex (43008 * a)) := mul_le_mul_right h2 _
      _ = 4 * ex (43033 * a) := by
          rw [show (43033 : ℝ) * a = 25 * a + 43008 * a by ring, ex_add]
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]; ring
      _ ≤ _ := by
          refine mul_le_mul_right (ex_mono ?_) _
          rw [ha]; linarith
  have h2 : 1 / 4 * ex (2 * k) * colLaw d {x | BadV Q k x} ≤ 4 * ex k := by
    refine le_trans (mul_le_mul_right (measure_mono fun x hx => ?_) _)
      ((mul_meas_ge_le_lintegral hIm (1 / 4 * ex (2 * k))).trans h1)
    change 1 / 4 * ex (2 * k) ≤ I x
    rw [hI x hx.1]
    exact badV_lower (by omega) hk hx
  have h3 : (4 * ex (-(2 * k))) * (1 / 4 * ex (2 * k)) = 1 := by
    calc _ = (4 * (1 / 4)) * (ex (-(2 * k)) * ex (2 * k)) := by ring
      _ = 1 := by
        rw [← ex_add, neg_add_cancel, ex_zero, mul_one, one_div,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  calc colLaw d {x | BadV Q k x}
      = (4 * ex (-(2 * k))) * (1 / 4 * ex (2 * k) * colLaw d {x | BadV Q k x}) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ (4 * ex (-(2 * k))) * (4 * ex k) := mul_le_mul_right h2 _
    _ = 16 * ex (-k) := by
        rw [show -(k : ℝ) = -(2 * k) + k by ring, ex_add, show (16 : ℝ≥0∞) = 4 * 4 by norm_num]; ring
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ex]

end B301

#print axioms B301.badV_tail
