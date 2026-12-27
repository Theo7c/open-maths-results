/-
Section 6 of the note with its gap condition (G6) proved: for Gaussian `X`, outside probability
`C/d` there is no failure at ANY `s ≥ 10/g₁`. Only this range of `s` is covered; the ranges below
`10/g₁` (sections 4, 5, 7 of the note) are not, so this is NOT the uniform power rate theorem.
-/
import GapEvent

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `d (3/4)^s ≤ 1/8` once `s ≥ 10/g₁`, `g₁ ≤ 72/√d` and `d ≥ 10⁹`. -/
lemma pow_small {d s : ℕ} (hd : 10 ^ 9 ≤ d) {g : ℝ} (hg : g ≤ 72 / √d) (hs : 10 ≤ s * g) :
    d * (3 / 4 : ℝ) ^ s ≤ 1 / 8 := by
  have hd9 : (10 : ℝ) ^ 9 ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith [show (0 : ℝ) < 10 ^ 9 by norm_num]
  have hr : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
  have h1 : 5 * √(d : ℝ) / 36 ≤ s := by
    have h2 : (10 : ℝ) ≤ s * (72 / √d) := hs.trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg s))
    rw [← mul_div_assoc, le_div_iff₀ hr] at h2
    linarith
  have h3 : (3 / 4 : ℝ) ^ s ≤ Real.exp (-(5 * √(d : ℝ) / 144)) := by
    have h4 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4) : ℝ)
      linarith
    refine (pow_le_pow_left₀ (by norm_num) h4 s).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have h5 := Real.pow_div_factorial_le_exp (5 * √(d : ℝ) / 144) (by positivity) 4
  have h6 : (5 * √(d : ℝ) / 144) ^ 4 = 625 / 429981696 * (d : ℝ) ^ 2 := by
    have : √(d : ℝ) ^ 4 = (d : ℝ) ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hd0.le]
    rw [div_pow, mul_pow, this]; ring
  have h7 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h6, h7] at h5
  have h8 : 8 * (d : ℝ) ≤ Real.exp (5 * √(d : ℝ) / 144) := by
    refine le_trans ?_ h5
    nlinarith
  rw [Real.exp_neg] at h3
  have h9 : 0 < Real.exp (5 * √(d : ℝ) / 144) := Real.exp_pos _
  calc (d : ℝ) * (3 / 4 : ℝ) ^ s ≤ d * (Real.exp (5 * √(d : ℝ) / 144))⁻¹ :=
        mul_le_mul_of_nonneg_left h3 hd0.le
    _ ≤ 1 / 8 := by
        rw [← div_eq_mul_inv, div_le_iff₀ h9]; linarith

/-- **Section 6 for the Gaussian matrix, no condition left.** For every `d ≥ 2`: outside
probability `C/d` one has `g₁ > 0` and `‖A^s‖_F² < tr A^s` for EVERY `s ≥ 10/g₁`, on the same `X`. -/
theorem gaussian_section_six_prob {d : ℕ} {X : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsGaussianMatrix X P) (hd : 2 ≤ d) {k₁ : Fin d} (hk₁ : (k₁ : ℕ) = 0) :
    P {ω | ¬ (0 < gEig ((1 / √d : ℝ) • X ω) k₁ ∧
        ∀ s : ℕ, 10 ≤ s * gEig ((1 / √d : ℝ) • X ω) k₁ →
          frobSq (projProduct (X ω) ^ s) < (projProduct (X ω) ^ s).trace)}
      ≤ ENNReal.ofReal ((cGap + 10 ^ 9) / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc : 0 < cGap := by unfold cGap; positivity
  rcases lt_or_ge d (10 ^ 9) with hsm | hbig
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((one_le_div hd0).2 ?_)
    have : (d : ℝ) ≤ 10 ^ 9 := by exact_mod_cast hsm.le
    linarith
  have hd9 : (10 : ℝ) ^ 9 ≤ d := by exact_mod_cast hbig
  let k₂ : Fin d := ⟨1, by omega⟩
  have hk₂ : (k₂ : ℕ) = 1 := rfl
  have h1 := gaussian_gapGood hX (by omega) hk₁ hk₂
  have h2 := gaussian_section_six hX (by omega) hk₁ hk₂
  refine (measure_mono (t := {ω | ¬ GapGood k₁ k₂ ((1 / √d : ℝ) • X ω)} ∪ _) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  · intro ω hω
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    have hG := not_not.1 hc.1
    have hS := not_not.1 hc.2
    refine hω ⟨hG.1, fun s hs => ?_⟩
    have hg1 : gEig ((1 / √d : ℝ) • X ω) k₁ ≤ 72 / √d := hG.2.1.le.trans hG.2.2.1
    have hr : (1440 : ℝ) ≤ √d := Real.le_sqrt_of_sq_le (by linarith)
    have hcne : (1 / √d : ℝ) ≠ 0 := by positivity
    have hdet : IsUnit (X ω).det := by
      have := isUnit_det_of_gEig hk₁ hG.1
      rw [det_smul] at this
      exact isUnit_of_mul_isUnit_right this
    refine hS hdet hG.1 (hg1.trans ?_) ⟨hG.2.1, hG.2.2.2⟩ s hs (pow_small hbig hg1 hs)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (-(d / 200 : ℝ)) ≤ 200 / d := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      linarith [Real.add_one_le_exp (d / 200 : ℝ)]
    rw [add_div]
    have h4 : 5 * (200 / (d : ℝ)) ≤ 10 ^ 9 / d := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) hd0.le
    linarith

end B301

#print axioms B301.gaussian_section_six_prob
