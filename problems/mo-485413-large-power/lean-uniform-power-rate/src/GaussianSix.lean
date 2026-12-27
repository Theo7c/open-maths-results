/-
Gaussian consequences for `../uniform-power-rate-20261227.md`:
* section 6 with (E1) proved, so that only the gap condition (G6) and `0 < g₁ ≤ 1/20` stay assumed;
* (G4) and (G5) with slightly different constants (`d⁻⁸` for `d⁻⁵`, index 75 for index 40).
This is not the uniform power rate theorem.
-/
import Mathlib
import SectionSix
import GaussianE2Full

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The gap condition used here in place of the paper's (G6); `17860 = 8·47² + 4·47`. -/
def EventGap (k₁ k₂ : Fin d) (X : Mat) : Prop :=
  gEig ((1 / √d : ℝ) • X) k₁ < gEig ((1 / √d : ℝ) • X) k₂ ∧
    2 * 10 ^ 7 * (gEig ((1 / √d : ℝ) • X) k₁ * (17860 * fro (zPert ((1 / √d : ℝ) • X))))
      * ∑ k, gEig ((1 / √d : ℝ) • X) k₁ / gEig ((1 / √d : ℝ) • X) k
        ≤ 1 - gEig ((1 / √d : ℝ) • X) k₁ / gEig ((1 / √d : ℝ) • X) k₂

/-- **Section 6 for Gaussian matrices.** Outside probability `5 exp(-d/200)`: if `X` is
invertible, `0 < g₁ ≤ 1/20` and the gap condition holds, there is no failure at any
`s ≥ 10/g₁` with `d (3/4)^s ≤ 1/8`. -/
theorem gaussian_section_six {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 22000 ≤ d)
    {k₁ k₂ : Fin d} (hk₁ : (k₁ : ℕ) = 0) (hk₂ : (k₂ : ℕ) = 1) :
    P {ω | ¬ (IsUnit (X ω).det → 0 < gEig ((1 / √d : ℝ) • X ω) k₁ →
        gEig ((1 / √d : ℝ) • X ω) k₁ ≤ 1 / 20 → EventGap k₁ k₂ (X ω) →
        ∀ s : ℕ, 10 ≤ s * gEig ((1 / √d : ℝ) • X ω) k₁ → d * (3 / 4 : ℝ) ^ s ≤ 1 / 8 →
          frobSq (projProduct (X ω) ^ s) < (projProduct (X ω) ^ s).trace)}
      ≤ ENNReal.ofReal (5 * Real.exp (-(d / 200 : ℝ))) := by
  refine (measure_mono (Set.ofPred_subset_ofPred.2 fun ω hω hE => hω ?_)).trans (gaussian_E1 hX hd)
  intro hdet h0 h1 hG
  have hc : (1 / √d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  refine paper_section_six (X ω) hc (C₀ := 41) hdet (fun i => (hE.2.2 i).1) hE.1 hE.2.1
    hk₁ hk₂ h0 h1 hG.1 ?_
  have e : (8 * (6 + 41 : ℝ) ^ 2 + 4 * (6 + 41)) = 17860 := by norm_num
  rw [e]
  exact hG.2

/-- One eigenvalue of `W`: `P(g_k < t⁴ k² / (4 e⁸ d²)) ≤ t^k` (`k` is `(k : ℕ) + 1` below). -/
theorem gaussian_single_eig {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 0 < d) (k : Fin d)
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) :
    P {ω | gEig ((1 / √d : ℝ) • X ω) k
        < t ^ 4 / (4 * Real.exp 8) * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2}
      ≤ ENNReal.ofReal (t ^ ((k : ℕ) + 1)) := by
  have h := gaussian_transfer hX fun Y : Mat =>
    t ^ 4 / (4 * Real.exp 8) * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2 ≤ gEig ((1 / √d : ℝ) • Y) k
  simp only [not_le] at h
  exact h.trans (single_eig_prob hd k ht0 ht)

/-- **(G4), other exponent**: `g₁ ≥ 1/(4e⁸ d⁸)` outside probability `d^(-3/2)`. -/
theorem gaussian_G4 {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 0 < d) {k : Fin d}
    (hk : (k : ℕ) = 0) :
    P {ω | gEig ((1 / √d : ℝ) • X ω) k < 1 / (4 * Real.exp 8 * (d : ℝ) ^ 8)}
      ≤ ENNReal.ofReal ((d : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := gaussian_single_eig hX hd k (t := (d : ℝ) ^ (-(3 / 2) : ℝ)) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num))
  have e : ((d : ℝ) ^ (-(3 / 2) : ℝ)) ^ 4 = ((d : ℝ) ^ 6)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le]
    norm_num
  rw [e, hk, zero_add, pow_one] at h
  have e2 : ((d : ℝ) ^ 6)⁻¹ / (4 * Real.exp 8) * (((0 : ℕ) : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2
      = 1 / (4 * Real.exp 8 * (d : ℝ) ^ 8) := by
    have := Real.exp_pos 8
    field_simp
    norm_num
  rw [e2] at h
  exact h

/-- **(G5), index 75 in place of 40**: `g₇₅ ≥ 75² d^(-2/25)/(4e⁸ d²)` outside probability
`d^(-3/2)`. For large `d` this exceeds `d^(-1/10)/s_* = d^(-1/10) (log d)²/(c_* d²)`. -/
theorem gaussian_G5 {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 0 < d) {k : Fin d}
    (hk : (k : ℕ) = 74) :
    P {ω | gEig ((1 / √d : ℝ) • X ω) k
        < (d : ℝ) ^ (-(2 / 25) : ℝ) / (4 * Real.exp 8) * 75 ^ 2 / (d : ℝ) ^ 2}
      ≤ ENNReal.ofReal ((d : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := gaussian_single_eig hX hd k (t := (d : ℝ) ^ (-(1 / 50) : ℝ)) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num))
  have e : ((d : ℝ) ^ (-(1 / 50) : ℝ)) ^ 4 = (d : ℝ) ^ (-(2 / 25) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
  have e' : ((d : ℝ) ^ (-(1 / 50) : ℝ)) ^ 75 = (d : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
  have e3 : ((k : ℕ) : ℝ) + 1 = 75 := by rw [hk]; norm_num
  rw [e, e3, hk, e'] at h
  exact h

end B301

#print axioms B301.gaussian_section_six
#print axioms B301.gaussian_single_eig
#print axioms B301.gaussian_G4
#print axioms B301.gaussian_G5
