/-
Lemma 1's proved events put into (3d), (3e), Lemma 3 and Corollary 4 of
`../uniform-in-s-theorem-v2-20261226.md`.  (3d) and (3e) then hold with no event assumed;
Lemma 3 and Corollary 4 still ASSUME (E3).  This is NOT the uniform or the rate theorem.
-/
import Mathlib
import GaussianE2Full
import Comparison

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma scale_ne_zero (hd : 0 < d) : (1 / √d : ℝ) ≠ 0 := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-- **(3d) and (3e) for Gaussian matrices, no event assumed**: outside probability
`5 exp(-d/200)`, for all `m ≥ 0` and `h > 0` at once. -/
theorem gaussian_decay {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 22000 ≤ d) :
    P {ω | ¬ ∀ m : ℕ,
        ((m : ℝ) + 1) * ‖projProduct (X ω) ^ m * (1 - projProduct (X ω))‖ ≤ 47 ∧
        ((m : ℝ) + 1) * ‖projProduct (X ω) ^ m * ((1 / √d : ℝ) • X ω)‖ ^ 2 ≤ 47 ^ 3 ∧
        ∀ h : ℝ, 0 < h →
          ‖projProduct (X ω) ^ m * (1 - lowProj ((1 / √d : ℝ) • X ω)ᵀ (1 / h))‖
            ≤ √(47 ^ 3 * h / ((m : ℝ) + 1)) ∧
          ‖symA ((1 / √d : ℝ) • X ω)ᵀ ^ m * (1 - lowProj ((1 / √d : ℝ) • X ω)ᵀ (1 / h))‖
            ≤ √(47 ^ 3 * h / ((m : ℝ) + 1))}
      ≤ ENNReal.ofReal (5 * Real.exp (-(d / 200 : ℝ))) := by
  refine (measure_mono (Set.ofPred_subset_ofPred.2 fun ω hω hE => hω fun m => ?_)).trans
    (gaussian_E1 hX hd)
  have h := paper_decay (X ω) (scale_ne_zero (by omega)) (fun i => (hE.2.2 i).1) hE.1 hE.2.1 m
  rw [show (6 : ℝ) + 41 = 47 by norm_num] at h
  exact h

/-- **Lemma 3 and Corollary 4 for Gaussian matrices, assuming only (E3).**  Outside probability
`5 exp(-d/200) + ε`, whenever (E3) holds with some constant `K₃`, both hold for all `s`. -/
theorem gaussian_comparison_of_E3 {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 22000 ≤ d)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    P {ω | ¬ ∀ K₃ : ℝ, 0 ≤ K₃ → EventE3 ((1 / √d : ℝ) • X ω) K₃ →
        let c := ε ^ 4 / (64 * Real.exp 8)
        let a : Fin d → ℝ := fun k =>
          (1 - gEig ((1 / √d : ℝ) • X ω) k) / (1 + gEig ((1 / √d : ℝ) • X ω) k)
        (∀ s : ℕ, 1 ≤ s → ‖projProduct (X ω) ^ s - symA ((1 / √d : ℝ) • X ω)ᵀ ^ s‖
          ≤ theta d 0 c 41 K₃ s) ∧
        ∀ s : ℕ, 4 ≤ s →
          |(projProduct (X ω) ^ s).trace - ∑ k, a k ^ s|
            ≤ 2 * theta d 0 c 41 K₃ (s / 2) * (6 * √2 * 47 / √c * (d / √s)) ∧
          |frobSq (projProduct (X ω) ^ s) - ∑ k, a k ^ (2 * s)|
            ≤ 4 * theta d 0 c 41 K₃ (s / 2) * (6 * √2 * 47 / √c * (d / √s))}
      ≤ ENNReal.ofReal (5 * Real.exp (-(d / 200 : ℝ)) + ε) := by
  rw [ENNReal.ofReal_add (by positivity) hε.le]
  refine (measure_mono (t := {ω | ¬ EventE1 41 (X ω)}
      ∪ {ω | ¬ EventE2 0 (ε ^ 4 / (64 * Real.exp 8)) (X ω)}) fun ω hω => ?_).trans
    ((measure_union_le _ _).trans
      (add_le_add (gaussian_E1 hX hd) (gaussian_E2_full hX (by omega) hε hε1)))
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
  obtain ⟨h1, h2⟩ := hn
  refine hω fun K₃ hK₃ hE3 => ?_
  have hc := scale_ne_zero (d := d) (by omega)
  have hc₁ : 0 < ε ^ 4 / (64 * Real.exp 8) := by positivity
  refine ⟨fun s hs => paper_lemma3 (X ω) hc le_rfl hc₁ hK₃ (fun i => (h1.2.2 i).1) h1.1 h1.2.1
    h2 hE3 hs, fun s hs => ?_⟩
  have h := paper_corollary4 (X ω) hc le_rfl hc₁ hK₃ (fun i => (h1.2.2 i).1) h1.1 h1.2.1 h2 hE3 hs
  simp only [mul_zero, zero_add, show (6 : ℝ) + 41 = 47 by norm_num] at h
  exact h

end B301

#print axioms B301.gaussian_decay
#print axioms B301.gaussian_comparison_of_E3
