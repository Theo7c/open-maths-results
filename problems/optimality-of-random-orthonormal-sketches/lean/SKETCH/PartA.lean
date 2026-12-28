import SKETCH.PartA2

/-! Conjecture 7.1(a): sketch-and-solve. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix Filter
open scoped ENNReal Topology

namespace SKETCH
set_option linter.unusedSectionVars false

/-- Conjecture 7.1(a) is true. -/
theorem sketchAndSolveOptimal (𝕜 : Type) [RCLike 𝕜] : SketchAndSolveOptimal 𝕜 := by
  intro n l r d p hln hrl hrd hp Θ _ P _ Ω hΩ _ ALG hA
  obtain ⟨m, rfl⟩ : ∃ m, n = r + m := ⟨n - r, by omega⟩
  have hm : 0 < m := by omega
  obtain ⟨J, hJ⟩ := exists_iso (𝕜 := 𝕜) (ι := Fin (r + m)) (κ := Fin r ⊕ Fin m) (by simp)
  obtain ⟨K, hK⟩ := exists_iso (𝕜 := 𝕜) (ι := Fin d) (κ := Fin r) (by simpa using hrd)
  let p₀ : Fin p := ⟨0, hp⟩
  set s := ⨆ (A : Matrix (Fin (r + m)) (Fin d) 𝕜) (B : Matrix (Fin (r + m)) (Fin p) 𝕜)
      (_ : A.rank = r) (_ : ∀ X : Matrix (Fin d) (Fin p) 𝕜, A * X ≠ B),
      (∫⁻ θ, ENNReal.ofReal
        (frobSq (B - A * ALG θ ((Ω θ)ᴴ * A) ((Ω θ)ᴴ * B))) ∂P) / ENNReal.ofReal (lsq A B) with hs
  by_cases hstop : s = ∞
  · rw [hstop]; exact le_top
  have hone : ∀ j x, ∫⁻ θ, lossA J K p₀ Ω ALG j (θ, x) ∂P ≤ s := by
    intro j x
    have h1 : (∫⁻ θ, lossA J K p₀ Ω ALG j (θ, x) ∂P) /
        ENNReal.ofReal (lsq (AA J K x.1) (BB J p₀ j x)) ≤ s :=
      le_iSup₂_of_le (AA J K x.1) (BB J p₀ j x) (le_iSup₂_of_le (AA_rank hJ hK x.1)
        (AA_ne p₀ hJ j x) le_rfl)
    rw [ENNReal.div_le_iff_le_mul (Or.inr hstop) (Or.inl ENNReal.ofReal_ne_top)] at h1
    refine h1.trans ?_
    calc _ ≤ s * 1 := by
          refine mul_le_mul_right ?_ _
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (lsq_le_one p₀ hJ hK j x)
      _ = s := mul_one s
  have key := bayes P (priorA 𝕜 r m) (fun _ t => ∑ j, lossA J K p₀ Ω ALG j t)
    (fun _ => Finset.measurable_sum _ fun j _ => lossA_meas J K p₀ Ω ALG hΩ hA j)
    (m * s) _ (fun _ x => by
      rw [lintegral_finsetSum (f := fun j θ => lossA J K p₀ Ω ALG j (θ, x)) _ fun j _ =>
        (lossA_meas J K p₀ Ω ALG hΩ hA j).comp measurable_prodMk_right]
      calc _ ≤ ∑ _j : Fin m, s := Finset.sum_le_sum fun j _ => hone j x
        _ = m * s := by simp)
    (coreA J K p₀ Ω ALG hJ rfl hrl hln hΩ hA)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hαl : (r : ℝ) + alpha 𝕜 < l := by exact_mod_cast hrl
  have e : (m + r * ((r + m : ℕ) - l) / (l - r - alpha 𝕜) : ℝ) =
      m * (1 + (((r + m : ℕ) - l : ℝ) / ((r + m : ℕ) - r)) * (r / (l - r - alpha 𝕜))) := by
    have : (l : ℝ) - r - alpha 𝕜 ≠ 0 := by linarith
    push_cast
    rw [show (r + m - r : ℝ) = m by ring]
    field_simp
  rw [e, ENNReal.ofReal_mul hm'.le, ENNReal.ofReal_natCast] at key
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hm.ne') (by simp)).1 key

end SKETCH
