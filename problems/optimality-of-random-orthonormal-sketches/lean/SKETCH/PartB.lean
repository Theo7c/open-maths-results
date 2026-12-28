import SKETCH.PartB2

/-! Conjecture 7.1(b): randomized SVD. -/

open MeasureTheory Module Matrix Filter
open scoped ENNReal Topology

namespace SKETCH

/-- Conjecture 7.1(b) is true. -/
theorem randomizedSVDOptimal (𝕜 : Type) [RCLike 𝕜] : RandomizedSVDOptimal 𝕜 := by
  intro n l r q d hql hlr hrn hrd Θ _ P _ Ω hΩ _ ALG hA
  obtain ⟨m, rfl⟩ : ∃ m, r = q + m := ⟨r - q, by omega⟩
  have hm : 0 < m := by omega
  obtain ⟨J, hJ⟩ := exists_iso (𝕜 := 𝕜) (ι := Fin d) (κ := Fin q ⊕ Fin m) (by simpa using hrd)
  obtain ⟨K, hK⟩ := exists_iso (𝕜 := 𝕜) (ι := Fin n) (κ := Fin q ⊕ Fin m) (by simpa using hrn)
  set s := ⨆ (A : Matrix (Fin d) (Fin n) 𝕜) (_ : A.rank = q + m),
      (∫⁻ θ, ENNReal.ofReal
        (frobSq (A - ALG θ (A * Ω θ) (Aᴴ * A * Ω θ))) ∂P) / ENNReal.ofReal (tailSq q A) with hs
  by_cases hstop : s = ∞
  · rw [hstop]; exact le_top
  have hone : ∀ (k : ℕ) (x : XB 𝕜 q m),
      ∫⁻ θ, lossB J K Ω ALG ((k : 𝕜) + 1) (θ, x) ∂P ≤ m * s := by
    intro k x
    have h1 : (∫⁻ θ, lossB J K Ω ALG ((k : 𝕜) + 1) (θ, x) ∂P) /
        ENNReal.ofReal (tailSq q (AM J K ((k : 𝕜) + 1) x.1 x.2)) ≤ s :=
      le_iSup₂_of_le (AM J K ((k : 𝕜) + 1) x.1 x.2)
        (AM_rank hJ hK (Nat.cast_add_one_ne_zero k) x.1 x.2) le_rfl
    rw [ENNReal.div_le_iff_le_mul (Or.inr hstop) (Or.inl ENNReal.ofReal_ne_top)] at h1
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (AM_tail hJ hK _ _ _)
  have key := bayes P (fun _ : ℕ => (haarU 𝕜 (Fin q ⊕ Fin m)).prod (haarU 𝕜 (Fin q ⊕ Fin m)))
    (fun k t => lossB J K Ω ALG ((k : 𝕜) + 1) t) (fun k => lossB_meas J K Ω ALG hΩ hA _)
    (m * s) _ hone (coreB J K Ω ALG hJ hK hql hlr hΩ hA)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hαl : (q : ℝ) + alpha 𝕜 < l := by exact_mod_cast hql
  have e : ((q + m - l) + q * (q + m - l) / (l - q - alpha 𝕜) : ℝ) =
      m * ((((q + m : ℕ) - l : ℝ) / ((q + m : ℕ) - q)) * (1 + q / (l - q - alpha 𝕜))) := by
    have : (l : ℝ) - q - alpha 𝕜 ≠ 0 := by linarith
    push_cast
    rw [show (q + m - q : ℝ) = m by ring]
    field_simp
  rw [e, ENNReal.ofReal_mul hm'.le, ENNReal.ofReal_natCast] at key
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hm.ne') (by simp)).1 key

end SKETCH
