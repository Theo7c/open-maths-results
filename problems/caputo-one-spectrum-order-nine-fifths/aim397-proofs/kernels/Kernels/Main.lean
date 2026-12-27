import Kernels.Line
import Kernels.Series

/-! The two sections in one place: Lemma 1.1 at `α = 9/5` and Lemma 3.1 as written. -/

open MeasureTheory Set Filter Topology

namespace AIM397.Kernels

open AIM397.Foundations

open AIM397.NonrealZero

/-- **Lemma 1.1**, collected, for every `1 < α < 2` and every potential `q`. -/
theorem lemma_1_1 {α : ℝ} (hα : 1 < α) (hα₂ : α < 2) {q : ℝ → ℝ} (hq : IsPotential q) :
    (∀ (lam : ℂ) (u : ℝ → ℂ), IsSolution α q lam u ↔ ContinuousOn u (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, u x = wK α lam x + cv (eK α lam) (fun t => (q t : ℂ) * u t) x) ∧
    (∀ lam : ℂ, ∃ u : ℝ → ℂ, IsSolution α q lam u ∧
      ∀ v : ℝ → ℂ, IsSolution α q lam v → EqOn v u (Icc 0 1)) ∧
    (∀ D : ℂ → ℂ, IsCharFun α q D →
      (∀ lam : ℂ, HasSum (fun n => fN α q n lam) (D lam)) ∧ Differentiable ℂ D) ∧
    (∀ n, Differentiable ℂ (fN α q n)) ∧
    (∀ lam : ℂ, fN α q 0 lam = wK α lam 1) := by
  refine ⟨fun lam u => lemma_1_1_equiv hα lam hq u, fun lam => ?_, fun D hD =>
    ⟨fun lam => lemma_1_1_series hα hq hα₂ hD lam, char_entire hα hq hα₂ hD⟩,
    fun n => fN_entire hα hq n, fun lam => fN_zero q lam⟩
  obtain ⟨⟨u, hu⟩, huniq⟩ := theorem_A α hα hα₂ q hq lam
  exact ⟨u, hu, fun v hv => huniq v u hv hu⟩

/-- **Lemma 3.1**, as written, with one constant: on `Re P ≥ 1`,
`|N_B(P) - Γ(β) P^{-β}| ≤ C |P|^{-β-1}` and `|N_A(P)| ≤ C |P|^{-β-2}`. -/
theorem lemma_3_1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℂ, 1 ≤ P.re →
    ‖N_B P - (Real.Gamma beta : ℂ) * P ^ (-(beta : ℂ))‖ ≤ C * ‖P‖ ^ (-beta - 1) ∧
      ‖N_A P‖ ≤ C * ‖P‖ ^ (-beta - 2) := by
  obtain ⟨C₁, h1, hB⟩ := N_B_asymp
  obtain ⟨C₂, h2, hA⟩ := N_A_asymp
  have hb : beta = 4 / 5 := by norm_num [beta, alpha]
  refine ⟨max C₁ C₂, le_max_of_le_left h1, fun P hP => ⟨?_, ?_⟩⟩
  · have h := hB P hP
    rw [hb, show (-(4 / 5) - 1 : ℝ) = -(9 / 5) by norm_num]
    push_cast
    exact h.trans (by gcongr; exact le_max_left _ _)
  · rw [hb, show (-(4 / 5) - 2 : ℝ) = -(14 / 5) by norm_num]
    exact (hA P hP).trans (by gcongr; exact le_max_right _ _)

/-- **The line `Re P = γ`**: `γ = 3/2 - δ ∈ (1, 3/2)` with no zero of `N_B` on it, and
Corollary 3.2 there. -/
theorem gamma_line : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
    (∀ P : ℂ, P.re = 3 / 2 - δ → N_B P ≠ 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℂ, P.re = 3 / 2 - δ →
      C⁻¹ * ‖P‖ ^ (-beta) ≤ ‖N_B P‖ ∧ ‖K P‖ ≤ C * ‖P‖ ^ (-2 : ℝ) := by
  obtain ⟨δ, h1, h2, h3⟩ := exists_line
  obtain ⟨C, hC, h⟩ := corollary_3_2 (by linarith : 1 ≤ 3 / 2 - δ) h3
  have hb : -beta = (-(4 / 5) : ℝ) := by norm_num [beta, alpha]
  exact ⟨δ, h1, h2, h3, C, hC, fun P hP => by rw [hb]; exact h P hP⟩

end AIM397.Kernels
