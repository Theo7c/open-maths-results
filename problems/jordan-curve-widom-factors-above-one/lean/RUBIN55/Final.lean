import Mathlib

/-! The final target for Problem 5.5 of arXiv:2411.14175v2: "Does there exist a Jordan curve E such
that liminf W_n(E) > 1?" Statement only, not proved. See PROBE.md. -/

open Set Filter MeasureTheory Polynomial

namespace RUBIN55

/-- Logarithmic capacity of a compact set `E`: `exp (- inf_μ I(μ))` over Borel probability measures
`μ` on `E`, where `I(μ) = ∬ log (1 / |z - w|) dμ dμ`, possibly `+∞`. The kernel is cut off at
`|z - w| = e^{-M}` and the infimum over `M` is the limit (monotone convergence), so that a
divergent energy gives `0` and not a junk value. -/
noncomputable def cap (E : Set ℂ) : ENNReal :=
  ⨆ (μ : Measure ℂ) (_ : IsProbabilityMeasure μ) (_ : μ Eᶜ = 0), ⨅ M : ℕ,
    ENNReal.ofReal (Real.exp (∫ z, ∫ w, Real.log (max ‖z - w‖ (Real.exp (-(M : ℝ)))) ∂μ ∂μ))

/-- `‖T_n‖_E`: the least sup norm on `E` of a monic polynomial of degree `n`. -/
noncomputable def chebNorm (n : ℕ) (E : Set ℂ) : ENNReal :=
  ⨅ (P : ℂ[X]) (_ : P.Monic) (_ : P.natDegree = n), ⨆ z ∈ E, ‖P.eval z‖ₑ

/-- The Widom factor `W_n(E) = ‖T_n‖_E / Cap(E)^n`. -/
noncomputable def widom (n : ℕ) (E : Set ℂ) : ENNReal := chebNorm n E / cap E ^ n

/-- Problem 5.5, answered yes. The curve is `γ(circle)`, and its capacity is stated to be positive
and finite so that no quotient above is a convention. -/
def Problem55 : Prop :=
  ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
    cap (range γ) ≠ 0 ∧ cap (range γ) ≠ ⊤ ∧
    1 < liminf (fun n => widom n (range γ)) atTop

/-- Sanity check: a point has capacity `0`. -/
example (a : ℂ) : cap {a} = 0 := by
  simp only [cap, ENNReal.iSup_eq_zero]
  intro μ _ hμ
  have hae : ∀ᵐ z ∂μ, z = a := by
    rw [ae_iff]; exact hμ
  have hI : ∀ M : ℕ,
      (∫ z, ∫ w, Real.log (max ‖z - w‖ (Real.exp (-(M : ℝ)))) ∂μ ∂μ) = -(M : ℝ) := fun M => by
    have h1 : ∀ z, (∫ w, Real.log (max ‖z - w‖ (Real.exp (-(M : ℝ)))) ∂μ)
        = Real.log (max ‖z - a‖ (Real.exp (-(M : ℝ)))) := fun z => by
      refine (integral_congr_ae (g := fun _ => Real.log (max ‖z - a‖ (Real.exp (-(M : ℝ)))))
        (hae.mono fun w hw => by simp only [hw])).trans (by simp)
    simp only [h1]
    refine (integral_congr_ae (g := fun _ => -(M : ℝ)) (hae.mono fun z hz => ?_)).trans (by simp)
    simp [hz, max_eq_right (Real.exp_pos _).le]
  simp only [hI]
  have ht : Tendsto (fun M : ℕ => ENNReal.ofReal (Real.exp (-(M : ℝ)))) atTop (nhds 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using this
  exact le_antisymm (ge_of_tendsto' ht fun M => iInf_le _ M) bot_le

/-- Sanity check: `‖T_0‖ = 1` on a nonempty set. -/
example (E : Set ℂ) (hE : E.Nonempty) : chebNorm 0 E = 1 := by
  apply le_antisymm
  · refine iInf₂_le_of_le 1 monic_one (iInf_le_of_le natDegree_one ?_)
    simp
  · refine le_iInf₂ fun P hP => le_iInf fun h0 => ?_
    obtain ⟨z, hz⟩ := hE
    refine le_iSup₂_of_le z hz ?_
    rw [hP.natDegree_eq_zero.1 h0]; simp

end RUBIN55
