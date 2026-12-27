import TStarSupport

/-! Sanity checks: the definitions are not accidentally empty or misnormalised.
The unit ball satisfies `Setting` with `D = 1`; the sphere measure has mass `4π`. -/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section
namespace TStar

lemma supp_ball {u : E3} (hu : ‖u‖ = 1) : supp (closedBall 0 1) u = 1 := by
  apply le_antisymm
  · refine csSup_le ⟨_, 0, by simp, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    refine (real_inner_le_norm y u).trans ?_
    rw [hu, mul_one]; simpa using hy
  · refine le_csSup ((isCompact_closedBall _ _).image (by fun_prop)).bddAbove ⟨u, by simp [hu], ?_⟩
    simp [hu]

theorem setting_ball {u0 u1 : E3} (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (lam : ℝ) :
    Setting (closedBall 0 1) lam 1 (cap (closedBall 0 1) u0 lam) u0 u1 where
  convex := convex_closedBall _ _
  compact := isCompact_closedBall _ _
  nonempty := ⟨0, by simp⟩
  symm y hy := by simpa using hy
  inertia _ hq := ball_quad hq
  caps u hu := by
    rw [supp_ball hu, mul_one]; unfold cap; rw [cap_volume hu, cap_volume h0]
  norm_u0 := h0
  norm_u1 := h1
  supp_min u hu := (supp_ball hu).ge
  supp_max u hu := (supp_ball hu).le
  supp_u0 := supp_ball h0
  supp_u1 := supp_ball h1

theorem sigma_mass : sigma.real univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp [ENNReal.toReal_ofReal (show (0 : ℝ) ≤ Real.pi * (4 / 3) by positivity), mul_div_assoc]
  ring

end TStar

#print axioms TStar.setting_ball
#print axioms TStar.sigma_mass
