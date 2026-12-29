import RUBIN55.CapUpper
import RUBIN55.CapLower

/-! Fourth step: the curve has capacity exactly one. Not Problem 5.5. See PROBE.md. -/

open Set

namespace RUBIN55

theorem capOne : CapOne := by
  intro c K ψ hf hb hc hd hi
  refine le_antisymm (cap_le_one (c := c) (B := 1 + |K|) ?_ ?_ ?_) (one_le_cap K ψ hb hc hd hi)
  · rintro _ ⟨w, hw, rfl⟩
    have hw1 : ‖w‖ = 1 := hw
    exact ⟨w ^ 2, by simp [hw1], hf w hw1.ge⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hw1 : ‖w‖ = 1 := hw
    have h := hb w hw1.ge
    rw [hw1, div_one] at h
    calc ‖ψ w‖ = ‖w + (ψ w - w)‖ := by congr 1; ring
      _ ≤ ‖w‖ + ‖ψ w - w‖ := norm_add_le _ _
      _ ≤ 1 + |K| := by rw [hw1]; linarith [le_abs_self K]
  · linarith [abs_nonneg K]

end RUBIN55

#print axioms RUBIN55.capOne
