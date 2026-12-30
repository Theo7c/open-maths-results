import Nufft.Main
/-! Axioms used by each main theorem, and a non-vacuity check of the definitions. -/

namespace Nufft

/-- The set of rates is not empty, and the class of proper kernels is inhabited. -/
example : (rates (realBand 1) 1 2).Nonempty :=
  let ⟨c, _, h⟩ := better_rate (σ := 2) (by norm_num); ⟨c, (h 1 one_pos).1⟩

/-- The zero kernel is not proper, so `0 / 0` cannot produce a rate. -/
example : ¬ IsProper (realBand 1) (fun _ => 0) 2 := by
  intro h
  have h1 := h.bandMin_pos
  have h2 : bandMin (realBand 1) (fun _ => 0) ≤ 0 := by
    refine (iInf₂_le (0:ℝ) (by simp [realBand])).trans ?_
    simp [ft]
  exact absurd h1 (not_lt.mpr h2)

end Nufft

#print axioms Nufft.theorem1
#print axioms Nufft.rate_two_lt
#print axioms Nufft.theorem2
#print axioms Nufft.better_rate
#print axioms Nufft.conjecture15_false
#print axioms Nufft.conjecture15_false_int
#print axioms Nufft.trivial_case
