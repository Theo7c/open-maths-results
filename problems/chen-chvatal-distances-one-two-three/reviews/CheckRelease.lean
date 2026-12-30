import CC123.Statement

namespace CC123ReleaseReview

open ChenChvatalConjecture

-- Expand the line definition directly in terms of the three distance equalities.
private def lineSets (X : Type*) [MetricSpace X] : Set (Set X) :=
  {L | ∃ u v : X, u ≠ v ∧ L = {x |
    dist x u + dist u v = dist x v ∨
    dist u x + dist x v = dist u v ∨
    dist u v + dist v x = dist u x}}

example (X : Type*) [MetricSpace X] : metricLines X = lineSets X := rfl

-- Repeated points in the distance equalities include both generating endpoints.
example {X : Type*} [MetricSpace X] (u v : X) :
    u ∈ metricLine u v ∧ v ∈ metricLine u v := by
  constructor <;> (apply Or.inr; apply Or.inl; simp [Between])

example (X : Type*) [MetricSpace X] [Fintype X] (h : 2 ≤ Fintype.card X)
    (hd : ∀ u v : X, dist u v ≠ 0 → dist u v = 1 ∨ dist u v = 2 ∨ dist u v = 3) :
    Set.univ ∈ lineSets X ∨ Fintype.card X ≤ (lineSets X).ncard :=
  chen_chvatal_conjecture.variants.dist_one_two_three X h
    (fun u v huv => hd u v (fun hz => huv (dist_eq_zero.mp hz)))

example (X : Type*) [MetricSpace X] [Fintype X] (h : 9 ≤ Fintype.card X)
    (hd : ∀ u v : X, dist u v ≠ 0 → dist u v = 1 ∨ dist u v = 2 ∨ dist u v = 3) :
    Fintype.card X ≤ (lineSets X).ncard :=
  card_le_ncard_metricLines X h
    (fun u v huv => hd u v (fun hz => huv (dist_eq_zero.mp hz)))

#print axioms ChenChvatalConjecture.chen_chvatal_conjecture.variants.dist_one_two_three
#print axioms ChenChvatalConjecture.card_le_ncard_metricLines
#print axioms CC123.main
#print axioms CC123.small_univ

end CC123ReleaseReview
