import TRACE216.Part1
import TRACE216.Part2
import TRACE216.Loc2

/-! Both parts of Question 2.16 of arXiv:2005.02263v2 have the answer no. -/

namespace TRACE216

open R2 in
theorem not_yes2 : ¬ Yes2.{0} := by
  intro H
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (PowerSeries ℚ)
  have : IsLocalRing (R2 t) := isLocal_of_aug aug ht aug_nil
  have : IsNoetherianRing (R2 t) := IsNoetherianRing.of_finite (PowerSeries ℚ) _
  obtain ⟨T, _, _, hT, h⟩ := H (R2 t) 1 0 (Om (PowerSeries ℚ) (R2 t)) (by rw [dim_one aug ht]; rfl)
    (isCM_aug aug ht) (canonical aug ht) (by rw [codim ht.ne_zero]; rfl)
  have h1 : (X : R2 t) ∈ annExt (R2 t) T (R2 t) (0 + 1) :=
    trans_kill hT X (ker_kill ht.ne_zero)
  rw [← h] at h1
  have h2 : t ∣ (X : R2 t).b := (R2.trace_le h1).2
  exact ht.not_isUnit (isUnit_of_dvd_one h2)

theorem fullStatement : FullStatement := ⟨not_yes1, not_yes2⟩

end TRACE216
#print axioms TRACE216.not_yes1
#print axioms TRACE216.not_yes2
#print axioms TRACE216.fullStatement
