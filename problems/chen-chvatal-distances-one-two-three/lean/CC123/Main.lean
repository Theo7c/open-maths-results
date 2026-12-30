import CC123.Tree
import CC123.Pure
import CC123.Small

/-! From nine points on there are at least as many lines as points. -/

namespace CC123
open Finset
variable {V : Type*} [DecidableEq V]

theorem main {d : V → V → ℕ} (h : IsD d) : ∀ {S : Finset V}, 9 ≤ S.card → S.card ≤ L d S := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro h9
    by_contra hcon
    have hfew : L d S < S.card := by omega
    obtain ⟨M, hM⟩ := exists_rich (by omega) hfew
    have c : Ctx d S M := by
      refine ⟨h, h9, hfew, ?_, hM⟩
      intro A hA hlt
      by_cases h9' : 9 ≤ A.card
      · rw [Bt, ite_eq_right (by omega)]
        exact ih A (Finset.ssubset_iff_subset_ne.2 ⟨hA, fun he => by rw [he] at hlt; omega⟩) h9'
      · rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
          A.card = 6 ∨ A.card = 7 ∨ A.card = 8) with e | e | e | e | e | e | e | e | e <;> rw [e]
        · exact Nat.zero_le _
        · exact Nat.zero_le _
        · exact L_two (by omega)
        · exact L_two (by omega)
        · exact L_two (by omega)
        · exact L_five h (by omega)
        · exact L_five h (by omega)
        · exact L_seven h (by omega)
        · exact L_seven h (by omega)
    refine pure_case c fun x hx y hy z hz hxy hxz h1 h2 => ?_
    by_contra hyz
    exact no_fork c hx hy hz hxy hxz hyz h1 h2

end CC123
