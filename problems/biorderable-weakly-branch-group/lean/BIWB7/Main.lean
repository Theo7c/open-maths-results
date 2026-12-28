import BIWB7.Density
import BIWB7.Magnus
import BIWB7.FreeConj
import BIWB7.Lemma1
import BIWB7.StepC
import BIWB7.Final

namespace BIWB7

/-- **Theorem with the two side statements.** The group can be taken countable, biorderable and
weakly branch, and it is neither finitely generated nor branch. -/
theorem exists_biorderable_weaklyBranch_full (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n) :
    ∃ G : Subgroup (AutT d),
      Countable G ∧ Biorderable G ∧ WeaklyBranch G ∧ ¬ G.FG ∧ ¬ Branch G :=
  full_of_step (step_of (lemma1_of_density density) freeConj lemma4) d hd

/-- **Theorem.** Let `T` be the rooted tree in which every vertex of level `n` has the same finite
number `d n ≥ 2` of children. There is a countable, biorderable, weakly branch subgroup of `Aut T`. -/
theorem exists_biorderable_weaklyBranch (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n) :
    ∃ G : Subgroup (AutT d), Countable G ∧ Biorderable G ∧ WeaklyBranch G :=
  let ⟨G, h1, h2, h3, _⟩ := exists_biorderable_weaklyBranch_full d hd
  ⟨G, h1, h2, h3⟩

/-- The binary tree, as a special case. -/
theorem exists_biorderable_weaklyBranch_binary :
    ∃ G : Subgroup (AutT fun _ => 2), Countable G ∧ Biorderable G ∧ WeaklyBranch G :=
  exists_biorderable_weaklyBranch _ fun _ => le_rfl

end BIWB7

#print axioms BIWB7.exists_biorderable_weaklyBranch_full
#print axioms BIWB7.exists_biorderable_weaklyBranch
#print axioms BIWB7.exists_biorderable_weaklyBranch_binary
