import FGBIWB.Transport
import BIWB7.Density
import BIWB7.Magnus
import BIWB7.FreeConj
import BIWB7.Lemma1

namespace FGBIWB
open BIWB7

/-- **Theorem.** Let `T` be the rooted tree in which every vertex of level `n` has the same finite
number `d n ≥ 2` of children. Three automorphisms of `T` generate a biorderable weakly branch group. -/
theorem exists_three_generators (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n) :
    ∃ g : Fin 3 → AutT d, Biorderable (Subgroup.closure (Set.range g)) ∧
      WeaklyBranch (Subgroup.closure (Set.range g)) :=
  target_of (lemma1_of_density density) freeConj lemma4 d hd

/-- There is a finitely generated biorderable weakly branch group on every such tree. -/
theorem exists_fg_biorderable_weaklyBranch (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n) :
    ∃ G : Subgroup (AutT d), G.FG ∧ Biorderable G ∧ WeaklyBranch G :=
  fg_of_target exists_three_generators d hd

end FGBIWB

#print axioms FGBIWB.exists_three_generators
#print axioms FGBIWB.exists_fg_biorderable_weaklyBranch
