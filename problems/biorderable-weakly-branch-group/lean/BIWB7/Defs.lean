import Mathlib

/-! # Statement: rooted trees, their automorphisms, weakly branch and biorderable groups.
Definitions follow section 2.2 of arXiv:2612.40770v1. -/

namespace BIWB7

/-- The spherically homogeneous rooted tree in which every vertex of level `n` has `d n` children:
a vertex of level `n` is the list of the `n` choices leading to it from the root. -/
abbrev Vertex (d : ℕ → ℕ) : Type := Σ n : ℕ, ((i : Fin n) → Fin (d i))

/-- The level (distance to the root). -/
def Vertex.level {d : ℕ → ℕ} (v : Vertex d) : ℕ := v.1

/-- The parent of a vertex (the root is its own parent). -/
def Vertex.parent {d : ℕ → ℕ} : Vertex d → Vertex d
  | ⟨0, u⟩ => ⟨0, u⟩
  | ⟨n + 1, u⟩ => ⟨n, fun i => u i.castSucc⟩

/-- `w` lies in the subtree `T_v`: some iterated parent of `w` is `v`. -/
def Vertex.InSubtree {d : ℕ → ℕ} (v w : Vertex d) : Prop :=
  ∃ k : ℕ, Vertex.parent^[k] w = v

/-- `Aut T`: the bijections of the vertex set that commute with `parent`.
(They fix the root and preserve levels: the root is the only fixed point of `parent`.) -/
def AutT (d : ℕ → ℕ) : Subgroup (Equiv.Perm (Vertex d)) where
  carrier := {f | ∀ v, f v.parent = (f v).parent}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro f g hf hg v
    simp only [Equiv.Perm.mul_apply]
    rw [hg v, hf (g v)]
  inv_mem' := by
    intro f hf v
    apply f.injective
    rw [hf]
    simp

/-- `G` acts transitively on every level. -/
def LevelTransitive {d : ℕ → ℕ} (G : Subgroup (AutT d)) : Prop :=
  ∀ v w : Vertex d, v.level = w.level → ∃ g ∈ G, (g : Equiv.Perm (Vertex d)) v = w

/-- Rigid vertex stabiliser: the elements of `G` that fix every vertex outside `T_v`. -/
def rist {d : ℕ → ℕ} (G : Subgroup (AutT d)) (v : Vertex d) : Subgroup (AutT d) where
  carrier := {g | g ∈ G ∧ ∀ w, ¬ v.InSubtree w → (g : Equiv.Perm (Vertex d)) w = w}
  one_mem' := ⟨G.one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨G.mul_mem hf hg, fun w hw => ?_⟩
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
    rw [hg' w hw, hf' w hw]
  inv_mem' := by
    rintro f ⟨hf, hf'⟩
    refine ⟨G.inv_mem hf, fun w hw => ?_⟩
    rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq, hf' w hw]

/-- Rigid level stabiliser: the (internal direct) product of the `rist G v`, `v` of level `n`. -/
def ristLevel {d : ℕ → ℕ} (G : Subgroup (AutT d)) (n : ℕ) : Subgroup (AutT d) :=
  ⨆ v : {v : Vertex d // v.level = n}, rist G v.1

/-- Weakly branch: level-transitive with all rigid level stabilisers non-trivial. -/
def WeaklyBranch {d : ℕ → ℕ} (G : Subgroup (AutT d)) : Prop :=
  LevelTransitive G ∧ ∀ n, ristLevel G n ≠ ⊥

/-- Branch: level-transitive with all rigid level stabilisers of finite index in `G`. -/
def Branch {d : ℕ → ℕ} (G : Subgroup (AutT d)) : Prop :=
  LevelTransitive G ∧ ∀ n, ((ristLevel G n).subgroupOf G).FiniteIndex

/-- Biorderable: there is a total order invariant under left and right multiplication. -/
def Biorderable (G : Type*) [Group G] : Prop :=
  ∃ _ : LinearOrder G, ∀ a b c : G, a < b → c * a < c * b ∧ a * c < b * c

/-- The theorem to prove. -/
def MainStatement : Prop :=
  ∀ d : ℕ → ℕ, (∀ n, 2 ≤ d n) →
    ∃ G : Subgroup (AutT d), Countable G ∧ Biorderable G ∧ WeaklyBranch G

/-- The theorem together with the two side statements, for one and the same group. -/
def FullStatement : Prop :=
  ∀ d : ℕ → ℕ, (∀ n, 2 ≤ d n) →
    ∃ G : Subgroup (AutT d), Countable G ∧ Biorderable G ∧ WeaklyBranch G ∧ ¬ G.FG ∧ ¬ Branch G

end BIWB7
