import Mathlib

/-! # Statements: an additive chromatic bound for {P_t, diamond}-free graphs -/

namespace PTD
open SimpleGraph

universe u

/-- The diamond: `K₄` minus the edge between `0` and `1`. -/
def diamond : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}

/-- `G` is `H`-free: no induced subgraph of `G` is isomorphic to `H`. -/
def IndFree {W : Type*} {V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ¬ H.IsIndContained G

/-- The disjoint union of the paths `P_{n 0}, ..., P_{n (k-1)}`. -/
def pathUnion {k : ℕ} (n : Fin k → ℕ) : SimpleGraph (Σ i, Fin (n i)) where
  Adj x y := x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => by rcases h.2 with h | h <;> omega⟩

/-- A linear forest is a finite disjoint union of paths. -/
def IsLinearForest {W : Type*} (F : SimpleGraph W) : Prop :=
  ∃ (k : ℕ) (n : Fin k → ℕ), Nonempty (F ≃g pathUnion n)

/-- **Theorem.** For every `t ≥ 4` there is `c` such that every finite `{P_t, diamond}`-free graph
satisfies `χ(G) ≤ ω(G) + c`. -/
def MainTheorem : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∃ c : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
    IndFree (pathGraph t) G → IndFree diamond G →
      G.chromaticNumber ≤ ((G.cliqueNum + c : ℕ) : ℕ∞)

/-- **Corollary.** The same for `{F, diamond}`-free graphs, `F` any linear forest. -/
def MainCorollary : Prop :=
  ∀ (W : Type) (F : SimpleGraph W), IsLinearForest F →
    ∃ c : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      IndFree F G → IndFree diamond G →
        G.chromaticNumber ≤ ((G.cliqueNum + c : ℕ) : ℕ∞)

/-! ### Sanity checks -/

/-- The diamond has exactly the expected adjacencies. -/
theorem diamond_adj (a b : Fin 4) :
    diamond.Adj a b ↔ a ≠ b ∧ ¬ (a = 0 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 0) := by
  simp only [diamond, deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  tauto

/-- The diamond is not itself diamond-free, and a complete graph is (the hypothesis can hold). -/
example : ¬ IndFree diamond diamond := fun h => h (IsIndContained.refl _)

example (n : ℕ) : IndFree diamond (⊤ : SimpleGraph (Fin n)) := by
  rintro ⟨f⟩
  have h : ¬ diamond.Adj 0 1 := by simp [diamond_adj]
  exact h (f.map_adj_iff.1 (by simp [f.injective.eq_iff]))

/-- `K_n` is `P_t`-free for `t ≥ 3`, so the two hypotheses hold together with `ω` unbounded. -/
example (n t : ℕ) (ht : 3 ≤ t) : IndFree (pathGraph t) (⊤ : SimpleGraph (Fin n)) := by
  rintro ⟨f⟩
  have h : ¬ (pathGraph t).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by simp [pathGraph_adj]
  exact h (f.map_adj_iff.1 (by simp [f.injective.eq_iff]))

/-- A path is a linear forest. -/
example (n : ℕ) : IsLinearForest (pathGraph n) := by
  refine ⟨1, fun _ => n, ⟨⟨⟨fun x => ⟨0, x⟩, fun x => x.2, fun _ => rfl, ?_⟩, ?_⟩⟩⟩
  · rintro ⟨i, x⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · intro a b
    simp [pathUnion, pathGraph_adj]

end PTD
