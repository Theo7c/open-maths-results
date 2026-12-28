import Mathlib

/-!
# TWCS: definitions and statements

Source: Hickingbotham and Wood, arXiv:2110.00721v1. All definitions below follow the source; see `SOURCE-MAP.md`.
Mathlib (pinned version) has the Cartesian product `SimpleGraph.boxProd` (`□`), trees and `pathGraph`,
but no strong product, tree-decomposition, treewidth or pathwidth.
-/

open Finset

namespace TWCS

universe u v

/-- The strong product: `(G □ H) ∪ (G × H)`, where `×` is the direct product. -/
def strongProd {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj p q := (G □ H).Adj p q ∨ (G.Adj p.1 q.1 ∧ H.Adj p.2 q.2)
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) (fun h => ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) (fun h => h.1.ne rfl)⟩

@[inherit_doc] scoped infixl:70 " ⊠ " => strongProd

/-- An `H`-decomposition of `G` (source, start of Section 4), here with `H` called `T`: a bag for each node
of `T`, such that the nodes whose bag contains a given vertex induce a non-empty connected subgraph
(`Connected` in Mathlib includes non-empty), and every edge of `G` lies in some bag. -/
structure Decomp {V : Type u} {ι : Type v} (G : SimpleGraph V) (T : SimpleGraph ι) where
  bag : ι → Finset V
  conn : ∀ v, (T.induce {x | v ∈ bag x}).Connected
  edge : ∀ u v, G.Adj u v → ∃ x, u ∈ bag x ∧ v ∈ bag x

/-- The width: maximum of `|B_x| - 1`, an integer (it is `-1` if all bags are empty). -/
def Decomp.width {V : Type u} {ι : Type v} [Fintype ι] {G : SimpleGraph V} {T : SimpleGraph ι}
    (D : Decomp G T) : ℤ :=
  ((univ.sup fun x => #(D.bag x) : ℕ) : ℤ) - 1

/-- Widths of all tree-decompositions (over all finite trees). -/
def treeWidths {V : Type u} (G : SimpleGraph V) : Set ℤ :=
  {w | ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (D : Decomp G T), T.IsTree ∧ D.width = w}

/-- Widths of all path-decompositions (over the paths with `n + 1 ≥ 1` nodes). -/
def pathWidths {V : Type u} (G : SimpleGraph V) : Set ℤ :=
  {w | ∃ (n : ℕ) (D : Decomp G (SimpleGraph.pathGraph (n + 1))), D.width = w}

/-- Treewidth: the minimum width of a tree-decomposition (attained: `Basic.treewidth_mem`). -/
noncomputable def treewidth {V : Type u} (G : SimpleGraph V) : ℤ := sInf (treeWidths G)

/-- Pathwidth: the minimum width of a path-decomposition (attained: `Basic.pathwidth_mem`). -/
noncomputable def pathwidth {V : Type u} (G : SimpleGraph V) : ℤ := sInf (pathWidths G)

/-- The open question of the source: is there a constant `c > 0` with `tw(G ⊠ H) ≤ c tw(G □ H)` for all
(finite, simple, non-empty) graphs `G` and `H`? -/
def Question : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) (W : Type v) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W), (treewidth (G ⊠ H) : ℝ) ≤ c * treewidth (G □ H)

/-- Theorem 1 of `paper-proof.md`. -/
def Theorem1 : Prop :=
  ∀ (V : Type u) (W : Type v) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    treewidth (G ⊠ H) ≤ 8 * treewidth (G □ H) + 8 ∧ treewidth (G ⊠ H) ≤ 16 * treewidth (G □ H)

/-- Theorem 2 of `paper-proof.md`. -/
def Theorem2 : Prop :=
  ∀ (V : Type u) (W : Type v) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W), pathwidth (G ⊠ H) ≤ 4 * pathwidth (G □ H)

/-! Sanity checks on the strong product. -/

theorem strongProd_eq {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) :
    ∀ p q, (G ⊠ H).Adj p q ↔
      (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (H.Adj p.2 q.2 ∧ p.1 = q.1) ∨ (G.Adj p.1 q.1 ∧ H.Adj p.2 q.2) := by
  intro p q
  simp [strongProd, SimpleGraph.boxProd_adj, or_assoc]

/-- `K₂ ⊠ K₂ = K₄`, while `K₂ □ K₂` misses the diagonal. -/
example : (⊤ : SimpleGraph (Fin 2)) ⊠ (⊤ : SimpleGraph (Fin 2)) = ⊤ := by
  ext p q; rw [strongProd_eq]; revert p q; simp only [SimpleGraph.top_adj]; decide

example : ¬ ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).Adj (0, 0) (1, 1) := by
  simp [SimpleGraph.boxProd_adj]

end TWCS
