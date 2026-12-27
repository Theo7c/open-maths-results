/-
The statements, in plain terms. Depends on Mathlib only (not on the checker).
-/
import Mathlib

/-- An alternating rectangle: two rows `a, b`, two columns `j, l`, with signs `+ -` over `- +`. -/
def IsAltRect {m n : ℕ} (M : Fin m → Fin n → ℤ) (r : Finset (Fin m × Fin n)) : Prop :=
  ∃ a b j l, M a j = 1 ∧ M b j = -1 ∧ M a l = -1 ∧ M b l = 1 ∧ r = {(a, j), (b, j), (a, l), (b, l)}

/-- The cells in `S` split into pairwise disjoint alternating rectangles. -/
def Splits {m n : ℕ} (M : Fin m → Fin n → ℤ) (S : Finset (Fin m × Fin n)) : Prop :=
  ∃ R : Finset (Finset (Fin m × Fin n)), (∀ r ∈ R, IsAltRect M r) ∧
    (∀ p, p ∈ S ↔ ∃ r ∈ R, p ∈ r) ∧ ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → Disjoint r r'

/-- **D(8).** Let `M` be an 8 × n array of ±1 with all row sums 0 and every column sum in {-2, 0, 2}.
Then one can delete a set `X` of cells, namely two + cells from each column of sum 2 and two - cells
from each column of sum -2 (nothing else), such that each row loses equally many + and - cells and
the remaining cells split into alternating rectangles. -/
def StatementD8 : Prop :=
  ∀ (n : ℕ) (M : Fin 8 → Fin n → ℤ), (∀ i j, M i j = 1 ∨ M i j = -1) → (∀ i, ∑ j, M i j = 0) →
    (∀ j, ∑ i, M i j = -2 ∨ ∑ i, M i j = 0 ∨ ∑ i, M i j = 2) →
    ∃ X : Finset (Fin 8 × Fin n),
      (∀ p ∈ X, M p.1 p.2 * ∑ i, M i p.2 = 2) ∧
      (∀ j, (((X.filter fun p => p.2 = j).card : ℕ) : ℤ) = |∑ i, M i j|) ∧
      (∀ i, ∑ p ∈ X.filter (fun p => p.1 = i), M p.1 p.2 = 0) ∧
      Splits M Xᶜ

/-- Every 10 × n array of ±1 with all row and column sums 0 splits into alternating rectangles. -/
def StatementTenRows : Prop :=
  ∀ (n : ℕ) (M : Fin 10 → Fin n → ℤ), (∀ i j, M i j = 1 ∨ M i j = -1) → (∀ i, ∑ j, M i j = 0) →
    (∀ j, ∑ i, M i j = 0) → Splits M Finset.univ

/-! ### Digraph form (definitions reproduced from ../../lean/B307/Statement.lean) -/

namespace OMA.S_brualdi_shen_directed_four_cycle_decomposition

/-- `D` is an orientation of the simple graph `G`: every arc of `D` joins two vertices adjacent in
`G`, and each edge `{u, v}` of `G` is replaced by exactly one of the arcs `u → v`, `v → u`. -/
def IsOrientationOf {V : Type} (D : Digraph V) (G : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → G.Adj u v) ∧
    ∀ u v, G.Adj u v → (D.Adj u v ∨ D.Adj v u) ∧ ¬ (D.Adj u v ∧ D.Adj v u)

/-- The outdegree of `v`: the number of out-neighbours. -/
def outdegree {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w => D.Adj v w)).card

/-- The indegree of `v`: the number of in-neighbours. -/
def indegree {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w => D.Adj w v)).card

/-- `D` is Eulerian: every vertex has equal indegree and outdegree. -/
def IsEulerian {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : Prop :=
  ∀ v, indegree D v = outdegree D v

/-- `c` is a directed 4-cycle of `D`: four distinct vertices `c 0, c 1, c 2, c 3` with the arcs
`c 0 → c 1`, `c 1 → c 2`, `c 2 → c 3` and `c 3 → c 0` in `D` (indices in `Fin 4`, so `3 + 1 = 0`). -/
def IsDirectedFourCycle {V : Type} (D : Digraph V) (c : Fin 4 → V) : Prop :=
  Function.Injective c ∧ ∀ j : Fin 4, D.Adj (c j) (c (j + 1))

/-- The arc set of `D` admits a partition into directed 4-cycles: there are finitely many directed
4-cycles `c 0, …, c (k - 1)` of `D` such that every arc `u → v` of `D` is the arc
`c i j → c i (j + 1)` for exactly one pair `(i, j)`. -/
def HasDirectedFourCycleDecomposition {V : Type} (D : Digraph V) : Prop :=
  ∃ (k : ℕ) (c : Fin k → Fin 4 → V), (∀ i, IsDirectedFourCycle D (c i)) ∧
    ∀ u v, D.Adj u v → ∃! p : Fin k × Fin 4, c p.1 p.2 = u ∧ c p.1 (p.2 + 1) = v

/-- Every Eulerian orientation of `K_{10,n}` splits into directed 4-cycles, for every `n`. -/
def SizeTen : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (D : Digraph (Fin 10 ⊕ Fin n)) [DecidableRel D.Adj],
      IsOrientationOf D (completeBipartiteGraph (Fin 10) (Fin n)) → IsEulerian D →
      HasDirectedFourCycleDecomposition D

end OMA.S_brualdi_shen_directed_four_cycle_decomposition
