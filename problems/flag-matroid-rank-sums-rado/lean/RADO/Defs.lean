import Mathlib

/-! # Conjecture 3.18 of arXiv:2611.18989v1: definitions and statement -/

open Set
open scoped Matroid

namespace RADO

universe u

/-- The rank `r_M(X)` as a natural number. -/
noncomputable def rk {α : Type*} (M : Matroid α) (X : Set α) : ℕ := (M.eRk X).toNat

/-- `N` is a quotient of `M`: there are a finite matroid `Q` and `X ⊆ E(Q)` with `N = Q / X` and
`M = Q \ X`. The type `β` provides the extra elements of `Q`. -/
def IsQuotient {α : Type u} (N M : Matroid α) : Prop :=
  ∃ (β : Type u) (Q : Matroid (α ⊕ β)) (X : Set (α ⊕ β)), Q.E.Finite ∧ X ⊆ Q.E ∧
    N.map Sum.inl Sum.inl_injective.injOn = Q ／ X ∧
    M.map Sum.inl Sum.inl_injective.injOn = Q ＼ X

/-- A flag matroid on the finite ground set `E` (all of the type), of length `k`. -/
structure IsFlagMatroid {E : Type u} {k : ℕ} (M : Fin k → Matroid E) : Prop where
  ground : ∀ i, (M i).E = univ
  quotient : ∀ i j : Fin k, (i : ℕ) + 1 = j → IsQuotient (M i) (M j)

/-- `J` is a matching in the bipartite graph `G`, with left ends in `X` and right ends
independent in `M`. -/
structure IsFeasible {E V : Type*} (G : Set (E × V)) (M : Matroid V) (X : Set E)
    (J : Finset (E × V)) : Prop where
  edges : ∀ e ∈ J, e ∈ G
  matching : ∀ e ∈ J, ∀ f ∈ J, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2
  left : ∀ e ∈ J, e.1 ∈ X
  right : M.Indep {p | ∃ e ∈ J, e.2 = p}

/-- `v` is the Rado valuation of the graph `G`, the edge weights `c` and the matroid `M`. -/
def IsRadoValuationOf {E V : Type*} (G : Set (E × V)) (c : E × V → ℝ) (M : Matroid V)
    (v : Set E → ℝ) : Prop :=
  ∀ X, IsGreatest {w | ∃ J, IsFeasible G M X J ∧ ∑ e ∈ J, c e = w} (v X)

/-- `v` can be written as a Rado valuation. -/
def IsRadoValuation {E : Type*} (v : Set E → ℝ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (G : Set (E × V)) (c : E × V → ℝ) (M : Matroid V),
    M.E = univ ∧ IsRadoValuationOf G c M v

/-- `∑ i, a_i r_{M_i}`. -/
noncomputable def weightedRank {E : Type*} {k : ℕ} (M : Fin k → Matroid E) (a : Fin k → ℝ) :
    Set E → ℝ := fun X => ∑ i, a i * (rk (M i) X : ℝ)

/-- Conjecture 3.18: Rado for every choice of positive weights iff Rado for some choice. -/
def Statement : Prop :=
  ∀ (E : Type u) [Finite E] (k : ℕ) (M : Fin k → Matroid E), IsFlagMatroid M →
    ((∀ a : Fin k → ℝ, (∀ i, 0 < a i) → IsRadoValuation (weightedRank M a)) ↔
      ∃ a : Fin k → ℝ, (∀ i, 0 < a i) ∧ IsRadoValuation (weightedRank M a))

end RADO
