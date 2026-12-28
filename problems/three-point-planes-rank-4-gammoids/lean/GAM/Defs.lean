import Mathlib

/-!
# GAM: definitions and the final statement

Source: arXiv:2611.20960v2 (Geelen, Gerards, Whittle), Section 3, Conjecture 3.2:
"Every rank-4 gammoid either has a three-point plane or it is the union of two skew long-lines."
-/

namespace GAM

universe w

variable {V : Type w}

/-- There are `k` pairwise vertex-disjoint directed paths of `A`, each from `W` to `X`
(a path may be a single vertex of `W ∩ X`). -/
def LinkedInto (A : V → V → Prop) (X W : Set V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V,
    (∀ i, (P i).Nodup ∧ (P i).IsChain A ∧
      (∃ a ∈ W, (P i).head? = some a) ∧ (∃ x ∈ X, (P i).getLast? = some x)) ∧
    Pairwise (fun i j => (P i).Disjoint (P j))

/-- `M`, on a set `M.E` of vertices of a digraph on `V`, is a gammoid: for some vertex set `X`, the rank of every
`W ⊆ M.E` is the largest number of disjoint directed paths from `W` to `X`. -/
def IsGammoid (M : Matroid V) : Prop :=
  ∃ (A : V → V → Prop) (X : Set V), ∀ W ⊆ M.E, IsGreatest {k : ℕ | LinkedInto A X W k} (M.eRk W).toNat

/-- A flat of rank `k`: a point, line or plane for `k = 1, 2, 3`. -/
def IsFlatOfRank (M : Matroid V) (k : ℕ) (F : Set V) : Prop := M.IsFlat F ∧ M.eRk F = (k : ℕ∞)

/-- Number of points (rank-1 flats) inside `F`. Parallel elements count once and loops do not count. -/
noncomputable def numPoints (M : Matroid V) (F : Set V) : ℕ := {q : Set V | IsFlatOfRank M 1 q ∧ q ⊆ F}.ncard

/-- `M` has a plane with exactly three points. -/
def HasThreePointPlane (M : Matroid V) : Prop := ∃ P, IsFlatOfRank M 3 P ∧ numPoints M P = 3

/-- A long line: a line with at least three points. -/
def IsLongLine (M : Matroid V) (L : Set V) : Prop := IsFlatOfRank M 2 L ∧ 3 ≤ numPoints M L

/-- `M` is the union of two skew (union of rank 4) long lines. -/
def IsUnionOfTwoSkewLongLines (M : Matroid V) : Prop :=
  ∃ L₁ L₂, IsLongLine M L₁ ∧ IsLongLine M L₂ ∧ M.eRk (L₁ ∪ L₂) = 4 ∧ M.E = L₁ ∪ L₂

/-- Conjecture 3.2, for all finite directed graphs. -/
def Statement : Prop :=
  ∀ (V : Type w) [Finite V] (M : Matroid V), IsGammoid M → M.eRank = 4 →
    HasThreePointPlane M ∨ IsUnionOfTwoSkewLongLines M

/-- Small check: with no arcs and `X` everything, one vertex is linked to `X` by the trivial path. -/
example (a : V) : LinkedInto (fun _ _ => False) Set.univ {a} 1 :=
  ⟨fun _ => [a], fun _ => ⟨by simp, by simp, ⟨a, rfl, rfl⟩, ⟨a, trivial, rfl⟩⟩,
    fun i j h => (h (Subsingleton.elim i j)).elim⟩

end GAM
