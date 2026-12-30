/-
Copyright (c) 2026 Theo Coates. Released under Apache 2.0.
Written by an AI model (Claude Opus 5.6, Anthropic); not checked by a human mathematician.

Definitions used in the statements about Delaunay triangulations and spread.
-/
import Mathlib

namespace DelaunaySpread

/-- Points of `d`-dimensional Euclidean space. -/
abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Largest distance divided by smallest distance between distinct points. -/
noncomputable def spread {d : ℕ} (S : Finset (Pt d)) : ℝ :=
  Metric.diam (S : Set (Pt d)) / (S : Set (Pt d)).infsep

/-- General position: any `d + 1` or fewer points are affinely independent, and no sphere
contains `d + 2` or more of the points. -/
def GeneralPosition {d : ℕ} (S : Finset (Pt d)) : Prop :=
  (∀ t ⊆ S, t.card ≤ d + 1 → AffineIndependent ℝ ((↑) : t → Pt d)) ∧
  ∀ t ⊆ S, (∃ (c : Pt d) (R : ℝ), ∀ x ∈ t, dist x c = R) → t.card ≤ d + 1

/-- `K` is a Delaunay triangulation of `S`: a geometric simplicial complex with vertices in `S`,
filling the convex hull of `S`, each face of which lies on a sphere with no point of `S` inside.
General position is not part of the definition. -/
structure IsDelaunayTriangulation {d : ℕ} (S : Finset (Pt d))
    (K : Geometry.SimplicialComplex ℝ (Pt d)) : Prop where
  subset : ∀ s ∈ K.faces, s ⊆ S
  space_eq : K.space = convexHull ℝ (S : Set (Pt d))
  empty_sphere : ∀ s ∈ K.faces, ∃ (c : Pt d) (R : ℝ),
    (∀ x ∈ s, dist x c = R) ∧ ∀ x ∈ S, R ≤ dist x c

/-- Complexity: the total number of (nonempty) faces, of all dimensions. -/
noncomputable def complexity {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Pt d)) : ℕ :=
  K.faces.ncard

/-- The number of edges. -/
noncomputable def numEdges {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Pt d)) : ℕ :=
  {s ∈ K.faces | s.card = 2}.ncard

/-- Erickson's conjecture in dimension `d` (arXiv cs/0110030, section 2.1): "the Delaunay
triangulation of any d-dimensional point set with spread Delta has complexity O(Delta^d)".
It is stated here only for sets in general position, which makes its negation stronger. -/
def EricksonConjecture (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ S : Finset (Pt d), (S : Set (Pt d)).Nontrivial → GeneralPosition S →
    ∀ K, IsDelaunayTriangulation S K → (complexity K : ℝ) ≤ C * spread S ^ d

end DelaunaySpread
