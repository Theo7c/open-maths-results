/-
Copyright (c) 2026 Theo Coates. Released under Apache 2.0.
Written by an AI model (Claude Opus 5.6, Anthropic); not checked by a human mathematician.

Statements and axioms, printed for the build log, and checks that the definitions mean something.
-/
import DelaunaySpread.Main

namespace DelaunaySpread

/-- Two points at distance 1 have spread 1: the definition of spread is not degenerate. -/
example : spread ({EuclideanSpace.single 0 1, 0} : Finset (Pt 1)) = 1 := by
  have h : (EuclideanSpace.single 0 1 : Pt 1) ≠ 0 := by simp
  unfold spread
  rw [Finset.coe_pair, Metric.diam_pair, Set.infsep_pair, dist_zero_right,
    EuclideanSpace.norm_single]
  norm_num

/-- Non-vacuity: every set of at least `d + 1` points in general position has a Delaunay
triangulation. -/
example {d : ℕ} (S : Finset (Pt d)) (hS : GeneralPosition S) (h : d + 1 ≤ S.card) :
    ∃ K, IsDelaunayTriangulation S K := ⟨_, isDelaunayTriangulation_delaunayComplex S hS h⟩

#print spread
#print GeneralPosition
#print IsDelaunayTriangulation
#print complexity
#print numEdges
#print EricksonConjecture
#check @not_ericksonConjecture
#check @every_dim
#check @dim_four
#check @dim_four_explicit
#check @dim_four_dense
#check @isDelaunayTriangulation_delaunayComplex
#check @IsDelaunayTriangulation.edge_mem
#print axioms not_ericksonConjecture
#print axioms every_dim
#print axioms dim_four
#print axioms dim_four_explicit
#print axioms dim_four_dense
#print axioms isDelaunayTriangulation_delaunayComplex
#print axioms IsDelaunayTriangulation.edge_mem

end DelaunaySpread
