import SSEBand.Basic

/-!
Explicit chains, each multiplied out by Lean.

* `thm1`, `thm2`, `thm3`: Theorems 1 to 3 of the note (section 6).
* `found0` to `found3`: the chains of `band-3t-4t-checks/found_chains.json`.

Generated from the note's tables and that file.
-/

namespace SSEBand

theorem thm1 (t : ℤ) (ht : 8 ≤ t) : SS ⟨0, 1, 3*t+7, t⟩ ⟨1, 2, 2*t+3, t-1⟩ := by
  refine SZ.cons !![0, 1; 1, t] !![3*t+7, 0; 0, 1] (by nneg) (by nneg) (by meq) ?_
  refine SZ.cons !![0, 4, 3*t-9; 1, 1, t-4] !![1, 0; 0, 4; 0, 1] (by nneg) (nnd (by decide)) (by meq) ?_
  refine SZ.cons !![1, 0, 0; 1, 1, 0; 0, 0, 1] !![0, 4, 3*t-9; 4, 0, t-7; 1, 1, t-4] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![1, 0, 2; 0, 1, 0; 0, 0, 1] !![0, 2, t-1; 4, 0, t-7; 2, 1, t-4] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![0, 0, 2, t-1; 4, 2, 0, t-3; 2, 1, 1, t-2] !![1, 0, 0; 0, 0, 2; 0, 1, 0; 0, 0, 1] (by nneg) (nnd (by decide)) (by meq) ?_
  refine SZ.cons !![1, 0, 0; 1, 1, 0; 0, 1, 0; 0, 0, 1] !![0, 0, 2, t-1; 4, 2, 0, t-3; 2, 1, 1, t-2] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![1, 0, 3; 1, 2, 1; 1, 1, 2] !![0, 2, t-4; 3, 0, 0; 0, 0, 1] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![1, 1, 0; 0, 1, 0; 0, 0, 1] !![t-5, t, 2*t-15; 3, 0, 9; 1, 1, 2] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![1, 0, 0; 0, 1, 1; 0, 0, 1] !![t-5, 2*t-5, 2*t-15; 2, 1, 7; 1, 2, 2] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![t-5, 2*t-5; 2, 1; 1, 2] !![1, 0, 4; 0, 1, 0] (by nneg) (nnd (by decide)) (by meq) ?_
  exact SZ.step !![0, 1; 1, 0] !![2, 1; t-1, 2*t+3] (nnd (by decide)) (by nneg) (by meq) (by meq)

theorem thm2 (t : ℤ) (ht : 11 ≤ t) : SS ⟨0, 1, 3*t+11, t⟩ ⟨1, 2, 2*t+5, t-1⟩ := by
  refine SZ.cons !![0, 1; 1, t] !![3*t+11, 0; 0, 1] (by nneg) (by nneg) (by meq) ?_
  refine SZ.cons !![0, 4, 3*t-5; 1, 1, t-4] !![1, 0; 0, 4; 0, 1] (by nneg) (nnd (by decide)) (by meq) ?_
  refine SZ.cons !![1, 0, 0; 1, 1, 0; 0, 0, 1] !![0, 4, 3*t-5; 4, 0, t-11; 1, 1, t-4] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![1, 0, 2; 0, 1, 0; 0, 0, 1] !![0, 2, t+3; 4, 0, t-11; 2, 1, t-4] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![0, 4, 2, t-5; 4, 0, 0, t-3; 2, 2, 1, t-4] !![1, 0, 0; 0, 0, 2; 0, 1, 0; 0, 0, 1] (by nneg) (nnd (by decide)) (by meq) ?_
  refine SZ.cons !![1, 0, 0; 1, 1, 0; 0, 1, 0; 0, 0, 1] !![0, 4, 2, t-5; 4, 0, 0, t-3; 2, 2, 1, t-4] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![1, 2, 0; 1, 0, 2; 1, 1, 1] !![4, 0, t-5; 0, 3, 0; 0, 0, 1] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![1, 1, 0; 0, 1, 0; 0, 0, 1] !![t-4, t+3, t-11; 3, 0, 6; 1, 1, 1] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![1, 0, 0; 0, 1, 1; 0, 0, 1] !![t-4, 2*t-1, t-11; 2, 1, 5; 1, 2, 1] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![t-4, 2*t-1; 2, 1; 1, 2] !![1, 0, 3; 0, 1, 0] (by nneg) (nnd (by decide)) (by meq) ?_
  exact SZ.step !![0, 1; 1, 0] !![2, 1; t-1, 2*t+5] (nnd (by decide)) (by nneg) (by meq) (by meq)

theorem thm3 : SS ⟨1, 2, 8, 3⟩ ⟨1, 4, 4, 3⟩ := by
  refine SZ.cons !![0, 0, 1; 1, 1, 0] !![2, 1; 6, 2; 1, 2] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 2, 0; 0, 0, 1] !![1, 1, 2; 1, 1, 3; 2, 2, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 1, 1, 2; 2, 1, 1, 2; 0, 1, 2, 4] !![0, 0, 1; 0, 0, 1; 1, 0, 0; 0, 1, 0] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![4, 2, 1, 0; 4, 2, 1, 0; 1, 1, 1, 1; 0, 1, 1, 2] !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 1, 2; 1, 0, 1, 1; 4, 1, 1, 0; 4, 1, 2, 2] !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 1, 2; 1, 0, 1, 1; 5, 1, 2, 0; 4, 1, 2, 1] !![1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1] !![0, 0, 1, 2; 0, 0, 1, 2; 5, 1, 2, 0; 4, 1, 2, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1] !![0, 0, 1, 2; 1, 5, 3, 0; 1, 4, 3, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 0, 3; 0, 1, 0] !![0, 1, 2; 5, 3, 1; 2, 1, 0] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![3, 2, 0; 4, 1, 5; 1, 0, 2] !![0, 0, 1; 0, 1, 0; 1, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 1, 0; 0, 0, 2] !![1, 0, 2; 4, 1, 5; 2, 1, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 0, 1; 0, 0, 1] !![2, 0, 8; 1, 0, 4; 2, 1, 2] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 1, 0; 0, 1, 0; 0, 0, 1] !![0, 1, 4; 0, 1, 4; 1, 2, 3] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  exact SZ.step !![1, 0; 1, 0; 0, 1] !![0, 1, 4; 1, 3, 3] (nnd (by decide)) (nnd (by decide)) (by decide) (by decide)

theorem found0 : SS ⟨2, 5, 5, 3⟩ ⟨0, 1, 19, 5⟩ := by
  refine SZ.cons !![1, 1, 0; 0, 0, 1] !![0, 2; 2, 3; 5, 3] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 0, 1; 0, 1, 1] !![0, 0, 2; 3, 3, 0; 2, 2, 3] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 0, 0; 0, 1, 1] !![3, 0, 3; 0, 2, 2; 2, 1, 3] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![6, 0, 3; 0, 2, 2; 4, 1, 3] !![0, 1, 0; 1, 1, 0; 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 1, 1; 0, 0, 1] !![0, 2, 2; 2, 1, 2; 4, 1, 3] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![4, 2, 0; 1, 1, 2; 0, 1, 4] !![0, 0, 1; 0, 1, 0; 1, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![4, 1, 0; 1, 1, 1; 0, 3, 4] !![0, 0, 1; 0, 1, 0; 1, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![3, 0, 4; 0, 1, 1; 0, 4, 4] !![0, 1, 0; 1, 1, 0; 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 1; 3, 4, 1; 0, 0, 4] !![1, 0, 0; 0, 0, 1; 0, 1, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 0, 1; 0, 0, 0, 4; 1, 2, 4, 5] !![1, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 0, 1; 0, 0, 0, 1; 0, 0, 0, 4; 1, 1, 4, 5] !![0, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 1; 0, 0, 2; 0, 0, 4; 1, 4, 5] !![1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 1, 0; 0, 0, 1] !![0, 0, 1; 0, 0, 3; 1, 4, 5] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 0, 1; 0, 0, 0, 3; 2, 2, 5, 5] !![1, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 1; 0, 0, 1; 0, 0, 3; 2, 5, 5] !![1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 1, 0; 0, 0, 1] !![0, 0, 1; 0, 0, 2; 2, 5, 5] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 1, 0; 0, 0, 1] !![0, 0, 1; 0, 0, 1; 5, 7, 5] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  exact SZ.step !![1, 0; 1, 0; 0, 1] !![0, 0, 1; 7, 12, 5] (nnd (by decide)) (nnd (by decide)) (by decide) (by decide)

theorem found1 : SS ⟨1, 8, 3, 5⟩ ⟨0, 1, 19, 6⟩ := by
  refine SZ.cons !![1, 1, 0; 0, 0, 1] !![0, 4; 1, 4; 3, 5] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 1, 1, 0; 0, 0, 1] !![0, 0, 4; 1, 1, 0; 3, 3, 5] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 1; 1, 0, 0; 0, 1, 1] !![2, 1, 0; 6, 3, 1; 0, 0, 4] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 1, 1, 0; 0, 0, 1] !![1, 0, 2; 2, 1, 5; 0, 4, 4] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 1, 1, 0; 0, 0, 1] !![1, 0, 2; 2, 1, 3; 4, 4, 4] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 0, 1; 0, 1, 1] !![1, 0, 2; 5, 3, 1; 3, 1, 3] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 2, 1, 1; 5, 1, 2, 2; 3, 3, 2, 2] !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 2, 1; 5, 1, 2; 3, 3, 2; 3, 3, 2] !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 0, 1; 0, 1, 1] !![1, 2, 1; 1, 5, 2; 5, 1, 2] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 1, 0; 0, 0, 1] !![0, 1, 4; 1, 1, 3; 5, 2, 3] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 0, 0, 1; 1, 0, 1] !![1, 5, 0; 1, 1, 4; 1, 2, 3] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 0, 1; 0, 0, 1] !![1, 0, 0; 0, 1, 5; 3, 1, 5] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 0, 1; 0, 1, 1] !![0, 1, 0; 0, 3, 0; 1, 0, 6] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 1; 0, 0, 3; 5, 1, 6] !![0, 1, 0; 1, 1, 0; 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 1, 0; 1, 1, 0, 0; 0, 0, 0, 1] !![0, 0, 2; 0, 0, 2; 0, 0, 3; 5, 1, 6] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1] !![0, 0, 0, 2; 0, 0, 0, 3; 1, 1, 5, 6] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 1, 0; 0, 0, 1] !![0, 0, 1; 0, 0, 2; 2, 5, 6] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 1, 0; 0, 0, 1] !![0, 0, 1; 0, 0, 1; 5, 7, 6] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  exact SZ.step !![1, 0; 1, 0; 0, 1] !![0, 0, 1; 7, 12, 6] (nnd (by decide)) (nnd (by decide)) (by decide) (by decide)

theorem found2 : SS ⟨1, 4, 7, 5⟩ ⟨0, 1, 23, 6⟩ := by
  refine SZ.cons !![1, 0, 0; 0, 1, 1] !![1, 4; 3, 2; 4, 3] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 0, 0, 1; 1, 0, 1] !![1, 1, 1; 1, 4, 4; 3, 2, 2] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 1, 1; 4, 7, 1; 2, 1, 3] !![1, 0, 0; 0, 0, 1; 0, 1, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1] !![1, 1, 1; 2, 1, 3; 3, 4, 2; 3, 4, 2] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 1] !![1, 1, 1, 1; 2, 1, 3, 3; 3, 4, 2, 2] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 1, 1; 5, 2, 1; 0, 3, 4] !![0, 0, 1; 1, 0, 0; 0, 1, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![3, 0, 4; 0, 1, 1; 0, 5, 5] !![0, 1, 0; 1, 1, 0; 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 1; 3, 4, 1; 0, 0, 5] !![1, 0, 0; 0, 0, 1; 0, 1, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 1; 0, 0, 5; 1, 3, 6] !![0, 1, 0; 1, 1, 0; 0, 0, 1] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] !![0, 0, 2; 0, 0, 3; 0, 0, 6; 1, 3, 6] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] !![0, 0, 0, 1; 0, 0, 0, 2; 0, 0, 0, 6; 1, 1, 3, 6] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1] !![0, 0, 0, 1; 0, 0, 0, 2; 0, 0, 0, 4; 1, 2, 3, 6] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 1, 0; 0, 0, 0, 1] !![0, 0, 0, 1; 0, 0, 0, 2; 0, 0, 0, 2; 1, 5, 3, 6] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 1, 0; 0, 1, 0; 0, 0, 1] !![0, 0, 0, 1; 0, 0, 0, 2; 1, 3, 8, 6] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 1, 0; 0, 0, 1] !![0, 0, 1; 0, 0, 1; 1, 11, 6] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  exact SZ.step !![1, 0; 1, 0; 0, 1] !![0, 0, 1; 11, 12, 6] (nnd (by decide)) (nnd (by decide)) (by decide) (by decide)

theorem found3 : SS ⟨3, 7, 5, 4⟩ ⟨0, 1, 23, 7⟩ := by
  refine SZ.cons !![1, 1, 0; 0, 0, 1] !![0, 2; 3, 5; 5, 4] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 1, 1, 0; 0, 0, 1] !![0, 0, 2; 3, 3, 3; 5, 5, 4] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 0, 1; 0, 1, 1] !![0, 0, 2; 4, 2, 1; 6, 3, 3] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 0, 1; 0, 1, 1] !![0, 2, 2; 2, 2, 3; 4, 1, 3] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 1, 0; 0, 0, 1] !![2, 1, 1; 0, 2, 4; 4, 3, 4] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 0, 0, 1; 1, 0, 1] !![1, 5, 0; 1, 3, 1; 2, 2, 4] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 0, 1; 0, 1, 0; 1, 0, 1] !![4, 1, 1; 1, 1, 4; 0, 1, 5] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 1, 0; 0, 0, 1] !![3, 0, 0; 1, 1, 5; 5, 1, 5] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 0, 1; 0, 1, 1] !![0, 3, 0; 0, 4, 0; 1, 2, 5] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] !![0, 0, 1; 0, 0, 2; 0, 0, 4; 1, 5, 7] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 1, 0; 0, 0, 0, 1] !![0, 0, 0, 1; 0, 0, 0, 2; 0, 0, 0, 2; 1, 1, 5, 7] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![1, 0, 0; 0, 1, 0; 0, 1, 0; 0, 0, 1] !![0, 0, 0, 1; 0, 0, 0, 2; 1, 5, 6, 7] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  refine SZ.cons !![0, 1, 0; 1, 1, 0; 0, 0, 1] !![0, 0, 1; 0, 0, 1; 1, 11, 7] (nnd (by decide)) (nnd (by decide)) (by decide) ?_
  exact SZ.step !![1, 0; 1, 0; 0, 1] !![0, 0, 1; 11, 12, 7] (nnd (by decide)) (nnd (by decide)) (by decide) (by decide)

end SSEBand
