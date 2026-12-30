import Mathlib.Algebra.Ring.Basic

/-- Every pair `(a, b)` with `b ≠ 0` has a division chain of some length `l` with `0 < l ≤ k`
whose last remainder has smaller norm than `b`. -/
def Stage {R : Type} [CommRing R] (N : R → ℕ) (k : ℕ) : Prop :=
  ∀ a b : R, b ≠ 0 → ∃ q : List R, 0 < q.length ∧ q.length ≤ k ∧
    N (q.foldl (fun p c => (p.2, p.1 - c * p.2)) (a, b)).2 < N b

/-- Some integral domain is 3-stage Euclidean for some norm and 2-stage Euclidean for none. -/
def Answer : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R),
    (∃ N : R → ℕ, (∀ a, N a = 0 ↔ a = 0) ∧ Stage N 3) ∧
    ∀ N : R → ℕ, (∀ a, N a = 0 ↔ a = 0) → ¬ Stage N 2
