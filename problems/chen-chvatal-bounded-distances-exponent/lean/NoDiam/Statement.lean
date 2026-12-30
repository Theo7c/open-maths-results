import CCExt.Statement

/-!
# CC-NODIAM: the exact statements

`CCExt.line`, `CCExt.lines` and `CCExt.distances` are the definitions of the CC-EXT development:
* `line u v` is `u`, `v` and every `x` with equality in some triangle inequality for `u, v, x`;
* `lines V` is the set of all `line a b` with `a ≠ b`;
* `distances V` is the set of all `dist a b` with `a ≠ b` (arbitrary positive reals).
-/

namespace NoDiam

open CCExt

universe u

/-- The constant `c_k = 1 / (67 * k^(2/11) * 3^(12k/11))`. -/
noncomputable def c (k : ℕ) : ℝ :=
  1 / (67 * (k : ℝ) ^ (2 / 11 : ℝ) * (3 : ℝ) ^ (12 * (k : ℝ) / 11))

/-- The theorem: for `k ≥ 1`, a metric space on `n ≥ 2k * 3^k` points with at most `k` distinct
non-zero distances and `μ` lines has
`max (μ, k^2) ≥ n^(12/11) / (67 * k^(2/11) * 3^(12k/11))`. -/
def MainStatement : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (V : Type u) [MetricSpace V] [Fintype V],
    2 * k * 3 ^ k ≤ Fintype.card V → (distances V).ncard ≤ k →
      (Fintype.card V : ℝ) ^ (12 / 11 : ℝ) /
          (67 * (k : ℝ) ^ (2 / 11 : ℝ) * (3 : ℝ) ^ (12 * (k : ℝ) / 11)) ≤
        max ((lines V).ncard : ℝ) ((k : ℝ) ^ 2)

/-- Consequence (a): for fixed `k` and all large `n`, at least `c_k * n^(12/11)` lines. -/
def ConsequenceA : Prop :=
  ∀ k : ℕ, 1 ≤ k → 0 < c k ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [MetricSpace V] [Fintype V],
    n₀ ≤ Fintype.card V → (distances V).ncard ≤ k →
      c k * (Fintype.card V : ℝ) ^ (12 / 11 : ℝ) ≤ ((lines V).ncard : ℝ)

/-- Consequence (b): more than `n` lines as soon as `n ≥ 67^11 * k^2 * 3^(12k)`. -/
def ConsequenceB : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (V : Type u) [MetricSpace V] [Fintype V],
    67 ^ 11 * k ^ 2 * 3 ^ (12 * k) ≤ Fintype.card V → (distances V).ncard ≤ k →
      Fintype.card V < (lines V).ncard

/-- The hypotheses can be met: for every `k ≥ 1` and every bound `N` there is a space with
exactly `k` distances, at least `N` points and at least `2k * 3^k` points. -/
def NonVacuity : Prop :=
  ∀ k N : ℕ, 1 ≤ k → ∃ (V : Type) (_ : MetricSpace V) (_ : Fintype V),
    N ≤ Fintype.card V ∧ 2 * k * 3 ^ k ≤ Fintype.card V ∧ (distances V).ncard = k

end NoDiam
