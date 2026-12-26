/-
UNCOMPILED DRAFT, PARTIAL (m = 8 only), NOT A VERIFIED RESULT.

Target: the body of the registry statement `main`, specialised to m = 8. This does NOT prove `main`,
which quantifies over all m and n.
Pins: Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Contents: (1) registry definitions, verbatim; (2) the target `SizeEight`; (3) the combinatorial model;
(4) `Claim3`, the only finite input; (5) the skeleton, with the induction over all n as a hypothesis
shape `InductionGoal` (proved in Reduction.lean).
-/
import Mathlib

namespace OMA.S_brualdi_shen_directed_four_cycle_decomposition

/-! ### 1. Registry definitions, copied verbatim -/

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

/-! ### 2. The target: the body of the registry `main` at m = 8 -/

/-- PARTIAL: the case m = 8 only. For odd n the hypotheses are contradictory, so it is vacuous. -/
def SizeEight : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (D : Digraph (Fin 8 ⊕ Fin n)) [DecidableRel D.Adj],
      IsOrientationOf D (completeBipartiteGraph (Fin 8) (Fin n)) → IsEulerian D →
      HasDirectedFourCycleDecomposition D

/-- Sanity check that `SizeEight` is literally an instance of the registry statement
(one direction only: `SizeEight` does not give the full statement back). -/
example (full : ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (D : Digraph (Fin m ⊕ Fin n)) [DecidableRel D.Adj],
      IsOrientationOf D (completeBipartiteGraph (Fin m) (Fin n)) → IsEulerian D →
      HasDirectedFourCycleDecomposition D) : SizeEight := by
  intro n hn
  exact full 8 n (by norm_num) hn

/-! ### 3. The model: columns, matchings, nets -/

/-- A column: `v i = 1` iff the arc goes from row `i` to the column. -/
abbrev Col := Fin 8 → ℤ
/-- A net: (number of paths a→b) − (number of paths b→a). -/
abbrev Net := Fin 8 → Fin 8 → ℤ

/-- Balanced sign vector. -/
def Bal (v : Col) : Prop := (∀ i, v i = 1 ∨ v i = -1) ∧ ∑ i, v i = 0

def ip (v w : Col) : ℤ := ∑ i, v i * w i

def S0 : Col := ![1, 1, 1, 1, -1, -1, -1, -1]

/-- `f` is a perfect matching between the + rows and the − rows of `v`, written as an involution. -/
def IsM (v : Col) (f : Fin 8 → Fin 8) : Prop := (∀ a, f (f a) = a) ∧ ∀ a, v (f a) = - v a

/-- The net of a matching. -/
def mnet (v : Col) (f : Fin 8 → Fin 8) : Net := fun a b => if f a = b then v a else 0

/-- `N` is a sum of one matching net per column of the list. -/
def Reach : List Col → Net → Prop
  | [], N => N = 0
  | v :: vs, N => ∃ f, IsM v f ∧ Reach vs (N - mnet v f)

/-- Row permutation `σ` together with a global sign `e = ±1` (e = −1 is reversal of all arcs). -/
def pullC (σ : Equiv.Perm (Fin 8)) (e : ℤ) (v : Col) : Col := fun i => e * v (σ i)
def pullN (σ : Equiv.Perm (Fin 8)) (e : ℤ) (N : Net) : Net := fun a b => e * N (σ a) (σ b)

/-! ### 4. The finite input -/

/-- After adding columns `v, w` to the sum `S0`, the set `A + M(v) + M(w)` contains a symmetric copy of `B`. -/
def Step (A B : Set Net) (v w : Col) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 8)) (e : ℤ), (e = 1 ∨ e = -1) ∧ pullC σ e (S0 + v + w) = S0 ∧
    ∀ N ∈ B, ∃ P ∈ A, ∃ f h, IsM v f ∧ IsM w h ∧ pullN σ e (P + mnet v f + mnet w h) = N

/-- Claim 3 of the written proof, for an arbitrary finite or infinite family of net sets. -/
def Claim3 {ι : Type} (C : ι → Set Net) : Prop :=
  ∀ t v w, Bal v → Bal w → ip v S0 = -4 → ip w (S0 + v) < 0 → ∃ u, Step (C t) (C u) v w

/-! ### 5. Skeleton -/

/-- What the unbounded induction must deliver: EVERY finite list of balanced columns with sum zero
(no bound on its length) has a choice of matchings whose nets cancel. -/
def InductionGoal : Prop :=
  ∀ l : List Col, (∀ v ∈ l, Bal v) → l.sum = 0 → Reach l 0

/-- Column `y` of the orientation. -/
def colD {n : ℕ} (D : Digraph (Fin 8 ⊕ Fin n)) [DecidableRel D.Adj] (y : Fin n) : Col :=
  fun i => if D.Adj (Sum.inl i) (Sum.inr y) then 1 else -1

/-- Skeleton: translation + Claim 1 + the induction give the target. The three hypotheses are
`colD_bal`/`colD_sum`, `decomp_of_reach` and `induction_goal` in Reduction.lean. -/
theorem skeleton
    (translate : ∀ (n : ℕ) (D : Digraph (Fin 8 ⊕ Fin n)) [DecidableRel D.Adj],
      IsOrientationOf D (completeBipartiteGraph (Fin 8) (Fin n)) → IsEulerian D →
      (∀ y, Bal (colD D y)) ∧ ∑ y, colD D y = 0)
    (claim1 : ∀ (n : ℕ) (D : Digraph (Fin 8 ⊕ Fin n)) [DecidableRel D.Adj],
      IsOrientationOf D (completeBipartiteGraph (Fin 8) (Fin n)) →
      Reach (List.ofFn (colD D)) 0 → HasDirectedFourCycleDecomposition D)
    (ind : InductionGoal) : SizeEight := by
  intro n _ D _ hO hE
  obtain ⟨hb, hs⟩ := translate n D hO hE
  refine claim1 n D hO (ind _ ?_ ?_)
  · intro v hv
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hv
    exact hb y
  · rw [List.sum_ofFn]; exact hs

end OMA.S_brualdi_shen_directed_four_cycle_decomposition
