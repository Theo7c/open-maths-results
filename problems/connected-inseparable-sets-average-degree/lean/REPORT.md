# Lean check: average degree 2k-3 forces a connected (<k)-inseparable set

The Lean code was written by an AI model (Claude, Anthropic). No human mathematician has checked it, and it was reviewed by a second model (GPT 6.2 Sol, 31 December 2026). The minimum-degree question in general is outside this formalisation. A proof assistant checks that the proofs follow from the definitions; whether the definitions say what the question means is a matter of reading.

## What is proved

The final statements are in [CIS/Main.lean](CIS/Main.lean). Here `V` is a finite type and `G` a simple graph on it.

```lean
/-- `x` and `y` cannot be separated by deleting fewer than `k` other vertices. -/
def Insep {V : Type} (G : SimpleGraph V) (k : ℕ) (x y : V) : Prop :=
  ∀ (S : Set V), S.ncard < k → ∀ (hx : x ∉ S) (hy : y ∉ S),
    (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩

theorem connected_inseparable_of_average_degree
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (k : ℕ) (hk : 3 ≤ k)
    (h : (2 * k - 3) * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    ∃ X : Finset V, k ≤ X.card ∧ (∀ x ∈ X, ∀ y ∈ X, Insep G k x y) ∧
      (G.induce (X : Set V)).Connected

theorem edge_bound_of_no_connected_inseparable
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k) (hn : k - 1 ≤ Fintype.card V)
    (no : ¬ ∃ X : Finset V, k ≤ X.card ∧ (∀ x ∈ X, ∀ y ∈ X, Insep G k x y) ∧
      (G.induce (X : Set V)).Connected) :
    2 * G.edgeFinset.card + (k - 1) ^ 2 ≤ (2 * k - 3) * Fintype.card V

theorem average_degree_bound_sharp (k : ℕ) (hk : 3 ≤ k) (d : ℝ) (hd : d < 2 * (k:ℝ) - 3) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n ∧
      d * n ≤ 2 * (G.edgeSet.ncard : ℝ) ∧
      ∀ X : Finset (Fin n), (∀ x ∈ X, ∀ y ∈ X, Insep G k x y) → X.card < k
```

- The first is the claimed partial answer: the average-degree half.
- The second is the stronger edge bound (Theorem A of the written proof).
- The third is the sharpness statement behind "2k-3 is the best possible average degree": below it, some graph has no (<k)-inseparable set of k vertices at all, connected or not.

Non-vacuity: `CIS/Main.lean` applies the first theorem to the complete graph on 2k-2 vertices, so its hypothesis can be met for every k >= 3.

## Differences from the written proof

- The written proof cites Kőnig's theorem. The Lean proof uses Hall's theorem from Mathlib in that step, so no outside result is assumed.
- Lean works with separations of a graph given as a graph and a vertex set, and counts ordered adjacent pairs, so its edge quantities are twice those on paper.
- Sharpness uses the same graph as the written proof.

No error was found in the written proof.

## What is not proved

- The minimum-degree half of the question.
- Anything about connected k-blocks (maximal inseparable sets).
- That the result is new. Lean says nothing about this.

## Files

| File | Content |
|---|---|
| `CIS/Basic.lean` | definitions, separations, counting |
| `CIS/Blocks.lean` | replacement, transfer between graphs, Theorem M implies Theorem A |
| `CIS/Counter.lean` | minimal counterexample, sections 4 and 5 |
| `CIS/Side.lean` | side graphs, section 6 and start of section 7 |
| `CIS/Count.lean` | rest of section 7, counting of section 8, Theorem M |
| `CIS/Main.lean` | the statements above |

## Checking it

Lean 4.34.1 and a built Mathlib at commit d13f23b723:

```
RECHECK=1 MATHLIB_PACKAGES=<packages folder> ./build.sh
```

[replay-log.txt](replay-log.txt) is the output of a clean run of that command: every module builds and is replayed by `leanchecker`, and each final theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `native_decide` or added axiom.

The method of the proof is largely J. Devine's (arXiv 2612.22879v1); see [the written proof](../proof.md). Code Apache 2.0.
