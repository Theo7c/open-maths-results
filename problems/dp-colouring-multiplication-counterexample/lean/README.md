# Lean check: (a,1)-DP-colourable does not imply (2a,2)-DP-colourable

**Status: complete for the whole theorem of the [written proof](../proof.md).** The Lean code was written by Claude. The formal statements were compared with the source paper by two other AI models, and not by a human.

## Statements

```lean
def Erdos2 : Prop :=
  ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V) (a b t : ℕ),
    1 ≤ b → b ≤ a → 1 ≤ t → DPColorable G a b → DPColorable G (a * t) (b * t)

def Counterexample : Prop :=
  ∀ a : ℕ, 3 ≤ a → ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
    Fintype.card V = (a - 2) + 8 * (2 * a).choose 2 ^ (a - 2) ∧
    DPColorable G a 1 ∧ ¬ DPColorable G (2 * a) 2

theorem not_erdos2 : ¬ Erdos2
theorem counterexample : Counterexample
```

`Erdos2` is Question 4 of Dominik, Kaul and Mudrock, [arXiv:1910.03416v4](https://arxiv.org/abs/1910.03416v4), read as a statement; the name is the label in the source file of that paper. The definitions are in [DPM/Defs.lean](DPM/Defs.lean) and the main theorems in [DPM/Main.lean](DPM/Main.lean).

| Lean theorem | Content |
|---|---|
| `not_erdos2` | the answer to Question 4 is no |
| `counterexample` | for every a ≥ 3, some graph with (a−2) + 8·C(2a,2)^(a−2) vertices is (a,1)-DP-colourable but not (2a,2)-DP-colourable |
| `counterexample_121` | the case a = 3, with 121 vertices |
| `smallCase` | for a ≤ 2, an (a,1)-DP-colourable graph is (at,t)-DP-colourable for every t ≥ 1 |
| `coverColorable_iff_exact` | asking for at least b colours at each vertex is the same as asking for exactly b |

## Points to check

- A cover is defined by the source's four conditions. The matching between two fibres may be partial or empty.
- `counterexample` says that some graph with that many vertices works. The statement does not name the graph; its construction is in [DPM/Graph.lean](DPM/Graph.lean).
- Graphs may be of any finite size, and covers are not assumed to be finite.

## Not covered by Lean

- Anything for b ≥ 2, or for t ≥ 3 in the counterexamples.
- Whether 121 vertices is the smallest possible.
- The comparison with Hu and Li and with Gu and Xu in the [prior-art note](../PRIOR-ART.md), including the argument that a ≥ 11568 already follows from Hu and Li's method.
- The journal version of the source, which was not compared.
- Whether the result is new. No earlier Lean version was found in the text of seven large public Lean collections, or among GitHub repositories, issues and pull requests. GitHub's search inside files was run only for the paper's arXiv number. Google DeepMind's [formal-papers](https://github.com/google-deepmind/formal-papers) already defines DP-covers and DP-colourability with one colour per vertex in Lean. Nothing was copied from it.

**Differences from the written proof.** Colours are numbered from 0. For a = 2 the written proof quotes the fact that cycles are not (2,1)-DP-colourable. Lean quotes nothing: it proves directly that every edge of a (2,1)-DP-colourable graph is a bridge. So Lean confirms the statements, not each written step.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all 7 modules in Lean's kernel | passed |
| Axioms used by the theorems above | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none. The finite checks use `decide +kernel` |
| Statements compared with the source | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google): both say they match |
