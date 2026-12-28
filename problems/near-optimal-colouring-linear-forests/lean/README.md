# Lean check: near optimal colouring and linear forests

**Status: complete for every forest H, which is the published question.** Graphs H with a cycle are not covered; Ju and Huang had settled them. The Lean code was written by Claude. The formal statement was compared with the arXiv text of the question by two AI models, one of them from another company, and not by a human.

## Statements proved

```lean
def ForestStatement : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (W : Type) [Finite W] (H : SimpleGraph W), H.IsAcyclic →
    ((NearOptimalColourable fun _ G => IndFree H G ∧ IndFree (cliqueMinusEdge n) G) ↔
      ShortLinearForest H)

def Theorem6 : Prop :=
  ∀ n m : ℕ, 4 ≤ n → 1 ≤ m →
    NearOptimalColourable fun _ G => IndFree (eightPaths m) G ∧ IndFree (cliqueMinusEdge n) G
```

`ShortLinearForest H` says that H is a disjoint union of paths, each on at most 8 vertices. The statements are in [PTDMAXP/Defs.lean](PTDMAXP/Defs.lean), with the basic definitions in [PTDMAXP/NineDefs.lean](PTDMAXP/NineDefs.lean). `forestStatement` and `theorem6` are proved in [PTDMAXP/Main.lean](PTDMAXP/Main.lean).

- `Theorem6` is Theorem 6 of [linear-forests.md](../linear-forests.md), the positive half.
- `ForestStatement` is Corollary 7 there, for forests.
- Theorem 1 and Corollary 2 of [counterexamples-p9.md](../counterexamples-p9.md) are proved in [PTDMAXP/Nine.lean](PTDMAXP/Nine.lean).
- Gyárfás's theorem on graphs with no long induced path, which the written proof cites, is proved here too.

## Where Lean takes another route

Lean follows the structure of the written proof, but replaces some steps, so **it does not check every written step**. No gap or false step was found in the written proof.

- One Ramsey theorem replaces every passage to a large subset, and the random choice in the last lemma. The constants differ from the written ones.
- Lemma 2 averages over all large cliques at once.
- A weaker covering statement replaces König's theorem.
- Some cases are divided differently.

## Not covered by Lean

- Corollary 7 for graphs H with a cycle.
- Explicit constants, and the remarks in the written proofs.
- That the statement is the one asked for in the source paper. That is a matter of reading the source; the journal version was not compared.
- Anything about earlier work.

## Earlier Lean work on the source paper

[google-deepmind/formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023/tree/1e0b608323/arxiv/2303.18003) has an AI-written Lean formalisation of the source paper's own theorems. It already defined near optimal colourable families and K_n − e in Lean. Its `thm_dividing_two` (Theorem 2(2) of the paper) covers graphs H with a cycle, the case missing here. It calls Problem 1 an open problem and does not treat it. No code from it is used here.

We found no earlier Lean proof of the answer. The search was limited: GitHub repositories, issues and code were searched on 28 December 2026 for the arXiv number and "near optimal colourable".

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 29 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Claude Sonnet (Anthropic) and Gemini Helium (Google): matches, with the limits above |
