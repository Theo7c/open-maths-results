# Lean check: the modified Sherman-Morrison algorithm is not stable with partial pivoting

**Status: complete for Theorem D of the [written proof](../proof.md) and its corollary on fused Steps 7 and 8, and for the failure of backward and forward stability, when A is solved by Gaussian elimination with partial pivoting (GEPP).** Theorems A, B and C are not in Lean. The Lean code was written by Claude. The formal statements were compared with the source paper by two other AI runs, and not by a human.

## Statement

```lean
def Unstable : Prop :=
  ∀ (fused : Bool) (η : ℝ), 0 < η → ¬ BackwardStable 3 fused η ∧ ¬ ForwardStable 3 fused η

def FullStatement : Prop := TheoremD ∧ Unstable

theorem msm_full : FullStatement
```

The question is from Hashemi and Nakatsukasa, [arXiv:2609.12266v1](https://arxiv.org/abs/2609.12266v1). All the definitions, including `TheoremD`, `BackwardStable` and `ForwardStable`, are in [MSM/Defs.lean](MSM/Defs.lean), and the theorem is in [MSM/Main.lean](MSM/Main.lean).

| Lean statement | Content |
|---|---|
| `TheoremD` | for all p ≥ 20 and p/3 < k ≤ 2p/5, the 3×3 example of Theorem D: a run of the algorithm exists, and every run satisfies the paper's solver assumption with c_s = 1, has a nonzero computed β, and has errors above the stated bounds, with Steps 7 and 8 stored or fused |
| `Unstable` | with GEPP the algorithm is neither backward nor forward stable, already for 3×3 systems, stored or fused, and however small ε_M κ₂(A) and ε_M κ₂(B) are required to be |

## Points to check

- The arithmetic is binary floating point with p-bit significands, rounded to nearest with ties to even. The exponent is unbounded, so there is no overflow or underflow.
- O(·) is read as one constant that works for all 3×3 inputs and all precisions from some point on.
- Only runs that satisfy the paper's solver assumption, with c_s = 1, and have a nonzero computed β are considered. This makes instability harder to show, not easier.
- Sums may be added in any order and with any bracketing.

## Not covered by Lean

- Solves by QR, complete or rook pivoting, and conditions on A other than small ε_M κ₂(A). These stay open.
- Theorems A, B and C of the written proof, and its side remarks, such as the constant 0.3 in the solver assumption.
- Multiplying by a rounded reciprocal of a pivot, fused operations inside the solves or in Steps 3, 4 and 6, and extended-precision sums. These are not modelled.
- How the algorithm behaves on typical problems.
- Whether the result is new. The algorithm goes back to Govaerts (1991): see [prior art](../PRIOR-ART.md).

**Differences from the written proof.** Lean bounds the inverse of B through its explicit entries, not the Sherman-Morrison formula. It shows that certain sums are exact by counting multiples of a spacing, not by quoting Sterbenz's lemma. The last limit uses p = 5j and k = 2j only. No gap was found in the part of the written proof that Lean covers.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all 14 modules in Lean's kernel | passed |
| Axioms used by `msm_full` | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statements compared with the source | Gemini Helium (Google) read the arXiv text and says this version matches, with remarks only. Claude Sonnet (Anthropic, same family as the author) said the same of an earlier version, with two requests: state the bound on κ₂(A), and exclude runs with computed β = 0. Both were then added, and Claude did not check the new version |
