# Lean check: the Boolean dimension of the Boolean lattice has order n

**Status: complete for the published question and for Theorem 7.1 of the [written proof](../proof.md).** The Lean code was written by Claude. The earlier statements (all but those in `BDIM/Numeric.lean`) were compared with the source paper by two other AI runs. On 31 December 2026 GPT 6.2 Sol (OpenAI) compared all of them, the ones about 0.0126 included. No human has.

**Credit.** The method is that of Chattopadhyay, Lovett and Vinyals, ["Equality alone does not simulate randomness"](https://doi.org/10.4230/LIPIcs.CCC.2019.14) (CCC 2019). The linear lower bound is theirs in substance: see the [note](../README.md).

## Statement

```lean
def LowerBound : Prop :=
  ∀ (n d : ℕ) (α : ℝ), 1 / 2 < α → α < Real.logb 2 3 - 1 → HasBooleanRealizer (Lat n) d →
    (n : ℝ) * (Real.logb 2 3 - 1 - α) / Real.logb 2 (2 / ((4 : ℝ) ^ α - 2)) ≤ d

def UpperBound : Prop := ∀ n : ℕ, HasBooleanRealizer (Lat n) n

def OrderOfMagnitude : Prop :=
  (∀ n, HasBooleanRealizer (Lat n) (bdim (Lat n))) ∧
    (fun n : ℕ => (bdim (Lat n) : ℝ)) =Θ[Filter.atTop] fun n : ℕ => (n : ℝ)

theorem lowerBound : LowerBound
theorem upperBound : UpperBound
theorem orderOfMagnitude : OrderOfMagnitude
```

The question is Question 1 of Briański, Hodor, La, Micek and Michno, [arXiv:2307.16671v2](https://arxiv.org/abs/2307.16671v2): "What is the order of magnitude of bdim(B_n)?" The definitions and statements are in [BDIM/Defs.lean](BDIM/Defs.lean). The theorems are in [BDIM/Main.lean](BDIM/Main.lean), [BDIM/Upper.lean](BDIM/Upper.lean) and [BDIM/Numeric.lean](BDIM/Numeric.lean).

| Lean theorem | Content |
|---|---|
| `lowerBound` | Theorem 7.1: every Boolean realizer of B_n has size at least n(log₂3 − 1 − α)/log₂(2/(4^α − 2)), for every α in (1/2, log₂3 − 1) |
| `upperBound` | B_n has a Boolean realizer of size n |
| `orderOfMagnitude` | the minimum that defines bdim(B_n) is attained, and bdim(B_n) = Θ(n) |
| `numericBound`, `numericBdim` | every realizer of B_n has size at least 0.0126 n, so bdim(B_n) ≥ 0.0126 n, for every n |
| `rounding` | the lower-bound formula at α = 0.52, divided by n, lies strictly between 0.0126 and 0.01261 |

## Points to check

- `HasBooleanRealizer` is the paper's main definition: d linear orders and any fixed function of the d answers decide x ≤ y for all pairs, including x = y. The orders need not extend inclusion.
- The paper mentions "almost equivalent" variants of the definition in a footnote. Lean does not treat them.
- The paper defines realizers for posets with at least two elements. Lean allows any poset, which only affects n = 0.

## Not covered by Lean

- The paper's better upper bound ⌈5n/6⌉. Lean proves the weaker bound n, which is enough for Θ(n).
- That α = 0.52 is close to the best α, and the best value 0.01262 at α = 0.5184: these stay computed.
- The communication-complexity statements (Lemma 3.1 and Remark (a)), Remark (b) and the n = 6 computation.
- Lemmas 7.3 and 7.4 as worded: see below.
- Whether the result is new: see [prior art](../PRIOR-ART.md).

**Differences from the written proof.** Lemmas 7.3 and 7.4 build a partition into rectangles and then count. Lean bounds the count directly, by induction on the number of orders and then on the number of rows, with the same splits, constant and final bound. The upper bound uses n explicit orders instead of the cited ⌈5n/6⌉. No gap was found in the part of section 7 that Lean covers.

## Check it

With the packages folder of a built Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612` (Lean 4.34.1):

    MATHLIB_PACKAGES=<that folder> RECHECK=1 ./build.sh

The script builds from an empty `.lake/build`, replays the modules in Lean's kernel with `leanchecker`, and writes [replay-log.txt](replay-log.txt). See [REPORT.md](REPORT.md).
