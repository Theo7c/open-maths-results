# Lean report: Boolean dimension of the Boolean lattice

31 December 2026. AI-written. Not peer reviewed. Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Proved

`bdim (B_n)` is the Boolean dimension of the lattice of subsets of an n-element set (definitions in `BDIM/Defs.lean`).

```lean
def LowerBound : Prop :=
  ∀ (n d : ℕ) (α : ℝ), 1 / 2 < α → α < Real.logb 2 3 - 1 → HasBooleanRealizer (Lat n) d →
    (n : ℝ) * (Real.logb 2 3 - 1 - α) / Real.logb 2 (2 / ((4 : ℝ) ^ α - 2)) ≤ d
def UpperBound : Prop := ∀ n : ℕ, HasBooleanRealizer (Lat n) n
def OrderOfMagnitude : Prop :=
  (∀ n, HasBooleanRealizer (Lat n) (bdim (Lat n))) ∧
    (fun n : ℕ => (bdim (Lat n) : ℝ)) =Θ[Filter.atTop] fun n : ℕ => (n : ℝ)

noncomputable def c52 : ℝ :=
  (Real.logb 2 3 - 1 - 13 / 25) / Real.logb 2 (2 / ((4 : ℝ) ^ (13 / 25 : ℝ) - 2))
def NumericBound : Prop :=
  ∀ n d : ℕ, HasBooleanRealizer (Lat n) d → (126 / 10000 : ℝ) * n ≤ d
def NumericBdim : Prop := ∀ n : ℕ, (126 / 10000 : ℝ) * n ≤ bdim (Lat n)
def Rounding : Prop := (126 / 10000 : ℝ) < c52 ∧ c52 < 1261 / 100000

theorem lowerBound : LowerBound
theorem upperBound : UpperBound
theorem orderOfMagnitude : OrderOfMagnitude
theorem rounding : Rounding
theorem numericBound : NumericBound
theorem numericBdim : NumericBdim
```

The rounding in the written proof ("about 0.0126 at α = 0.52") is true: the value is between 0.0126 and 0.01261, so `0.0126 n` is a valid lower bound and not only an approximation. No error was found in the written statement.

Non-vacuity: `BDIM/Numeric.lean` checks that B_80 has realizers and that `2 ≤ bdim (B_80) ≤ 80`.

## Differences from the written proof

- Lemmas 7.3 and 7.4 are replaced by a direct induction on the count, with the same splits and constant.
- The upper bound is n, by explicit orders, which is enough for Θ(n).
- The number is obtained from rational bounds on the logarithms and on 2^(1/25). The large integer power inequalities are checked by the kernel (`decide +kernel`).

## Not proved in Lean

- The upper bound ⌈5n/6⌉. It is **cited** from Briański, Hodor, La, Micek and Michno, arXiv:2307.16671v2, Theorem 5, and rests on orders found by those authors, which are not copied here.
- That 0.52 is near the best choice of α, and the best value 0.01262 at α = 0.5184 (computed).
- The communication-complexity statements (Lemma 3.1, Remarks (a) and (b)) and the n = 6 computation.
- Novelty or priority.

## What may be claimed

In Lean: for every n, `0.0126 n ≤ bdim(B_n) ≤ n`, so `bdim(B_n) = Θ(n)`; and the lower-bound formula for every α in (1/2, log₂3 − 1). Cited, not in Lean: `bdim(B_n) ≤ ⌈5n/6⌉`. The method is that of Chattopadhyay, Lovett and Vinyals (CCC 2019).

## Checks

Saved run: `replay-log.txt` (clean build, `leanchecker` replay of the nine modules with content, source checksums). `BDIM.lean` only imports them. The six theorems use only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide` or added axiom. GPT 6.2 Sol (OpenAI) compared the new statements with the source and rebuilt the package on 31 December 2026; no human has.
