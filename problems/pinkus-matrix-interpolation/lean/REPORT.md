# Lean report: Pinkus, Interpolation by matrices (ELA 11 (2004) 281-291)

The row claims that both conjectured interpolation tests (Sections 4 and 5) fail in general. Both failures are now proved in Lean. That the Section 4 test fails was already known (P. Galashin, 2017, reported by Karp and Williams, arXiv:1608.08288; printed by Mandelshtam, Pavlov and Pratt, arXiv:2307.09603; implied for the 4 x 4 case, by our own inference, by P. Wu, arXiv:1803.06825). AI-written; not peer reviewed; no novelty claim.

## Section 5, P-matrices (library `PINKUS`, unchanged)

`PINKUS.pinkus_conjecture_false`, and failure for every n >= 4, 3 <= k <= n-1. See README.md.

## Section 4, strictly totally positive matrices (library `PINKUSSTP`, new)

```lean
theorem stp_fails_two_vectors (m n : ℕ) (hm : 2 ≤ m) (hn : 4 ≤ n) : SufficiencyFails m n 2
theorem stp_fails_two_rows (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k < n) :
    SufficiencyFails 2 n k
theorem pinkus_stp_conjecture_false : ¬ PinkusSTPConjecture
```

`SufficiencyFails m n k`: there are k linearly independent x in R^n and k vectors y in R^m satisfying condition (4.1) with the end-sign rule, with no m x n STP matrix taking each x to its y. Definitions: `PINKUSSTP/Defs.lean`.

Reading choices, compared with the paper's text:
- STP: every minor is strictly positive.
- S⁻ discards zeros; S⁺ maximises over signs given to zeros; S⁺(0) = m in R^m, as in the paper.
- End-sign rule: required of every filling that attains S⁺(y), and not required when y = 0. This is the strictest reading, so the data satisfy any weaker one.

Non-vacuity: STP matrices of size 2 x n exist (`exists_stp_two_rows`); for two output rows, every x has some y with an STP interpolant (`exists_interpolable`); the zero matrix is not STP; the condition fails for x = (1,1), y = 0.

## Differences from the written proof

- k = 2: the same example as section 3 of `../stp-matrices-classification.md`, with the m rows of Y equally spaced on the segment. n > 4 by repeating the last coordinate of x and, for a given interpolant, adding its last two columns.
- k >= 3, two rows: a different argument. The written proof uses compactness of the Grassmannian and the variation-diminishing theorem. Lean instead uses explicit integer data: the known (n,k) = (4,3) example on four coordinates, and each further coordinate 4+i sent to the column (1, 3+i). Lean checks this argument, and GPT 6.2 Sol reviewed the statements against the paper.

No error was found in the parts of the written proof that were reused.

## Not proved in Lean

- STP failure for m >= 3 together with 3 <= k <= n-1. The written classification claims it; the row's claim does not need it.
- The positive STP cases (k = 1, k = n, m = 1, (n,k) = (3,2)) and the positive P-matrix cases (k = 1, 2, n).
- Anything about earlier work.

## Check it

    MATHLIB_PACKAGES=<built Lake packages with mathlib d13f23b7> ./build.sh

Lean 4.34.1. It builds both libraries and replays every module with `leanchecker`.
