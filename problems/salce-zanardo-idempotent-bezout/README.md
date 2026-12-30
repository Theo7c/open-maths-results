# A domain with idempotent factorisation that is not Bezout (Salce–Zanardo conjecture)

**Status: claimed disproof.** Checked in Lean. Found and reviewed by AI only; no human has reviewed it. No claim of novelty or priority.

## Claim

A ring has property ID_2 if every singular 2×2 matrix over it is a product of idempotent matrices. L. Salce and P. Zanardo, *Products of elementary and idempotent matrices over integral domains*, Linear Algebra Appl. 452 (2014) 130–152, conjectured (section 4; Open problem 7(4)) that an integral domain with ID_2 is a Bezout domain.

**This is false: there is a commutative integral domain that has ID_2 and is not Bezout** (`salce_zanardo_false`).

## The ring and the argument

Let S be the nonzero polynomials in Q[X] all of whose divisors have even degree. For an integer d let O(d) be the fractions f/s with s in S and deg f ≤ deg s + d. The ring is R = O(0), a subring of Q(X).

1. If A, B in Q[X] are coprime, one can choose V irreducible of large degree and U of controlled degree with AV + BU irreducible (Eisenstein at two primes).
2. This gives a degree-controlled reduction for graded unimodular pairs. When the target degree a is even, the reduction produces an element with an inverse in O(−a).
3. A nonzero singular matrix over R factors as γ u vᵀ with u, v unimodular in the graded sense.
4. Using step 2, it is a product of three rank-one idempotents. The zero matrix is the single idempotent 0.
5. The ideal (1/q, X/q), with q in S of degree 2, is not principal, by a degree count.

The Lean construction gives three rank-one idempotents for every nonzero singular matrix and uses the single factor 0 for the zero matrix. The theorem does not state a length bound.

## Limits and prior work
- The claim is the Lean theorem only.
- That R is a Prüfer domain with torsion class group follows from known work on holomorphy rings (Roquette 1973). We found nothing stating that it has ID_2 or that the conjecture fails. See [PRIOR-SEARCH.md](PRIOR-SEARCH.md), including what was not read.
- We have not checked whether the bound of three is known.

## Checking it
Lean 4.33.1 and a built Mathlib at commit 0df444a360eaa60ab8c11dca51a86af692955474. From `lean/`:

    MATHLIB_DIR=/path/to/mathlib4 ./build.sh

It does not fetch Mathlib and trusts Mathlib's compiled files as found. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. [Statement.lean](lean/Statement.lean) is the statement; the proof is [Poly.lean](lean/Poly.lean) and [Proof.lean](lean/Proof.lean).

## Who did what
- Lean proof: Claude Opus 5.6.
- Reviews: [GPT 6.2 Sol](reviews/review-gpt-sol.md) read the whole statement and proof (PASS WITH FIXES: wording and comments; the fixes were not re-reviewed). [Gemini Helium](reviews/review-gemini-helium.md) checked the statement and build, not every line.

## Credit
Salce and Zanardo (the conjecture); L. Cossu and P. Zanardo (earlier partial cases and the observation that proving ID_2 for a non-principal real quadratic integer ring would disprove the conjecture, [arXiv:1810.00639](https://arxiv.org/abs/1810.00639), [arXiv:1910.01893](https://arxiv.org/abs/1910.01893)); P. Roquette (holomorphy rings); Magurn, van der Kallen and Vaserstein, Lenstra, and Estes and Guralnick (non-principal Dedekind rings with stable range one).
