# A domain that is 3-stage Euclidean but not 2-stage Euclidean

**Status: claimed answer (yes, with k = 3).** Checked in Lean. Found and reviewed by AI only; no human has reviewed it. No claim of novelty or priority.

## Question and claim

A *norm* on a commutative domain R is a map N: R → ℕ with N(a) = 0 exactly when a = 0. R is *k-stage Euclidean* for N if for all a, b with b ≠ 0 some division chain from (a, b) of length at most k has a last remainder of norm less than N(b). P. Glivický and J. Šaroch ([arXiv:1410.6746](https://arxiv.org/abs/1410.6746); Comm. Algebra 41, 2013) asked for a k-stage Euclidean domain that is not (k−1)-stage Euclidean, for k > 2.

**There is one with k = 3: an integral domain that is 3-stage Euclidean for some norm and 2-stage Euclidean for none** (`k_stage_answer`).

## How the construction goes

The ring is a union of a countable chain of subrings of the field Q(x₀, x₁, …), starting from ℤ.

1. For each a and b ≠ 0, adjoin new s, t and u = r/(b + tr), where r = a + sb. Then r = u(b + tr), so (a, b) has a division chain of length 3 ending in 0. The norm 0 at 0 and 1 elsewhere therefore makes the ring 3-stage.
2. For each nonzero nonunit b, adjoin a new t and b/t, so that b = yz with y = t and z = b/t.
3. An obstruction is carried up the chain: the construction preserves valuation-ring witnesses that in the end rule out y = c(z − qy) for all c and q in the union.
4. Take b = yz of least norm among the nonzero nonunits, and a = z². A 2-stage chain would give a remainder that is a multiple of z with smaller norm than b; since z is a nonzero nonunit, that remainder must be 0. A zero remainder at either step contradicts the obstruction. So no norm makes the ring 2-stage.

The Lean files are the proof; this outline is only a guide.

## Limits
- The claim is the Lean theorem only.
- Only k = 3 is addressed.
- Earlier work was searched with gaps: see [PRIOR-SEARCH.md](PRIOR-SEARCH.md).

## Checking it
Lean 4.33.1 and a built Mathlib at commit 0df444a360eaa60ab8c11dca51a86af692955474. From `lean/`:

    MATHLIB_DIR=/path/to/mathlib4 ./build.sh

It does not fetch Mathlib and trusts Mathlib's compiled files as found. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. [Statement.lean](lean/Statement.lean) is the statement; the proof is in [Steps.lean](lean/Steps.lean), [Extend.lean](lean/Extend.lean) and [Proof.lean](lean/Proof.lean).

## Who did what
- A first written proof: Claude Sonnet 5.6. Lean proof, by a different construction with the same overall plan: Claude Opus 5.6. The written proof is not included.
- Review: [GPT 6.2 Sol](reviews/review-gpt-sol.md) read the whole statement and proof (PASS WITH FIXES; the fixes were not re-reviewed).

## Credit
P. Glivický and J. Šaroch (the question); V. Čoupek, *Quasi-Euclidean domains*, thesis, Charles University 2013 (also posed it, with a candidate); Chen and Leu, J. Algebra 2011 (ω-stage examples that are not 2-stage); G. Cooke (k-stage Euclidean rings).
