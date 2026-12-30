# Two conjectures of Pinkus on interpolation by matrices

*28 December 2026, updated 30 December 2026. AI-written and AI-reviewed. [Lean](lean/REPORT.md) verifies that both of Pinkus's proposed interpolation tests fail in general. The Section 4 failure was already known from Pavel Galashin's example, reported by Karp and Williams. AI wrote and reviewed the research notes. Claude wrote the Lean proofs, which received a separate AI review. The full parameter classifications have partial Lean coverage. This work has not been human peer reviewed and makes no novelty claim. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

A. Pinkus, *Interpolation by matrices*, Electronic Journal of Linear Algebra 11 (2004) 281–291. Section 4 conjectures that a sign-variation condition on given vectors (x_1, …, x_k linearly independent, in both sections) is sufficient for a strictly totally positive (STP) m × n interpolating matrix. Section 5 conjectures that max_i (Σ c_j y_j)_i (Σ c_j x_j)_i > 0 for all c ≠ 0 is sufficient for an interpolating P-matrix.

## What is claimed

**P-matrices:** the conjecture is true for k = 2 vectors in every dimension n ≥ 2, and false for every n ≥ 4 and 3 ≤ k ≤ n − 1 (an explicit integer example, with an exact certificate). **STP matrices:** the condition is sufficient exactly when k = 1, k = n, m = 1, or (n,k) = (3,2).

## What is not claimed

**That the STP conjecture fails is not new.** In another language it was known from P. Galashin's example of 2017, reported by Karp and Williams. By our own inference, a theorem of Wu also implies it for the square 4 × 4 case. Only the translation to Pinkus's wording, the positive case (3,2) and the full list of cases were not found elsewhere. The cases k = 1 and k = n are earlier results of others.

## Files

- [p-matrices-counterexample.md](p-matrices-counterexample.md): P-matrices, k ≥ 3: counterexample and exact certificate
- [p-matrices-two-vectors.md](p-matrices-two-vectors.md): P-matrices, k = 2: proof
- [stp-matrices-classification.md](stp-matrices-classification.md): STP matrices: the list of cases, with credits first
- [lean/](lean/README.md): Lean proofs that both tests fail, with what they do not cover
- `checks/`: exact checks of the P-matrix example, the two-vector construction and the STP examples; `stp2-search.py n m seconds seed` (for example `3 2 20 1`) is a numerical search used only as support.

## Background and credit

Pinkus. STP: Gantmakher and Krein; Gekhtman and Johnson (2004); Karp, [arXiv:1503.05622](https://arxiv.org/abs/1503.05622); Karp and Williams, [arXiv:1608.08288](https://arxiv.org/abs/1608.08288), who report Galashin's example (private communication, March 2017); Mandelshtam, Pavlov and Pratt, [arXiv:2307.09603](https://arxiv.org/abs/2307.09603), who print it; P. Wu, [arXiv:1803.06825](https://arxiv.org/abs/1803.06825). P-matrices: Fiedler and Pták; Johnson and Smith (2001) for k = 1; Sykes (2006) and Johnson (2007), reported for n ≤ 3.
