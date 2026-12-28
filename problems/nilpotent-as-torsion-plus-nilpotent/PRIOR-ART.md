# Prior art

Searches made on 28 December 2026. **No earlier answer to the new case (characteristic 0, k >= 3) was found in the sources listed under "What was read". Novelty is not established:** the gaps are listed under "Not opened or not searched".

## What was read

| Source | How far | What it has |
|---|---|---|
| Danchev, García, Gómez Lozano, [arXiv:2301.06106v2](https://arxiv.org/abs/2301.06106) | LaTeX source | Asks the question (Open Question 2). Proves k = 2 over any field (Theorem 3.14) and every k in positive characteristic (Theorem 2.8). |
| Journal version, Linear Algebra Appl. 676 (2023) 44–55, [doi 10.1016/j.laa.2023.07.005](https://doi.org/10.1016/j.laa.2023.07.005) | Abstract and the passage on open questions | Same main results; still leaves rank at least n/k open. |
| Same authors, [arXiv:2302.12751](https://arxiv.org/abs/2302.12751) | Checked for this question | Invertible plus N^k = 0 exactly when the rank is at least n/k. The invertible part is not shown to be torsion. |
| Same authors, "On prescribed characteristic polynomials", [arXiv:2403.15138](https://arxiv.org/abs/2403.15138), Linear Algebra Appl. (2024) | Checked for this question | Changes a matrix by a square-zero matrix (k = 2) to prescribe its characteristic polynomial. Nothing found for k >= 3. |
| Same authors, "Decompositions of periodic matrices into a sum of special matrices", Electron. J. Linear Algebra 41 (2025) 174–180, [doi 10.13001/ela.2025.9099](https://doi.org/10.13001/ela.2025.9099) (arXiv:2404.02777) | Journal text in full | Periodic matrices as torsion plus square-zero (k = 2). Its counterexample over the real numbers is not nilpotent, so it does not conflict with the theorem here. |
| Same authors, matrices over finite fields of odd characteristic, [arXiv:2507.05762](https://arxiv.org/abs/2507.05762), Linear Algebra Appl. 730 (2026) 35–50 | Abstract | Diagonalizable plus square-zero over finite fields. |
| [google-deepmind/formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023), folder arxiv/2301.06106 | README, metadata, and the Lean statements of the two cited theorems | Lean formalisation of arXiv v2, including Theorems 2.8 and 3.14. Its README says Open Question 2 carries no proof claim. |

## What was searched

- **Citing papers.** OpenAlex lists five works citing the journal version: the 2024, 2025 (periodic) and finite-field papers above, plus arXiv:2604.15286 and arXiv:2611.24594 (see below). OpenCitations and Semantic Scholar were also used.
- **arXiv and web.** Danchev's arXiv papers on matrices, and web searches combining torsion, finite order, periodic or roots of unity with nilpotent, index k and rank n/k. No answer found.
- **Deposits and registries.** DataCite (first 50 results), Hexagon (no results), Palomar (first entries only). Nothing relevant seen.
- **MathOverflow and Mathematics Stack Exchange.** No relevant question found.
- **Collections of AI-written proofs on GitHub.** File names only, for the arXiv number, "Danchev" and "nilpoten", in about 20 repositories. No match seen. Five listings were incomplete, and one repository could not be opened.
- **GitHub repositories and issues.** Searches for "2301.06106", the title phrase, "fixed nilpotence" and "torsion matrices" found nothing relevant (28 December).

- **GitHub code** (28 December, 23:24 UTC). "2301.06106": 155 hits. The search tool lists only the first 100, and these were judged by file name: DeepMind's formalisation, our own Lean files, and data tables that contain the digits by chance. The other 55 were not seen. "Sum of Torsion Matrices and Matrices of Fixed Nilpotence": 3 hits, namely the same two projects and a paper that only cites the source. "torsion matrix plus nilpotent": none. The broader phrase "torsion matrices nilpotent" was searched in repositories and issues only (one unrelated hit).

## Not opened or not searched

- **Completion problems with prescribed characteristic polynomials**: Ball–Gohberg–Rodman–Shalom (1990), Rodman–Shalom, Gurvits–Rodman–Shalom, Zaballa (1989), Takahashi (1996), and Cravo's survey. Not read. They prescribe the characteristic polynomial of a matrix with some blocks fixed, which is close to the method used here. They could give another route to the result, or already contain it.
  Exact references (Crossref metadata, 28 Dec 2026; none of these was read):
  - M. Cravo, "Matrix completion problems", Linear Algebra Appl. 430 (2009) 2511–2540, doi 10.1016/j.laa.2008.12.029 (survey).
  - J. A. Ball, I. Gohberg, L. Rodman, T. Shalom, "On the eigenvalues of matrices with given upper triangular part", Integral Equations Operator Theory 13 (1990) 488–497, doi 10.1007/BF01210399.
  - K. Takahashi, "Eigenvalues of matrices with given block upper triangular part", Linear Algebra Appl. 239 (1996) 175–184, doi 10.1016/0024-3795(94)00182-0.
  - I. Zaballa, "Matrices with prescribed rows and invariant factors", Linear Algebra Appl. 87 (1987) 113–146, doi 10.1016/0024-3795(87)90162-5.
  - I. Zaballa, "Matrices with prescribed invariant factors and off-diagonal submatrices", Linear Multilinear Algebra 25 (1989) 39–54, doi 10.1080/03081088908817927.
  - L. Rodman, T. Shalom, "Jordan forms of completions of partial upper triangular matrices", Linear Algebra Appl. 168 (1992) 221–249, doi 10.1016/0024-3795(92)90295-L.
  - L. Gurvits, L. Rodman, T. Shalom, "Controllability and completion of partial upper triangular matrices over rings", Linear Algebra Appl. 172 (1992) 135–149, doi 10.1016/0024-3795(92)90023-4.
  - Also close by title: M. Krupnik, L. Rodman, "Completions of partial Jordan and Hessenberg matrices", Linear Algebra Appl. 212–213 (1994) 267–287, doi 10.1016/0024-3795(94)90406-5; M. Krupnik, A. Leibman, "Jordan structures of strictly lower triangular completions of nilpotent matrices", Integral Equations Operator Theory 23 (1995) 459–471, doi 10.1007/BF01203918.
  A second search (28 Dec 2026) still could not open any of them (Springer returned 503 for Ball–Gohberg–Rodman–Shalom). This is the main unchecked area.
- **Additive Deligne–Simpson problem**: Crawley-Boevey, math/0103101v5, read. Its Theorem 1 works over an algebraically closed field, for irreducible solutions with fixed conjugacy classes, so it does not give the result over Q. Gleizer (math.LA/0105184) and Kostov's papers were not read.
- **Two citing papers**, read in part: arXiv:2604.15286 (finite fields of characteristic 2, diagonalizable plus square-zero) and arXiv:2611.24594 (tripotent plus square-zero, characteristic 2). Both unrelated. A full list of citing papers could not be retrieved (Semantic Scholar returned 429).
- **arXiv:2404.02777**, abstract only: square-zero plus torsion at rank ≥ n/2, including over Q. This is the case k = 2 only.
- **The published source paper** (doi 10.1016/j.laa.2023.07.005) was not read in full, only its abstract and the passage on open questions. Its numbering may differ from arXiv v2.
- **A paper citing arXiv:2302.12751**: doi 10.1080/00927872.2025.2522161. Title only.
- **Google Scholar** returned nothing usable. Conjectures.io and Prove2Me were not searched.
- **Contents of the AI-proof collections** were not read; see the file-name limit above.

## Other limits on what is new

- Over the complex numbers, or any algebraically closed field of characteristic 0, the new case is a short exercise. The content is in fields such as Q.
- The Lean proof (see PROVENANCE.md) shows the answer is correct; it says nothing about whether it was found earlier.
- DeepMind's Lean files were read in part but not rerun.
