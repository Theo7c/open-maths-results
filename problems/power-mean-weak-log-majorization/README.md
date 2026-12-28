# Lim–Pálfia power means of negative order: monotonicity in the exponent under weak log-majorization

*Work in progress, 28 December 2026. Text CC BY 4.0, code Apache 2.0, except two Lean lemmas adapted under the MIT licence ([notice](lean/THIRD-PARTY-NOTICES.md)).*

**Status:** The theorem is also [proved in Lean](lean/README.md), by a different argument from the written one. The written proof is reviewed by AI only and has not itself been checked in Lean. Not human-peer-reviewed. Novelty is not established and no priority is claimed. The monotone convergence was announced without proof in S. Kim's ICIAM 2023 abstract; see below.

**Claim.** Let A_1, ..., A_n be positive definite m x m matrices, w a positive probability vector, and t in [-1, 0). For 0 < p <= q,

  P_t(w; A^q)^{1/q}  is weakly log-majorized by  P_t(w; A^p)^{1/p},

that is, for every k = 1, ..., m the product of the k largest eigenvalues of the left side is at most that of the right side. P_t is the Lim–Pálfia power mean: for t in (0, 1] it is the unique positive definite solution of X = sum_j w_j X #_t A_j, and P_t(w; A) = P_{-t}(w; A^{-1})^{-1} for t in [-1, 0). This is the inequality left open in M. Jeong and S. Kim, "Weak log-majorization and inequalities of power means", Electron. J. Linear Algebra 39 (2023) 607–620 (arXiv:2307.15315), Remark 3.11. With their limit theorem it gives that P_t(w; A^p)^{1/p} increases to the log-Euclidean mean in the weak log-majorization order as p decreases to 0.

**Earlier announcement.** S. Kim's abstract for ICIAM 2023 (Tokyo, talk 03621, minisymposium 00484, https://iciam2023.org/registered_data?id=00484) states that "the Lim-Palfia's power mean of negative order converges increasingly to the log-Euclidean mean with respect to the weak log-majorization", without a proof. The journal paper, accepted afterwards, still lists the needed inequality as open. We found no published proof; only the authors can say whether an unpublished one exists.

**What is not claimed.** Nothing for t > 0 (proved in the source), no log-majorization (determinants differ in general), nothing in infinite dimensions, and no novelty; see [PRIOR-ART.md](PRIOR-ART.md).

| Field | Status |
|---|---|
| Source of the question | Jeong–Kim, ELA 39 (2023), Remark 3.11; arXiv:2307.15315v1 |
| Paper proof | [proof.md](proof.md) |
| Review | Two independent AI reviews from different model families, both "holds": GPT 6.2 Sol (OpenAI) and, blind, Gemini Helium (Google); details and limits in [PROVENANCE.md](PROVENANCE.md) |
| Human peer review | Not done |
| Numerical checks | [verify/check.py](verify/check.py), floating point, no violation found; [output](verify/check_output_2026-12-28.txt) |
| Novelty | Unestablished; bounded [prior-art search](PRIOR-ART.md); earlier announcement without proof credited above |
| Lean formalisation | [Complete for the theorem](lean/README.md), by a different argument; it does not check the steps of proof.md. Statement compared with the question by Claude and Gemini Helium, not by a human |
| Upstream proof PR | None |

All text and the proof were produced by AI models, coordinated by Theo7c. See [provenance](PROVENANCE.md) for the review record and its limits.
