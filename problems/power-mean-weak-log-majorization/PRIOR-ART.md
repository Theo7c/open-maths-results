# Prior art: Lim–Pálfia power means of negative order, monotonicity in the exponent

AI agents (Claude) searched on 28 December 2026: a first pass at about 11:30–11:50 UTC, and a fresh pass at about 15:35–16:30 UTC. **We found no published proof of the inequality. A search cannot prove novelty, and none is claimed.**

## The question and an earlier announcement

- **Source.** M. Jeong and S. Kim, "Weak log-majorization and inequalities of power means", Electron. J. Linear Algebra 39 (2023) 607–620, [doi 10.13001/ela.2023.8133](https://doi.org/10.13001/ela.2023.8133); [arXiv 2307.15315](https://arxiv.org/abs/2307.15315), v1 only, rechecked 28 December 2026. Remark 3.11 of the published paper says the monotone convergence to the log-Euclidean mean "remains an open problem", and states the inequality proved here. The arXiv introduction also calls it an open question. We read both: the PDF of the journal version, and the TeX of v1.
- **Earlier announcement, without proof.** S. Kim, ICIAM 2023 (Tokyo), talk 03621 in minisymposium 00484, abstract at https://iciam2023.org/registered_data?id=00484: "the Lim-Palfia's power mean of negative order converges increasingly to the log-Euclidean mean with respect to the weak log-majorization."
  - The abstract gives no proof, formula or range.
  - The journal paper was accepted after the talk (received 7 August 2023, accepted 18 November 2023) and still lists the inequality as open.
  - We credit the announcement. Only the authors can say whether an unpublished proof exists. We did not contact them.

## Closest related work (different statements)

| Work | What it proves | Why it is not this result |
|---|---|---|
| M. Tomamichel, [arXiv 2608.08850](https://arxiv.org/abs/2608.08850) v1 (2026), Theorem 1.2 | For −1 ≤ r < 0, λ(P_r(w; A)) is weakly log-majorized by the scalar power mean of the input eigenvalues | Its bound uses the input eigenvalues only. It never compares P_t(A^q)^{1/q} with P_t(A^p)^{1/p}, and it does not mention Remark 3.11. Its public Lean code, [Negative-Power-Means](https://github.com/marcotom/Negative-Power-Means), proves that theorem; two lemmas of our Lean proof follow it |
| Ercan, [Zenodo 25657087](https://zenodo.org/records/25657087) (deposited 26 December 2026) | λ(P_{t/r}(A^r))^{1/r} is weakly majorized by λ(P_t(A)) for 0 < t ≤ 1, 1 ≤ r ≤ 2, with a weaker form for all r ≥ 1 | It covers positive orders only, changes the order along with the power, and uses weak majorization, not weak log-majorization. Inversion does not turn it into our inequality. We read its statements, not its proofs |
| Jeong–Kim (2023), the source | The case t in (0, 1], and the limit theorem | This result is the t in [−1, 0) case they left open |
| Kim–Mer, [arXiv 2605.16876](https://arxiv.org/abs/2605.16876) | Uses monotonicity of P_t in the order t (Loewner order) | Not monotonicity in the exponent p |
| Hwang–Kim, [arXiv 2407.07438](https://arxiv.org/abs/2407.07438) | Near-order relations for other power means | Cites Jeong–Kim lemmas only |
| Gan–Kim, Wasserstein means (Conj. 5.7), discussed in `the-omega-institute/trureturing` (file `Library/Eigenstructure/gankim2024wasserstein.md`, issue #19050) | A 2×2 counterexample to a conjecture about Wasserstein means | A different statement, which cites 2307.15315 only as related |

These were judged not relevant from their descriptions: Zenodo 25593492 (analyticity of Karcher and power means), Zenodo 25235602 (two-variable Hiai problems), Zenodo 24764906 (Rényi versus arithmetic power means, Hiai Problem 4.15).

## Where we searched

1. **GitHub, via one shared, queued search tool** (code, repositories, issues and pull requests). One idea per term. Latest run 28 Dec 2026, finished 18:18Z: every search answered (tool status COMPLETE). The tool reuses recent answers: the repository and issue answers date from 17:30Z, the code answers from 15:36Z ("2307.15315") and 17:18Z ("Lim-Palfia power mean"). Every hit was opened. **Code search was narrowed** (agreed with the project owner): code was searched only for "2307.15315" and "Lim-Palfia power mean"; "weak log-majorization power means" and "Jeong Kim Remark 3.11" were searched in repositories and issues/PRs only, **not checked in code**. Results:
   - Repositories: no hits for any term.
   - Issues/PRs: the Gan–Kim Wasserstein counterexample (the-omega-institute/trureturing issue #19050 and PR #19086; a different mean, listed above); tomato414941/truth-mines PR #1169 (SU(N) logarithmic means in lattice gauge theory; unrelated, read).
   - Code, "2307.15315": the same trureturing library file (above); an arXiv metadata copy of the source (ndthanh308/IntroDS_LAB, read: title and abstract only); seven dataset or log files in unrelated repositories (arXiv listings, classifier data, run outputs) that contain the number as data.
   - Code, "Lim-Palfia power mean": omar7550/ml-optimization-frontiers, package `bourin-hiai-2014-operator-mean-log-supermajorization` (prior-art.json read, dated 4 Dec 2026). It treats the Bourin–Hiai eigenvector-ordering conjecture for Kubo–Ando means; Lim–Pálfia means appear there only through Tomamichel arXiv:2608.08850 (listed above). Nothing on monotonicity in the exponent p or on Remark 3.11. Its proof.pdf was searched and read in part (28 Dec 2026): it compares A σ B with means of the sorted eigenvalues for two matrices, and we found nothing that compares different exponents p.
   - A search answering is not proof that no other copy exists.
2. **Wording variants.** Web searches on Lim–Pálfia power mean monotonicity, negative-order weak log-majorization, log-Euclidean convergence, forum wording and AI-proof wording. No MathOverflow or Math StackExchange thread found.
3. **Source and later papers.**
   - arXiv API: author lists since 2023 for S. Kim, M. Jeong, Y. Lim, M. Pálfia, J. Hwang and F. Hiai, plus abstract queries.
   - The TeX of the closest papers, searched for the statement.
   - Citations: Semantic Scholar, Crossref, OpenCitations and OpenAlex (10 citing works), plus two OpenAlex text searches.
   - No proof seen.
4. **Deposits.**
   - DataCite: the arXiv number, "Lim-Palfia", "power mean" with "log-majorization" or "log-Euclidean", and "Hiai's problem".
   - Zenodo records; Hexagon (0 results); aixiv.online.
   - No proof seen.
5. **Collections of AI results.** Local copies of public problem and result repositories (including formal-conjectures, solved-conjectures, trureturing, OpenProblems collections), searched for the arXiv number, "Lim–Pálfia" and "Jeong–Kim" in file names and contents, one collection at a time (31 collections). The only file citing the arXiv number is the Gan–Kim Wasserstein note listed above; the other hits were the authors' names in reference lists of unrelated work. Two partial copies (facebookresearch/atlas-lean, prove2me/formalpedia) were checked by file name only. openai/math CONTENTS.md: no match.
6. **Problem registries.** Palomar ("Palfia": 0 results). Prove2Me and mathdiscoveries: front pages only, no match.

7. **Earlier Lean proofs.** One web search and one GitHub repository search ("log-majorization Lim-Palfia") found no Lean proof of this inequality. This check was brief.

## Not read or not searched

- Three closed citing papers, seen by title only: 10.1007/s43034-026-00532-x, 10.1007/s11117-025-01147-7, 10.1007/s00025-025-02491-6.
- conjectures.io (HTTP 522 on three tries) and the Evidence Press search (404).
- The `open-math-agents` statements folder: only partly listed, because the web listing stops at 1000 files.
- Semantic Scholar (rate-limited on the fresh pass).
- The ELA journal page, not re-read on the fresh pass.
- Any slides or notes of the ICIAM talk beyond the abstract.
- MathSciNet, zbMATH, Google Scholar, theses, and work not in English.
- GitHub code search for the two broad terms ("weak log-majorization power means", "Jeong Kim Remark 3.11"): not checked (code search narrowed; repositories and issues were searched). The proof.pdf of the omar7550 Bourin–Hiai package was read only in part.
- The Hiai–Petz (1993) inequality used in the proof was checked against its restatement in Carlen–Lieb, arXiv 1709.05450, eq. (1.6), not against the 1993 paper. The source paper was checked in its journal and arXiv versions. Other cited results were checked in arXiv versions only.

If you know of an earlier proof, please open an issue.
