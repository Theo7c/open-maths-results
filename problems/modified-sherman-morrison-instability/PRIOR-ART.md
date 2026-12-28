# Prior art

28 December 2026. A bounded search with several failed sources, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** No proof or disproof of the stability of MSM was found in what could be opened. **The algorithm is not new, and large numerical errors for it were reported in 1991** (next section). No novelty is claimed. The searches were about the question itself and were made before Theorem D was written; no separate search was made for its example.

**Govaerts (1991), read in full** (15 pages, [university repository copy](https://backoffice.biblio.ugent.be/download/8762726/8762728)): *Stable solvers and block elimination for bordered systems*, SIAM J. Matrix Anal. Appl. 12, 469-483.

- Its algorithm **BEC2** (section 4: Crout block elimination, the first x replaced by zero, one step of refinement), applied to the bordered matrix with blocks A, u, v^T, -1 and right-hand side (b, 0), is the MSM update.
- Section 4 runs it with forward substitution on the triangular matrices W_n (1 on the diagonal, -1 below, dimension n = 20 to 160). Figure 4 shows the relative error of x growing to order 1 as n approaches 120. So the method was already seen to fail numerically when A is extremely ill-conditioned and the dimension grows.
- The paper gives no error bound and no proof of failure for BEC2. Its error analysis is of a different algorithm (BEM). It says that in cases of practical interest the methods are accurate.
- Theorem D differs in being a proof, in fixed dimension 3, with e κ(A) and e κ(B) both tending to 0 as the precision grows.

**Not read, or no reading recorded:**

- W. Govaerts and J. D. Pryce, *Block elimination with one iterative refinement solves bordered linear systems accurately*, BIT 30 (1990), 490-507. According to Govaerts (1991) it shows that the related method BEC+1, with LU or QR solves, is accurate however ill-conditioned A is, except in rare cases. No open copy was found and the publisher page did not load. **This is the main remaining risk:** it may describe exceptional cases like ours.
- B. Hashemi and Y. Nakatsukasa, *Instability of the Sherman-Morrison formula and stabilization by iterative refinement*, arXiv:2510.01696 (search summary only).
- E. L. Yip, *A note on the stability of solving a rank-p modification of a linear system by the Sherman-Morrison-Woodbury formula*, SIAM J. Sci. Stat. Comput. 7 (1986), 507-513.
- D. Bindel's course notes for CS 4220 (Cornell, 2015), which the source cites for the link to bordered systems.
- arXiv:2504.04554 and arXiv:2509.07305: how much was read is not recorded.

**GitHub search: complete**, meaning every listed query was answered (28 December 2026). Repositories and issues were searched for the arXiv number, "Modified Sherman-Morrison" and "Sherman-Morrison backward stability"; code for the first two only (the third is too broad and was **not checked** in code). No proof or disproof of MSM stability was seen in any hit.

- **[google-deepmind/formal-papers-2026, arxiv/2609.12266](https://github.com/google-deepmind/formal-papers-2026/tree/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2609.12266)** is a Lean formalisation of the source paper (version 1), made by an AI system. It states the paper's error bounds and growth-factor criteria and reports five minor errors in the paper with counterexamples (one concerns a backward-stability criterion for SM, not MSM). Its README was read and its Lean files were searched by keyword and theorem name; nothing there settles whether MSM is stable. Theorem D does not use the statements it corrects. The Lean was not compiled here.
- The other code hits: extracted text and data from the source paper (tamnd/arxiv), arXiv and Google Scholar listing feeds, a list of arXiv identifiers, a note that cites the paper (Peeda/gsw) without settling the question, numerical data files matching the digits by chance, and three unrelated texts that mention a "modified Sherman-Morrison" formula. These were checked at the matching passages, not read in full.
- One issue hit, an unrelated arXiv listing feed.

| Source | How it was checked | Result |
|---|---|---|
| [arXiv:2609.12266](https://arxiv.org/abs/2609.12266) (the source) | full text read; quotes and version checked again on 28 December 2026 | only version 1 (10 September 2026) existed. It states the question as open; the authors write "We have been unable to construct adversarial examples in which MSM is either backward or forward unstable, despite targeted attempts to do so." |
| [arXiv:2510.01696](https://arxiv.org/abs/2510.01696) (the authors' earlier paper) | **search summary only, not read** | nothing on MSM stability seen |
| [arXiv:2504.04554](https://arxiv.org/abs/2504.04554) (Ma and others, on Sherman-Morrison-Woodbury stability) | found by web search; depth of reading not recorded | not about MSM |
| OpenAlex | one search, "Sherman-Morrison formula backward stability", since 2025; citing works | judged by title: the authors' earlier paper, a note on Sherman-Morrison-Woodbury stability and arXiv:2509.07305 were nearest, none on MSM. No work recorded as citing the source |
| Web search | the arXiv number, MSM stability, Govaerts and bordered systems, Sherman-Morrison-Woodbury stability 2025-2026 | no proof or disproof found |
| DataCite | the arXiv number; "Sherman-Morrison Hashemi" | only the source itself |
| Hexagon | "Sherman-Morrison" | no hits |
| openai/math, contents list | six terms, including the authors' names and the arXiv number | no hits |
| OpenProblemsInNLA, README and resolved list | the same terms | no hits |

**Failed or not done.**

- Semantic Scholar refused the requests (429). It was not checked.
- Earlier GitHub code searches that day were refused (429); the complete search above replaces them.
- Palomar returned thousands of unrelated entries, so its search was not usable.
- Other collections of AI-written proofs, Conjectures.io and Prove2Me were not checked.
- No search of Google Scholar, MathSciNet, zbMATH or question-and-answer sites is recorded.
- Govaerts's later work on bordered systems was not searched.
