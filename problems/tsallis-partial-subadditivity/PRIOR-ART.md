# Prior art: Besenyei–Petz partial subadditivity of quantum Tsallis entropy

> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed.

AI agents (Claude) searched on 28 December 2026, with a shorter repeat on 29 December. **No earlier proof for general q > 1 was found in the sources listed. The search is not complete, a search cannot prove novelty, and none is claimed.** Times are UTC.

## Source and closest earlier result

- **Source.** A. Besenyei, D. Petz, Linear Algebra Appl. 439 (2013) 3297–3305, [doi 10.1016/j.laa.2013.03.035](https://doi.org/10.1016/j.laa.2013.03.035), inequality (8), p. 3303 (journal edition read). It proves product states for q > 1, and q = 2 with 2×2 factors.
- **Closest earlier result.** A. Ileri, S. Demir, Oper. Matrices 16(2) (2022) 299–307, [doi 10.7153/oam-2022-16-23](https://doi.org/10.7153/oam-2022-16-23) (full text read). **The q = 2 case, in all dimensions and for all T ≥ 0, is theirs** (Theorem 1). On p. 306 they call q > 1, q ≠ 2 "the most important problem that remains".
- **Trap: their abstract omits "q = 2".** It says they prove "this inequality" for density matrices in M_m ⊗ M_n. The body of the paper shows that only q = 2 is proved.

## Related work (different statements)

| Work | How it differs |
|---|---|
| Audenaert, [arXiv 0705.1276](https://arxiv.org/abs/0705.1276) (read in full) | Norm inequality and the case T = I only |
| [arXiv 1403.7062](https://arxiv.org/abs/1403.7062) (Petz–Virosztek), [arXiv 1405.7885](https://arxiv.org/abs/1405.7885) (Pitrik–Virosztek) | Other Tsallis (strong) subadditivity inequalities, with no operator T on one factor |
| [arXiv 2003.04520](https://arxiv.org/abs/2003.04520) (published as [doi 10.1016/j.laa.2022.01.006](https://doi.org/10.1016/j.laa.2022.01.006)), [arXiv 2111.14626](https://arxiv.org/abs/2111.14626) | Both cite the source. The theorem statements of the arXiv versions were read on 29 December: partial trace, determinant and norm inequalities for block matrices, in first powers; no Tsallis powers |
| [arXiv 2611.15431](https://arxiv.org/abs/2611.15431) | Recorded as a different statement |
| Morelli–Huber, [arXiv 2612.17074](https://arxiv.org/abs/2612.17074) | Linear operator inequalities (first powers, the r = 1 type); no Tsallis q. The r = 1 case of (L_r) is of a known type and is not claimed as new |

## Groups 2–6 (fresh check, 15:57–16:19)

| Group | What was done, and its limit |
|---|---|
| 2. The question in other words | Web search. MathOverflow and Stack Exchange only through general web search |
| 3. Source and papers | Ileri–Demir read in full; no later citations of it (OpenAlex, Semantic Scholar) |
| 4. Deposits | aixiv not really searched; Hexagon address unknown in this pass |
| 5. AI-result collections | Local full copies searched for "Besenyei" and "partial subadditiv": no hit. `atlas-lean` and `formalpedia` are partial copies and were checked by file name only |
| 6. Registries | Palomar database did not load; conjectures.io answered HTTP 522; Prove2Me and mathdiscoveries front pages only |

## Earlier passes the same day

These ran before the fresh check (about 11:17–13:26), partly before the general proof existed. None found a proof or counterexample for general q.

- Citing works of Besenyei–Petz: 7 (Semantic Scholar; OpenAlex 7). None claims general q by title.
- DataCite, Zenodo, Hexagon (0 results) and arXiv API queries; nothing relevant seen.
- Bounded numerical searches found no counterexample (floating point).

## Group 1: GitHub

**COMPLETE, 2026-12-28T17:48Z (automated GitHub search): 0 hits in every search that was asked.**
- Repositories and issues: 0 hits for all four terms ('10.1016/j.laa.2013.03.035', 'partial subadditivity Tsallis', 'Besenyei Petz conjecture', 'Tsallis relative operator entropy subadditivity'), asked 16:24-16:25Z.
- Code: 0 hits for '10.1016/j.laa.2013.03.035' (17:22Z) and 'partial subadditivity Tsallis' (17:48Z).
- **Code search was narrowed:** the broad terms 'Besenyei Petz conjecture' and 'Tsallis relative operator entropy subadditivity' were NOT checked in code search.
- No hits, so nothing to open. "No hits" does not mean new.

Earlier in the day some GitHub searches ran (several code searches were refused with HTTP 429); this complete run supersedes them.

## Repeated before the Lean proof was added, 29 December

- **GitHub** (complete, 02:27 UTC). 'partial subadditivity Tsallis' and the source's DOI: no hits in repositories or issues; in code, only our own files. 'Besenyei Petz': no hits in repositories or issues. 'Tsallis entropy Lean': five issues or pull requests. The descriptions of three were read: [QICLean](https://github.com/LionSR/QICLean/pull/1379) (Tsallis relative entropy), [TauCeti](https://github.com/TauCetiProject/TauCeti/pull/69799) (the q-logarithm of a real number) and a review of an unrelated MathOverflow question; the other two were judged by title. None states inequality (8). The last two terms were not checked in code search.
- **Citing papers.** Semantic Scholar lists 7 papers citing the source. None claims general q by title.
- **arXiv.** A search for "partial subadditivity" returned nothing.

## Not read or not searched

- **GitHub code search, broad terms:** 'Besenyei Petz conjecture' and 'Tsallis relative operator entropy subadditivity' not checked in code (narrowed search, above).
- A. Besenyei, "A note on a trace inequality for positive block matrices" (2013), a technical report cited by Ileri–Demir: unread. A web search on 29 December found no copy, and the author's site is closed to outside visitors.
- Two Milne-type papers citing Besenyei–Petz (2024, 2026): seen by title only.
- MathOverflow and Stack Exchange directly; aixiv beyond its front page; Hexagon in the fresh pass.
- Palomar in the fresh pass, conjectures.io, and Prove2Me and mathdiscoveries beyond their front pages.
- Partial copies of `atlas-lean` and `formalpedia` beyond file names.
- MathSciNet, zbMATH and Google Scholar.

If you know of an earlier proof, please tell us.
