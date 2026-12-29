# Prior art: Lam–Pylyavskyy Conjecture 6.3 (1′), (2′), (5′)

AI agents (Claude) searched on 28 and 29 December 2026. **A search cannot prove novelty, the search is not complete, and no novelty is claimed.** "Nothing found" means only that no earlier proof was found in the sources listed. Times are UTC.

## Group 1: GitHub

Searched 28 December 2026 (UTC), complete: every search was answered.

| Search | Terms | Result |
|---|---|---|
| Repositories | "1104.4998", "cylindrical electrical networks", "Lam Pylyavskyy conjecture 6.3", "annular network response matrix recoverable" | 0 hits each |
| Issues and pull requests | same four terms | 0 hits each |
| Code, "cylindrical electrical networks" (20:23) | | 9 hits in 4 repositories, all opened: an arXiv metadata dump (the source's own abstract), two publication-list data files, and our own records. None proves or refutes a part of Conjecture 6.3. |
| Code, "1104.4998" (20:21) | | 179 hits. Opened: an arXiv metadata dump (the source's abstract), a reference list in a copy of arXiv:1203.1256 (cites the source; no result on Conjecture 6.3), a citation-graph file (edge 1203.1256 → 1104.4998), and our own records. The other listed hits are numeric data files where the digits occur by chance. **Limit:** 79 hits beyond the first 100 were not listed and not read. |

The code search was narrowed: the two broad terms were searched only in repositories and issues, not in code.

## What is already known

| Item | Source |
|---|---|
| Existence statement of the repaired (1′) (every network has the response of a lensless one), with a sketch | Kenyon, [arXiv:1203.1256](https://arxiv.org/abs/1203.1256), Thm 5.1 |
| Disc versions of the closure results and of "closure order = rank order" | Lam, [arXiv:1402.6261v4](https://arxiv.org/abs/1402.6261v4), Thms 4.14, 4.16, 5.8 |
| Disc versions of closures, covers and grading | Alman–Lian–Tran, [arXiv:1309.2697](https://arxiv.org/abs/1309.2697) |
| Disc models of two cases of the induction in NOTE7.md; disc Eulerian theorem | Lam, [arXiv:1406.5671](https://arxiv.org/abs/1406.5671), Lemmas 4, 5 and Theorem 1 |
| Unweighted annular relative (closed curves only) | Chang–Cossarini–Erickson, [arXiv:1707.04683](https://arxiv.org/abs/1707.04683), §4.1 |
| Cells of the same shape, radii and their ordering, for oriented cylinder networks | Lam–Pylyavskyy, [arXiv:1008.1949](https://arxiv.org/abs/1008.1949), Section 8 |
| Alman–Lian–Tran Conj. 3.3.1 (disc) follows from Lam's theorem; **not a result of these notes** | Lam, arXiv:1406.5671, Theorem 1 |

## Result by result

Verdicts: **analogue** = a disc or unweighted version is known, the annular statement was not found; **not found** = nothing found in the sources listed (not the same as new).

| Result | Verdict |
|---|---|
| Counterexample to the first sentence of (2′) (NOTE.md Theorem 1) | not found |
| Absorption as an exact move (NOTE2.md Lemma 5) | not found as a move; the idea is in Kenyon's combing proof |
| Normal form of stuck diagrams; (1′) under reading (B) (NOTE2.md Theorems 6, 7) | analogue |
| Repaired (1′) (Theorem 8) | statement known with a sketch (Kenyon); a complete proof not found |
| Repaired (2′) move list; R-matrix as two absorptions (Theorem 9, Prop. 10) | not found |
| (5′) as sets and homeomorphisms (NOTE2.md Prop. 11, NOTE3.md Theorems 12, 13) | analogue |
| Unbounded number of loops; exact number κ(H); strand replacing absorption (NOTE3, NOTE4, NOTE6) | not found |
| Closures of strata; grading and covers (NOTE4.md Theorem 17, NOTE5.md Theorem 22) | analogue |
| Not Eulerian on the cylinder (NOTE5.md Prop. 24) | not found |
| Closure order = rank order (NOTE7.md Theorem 36, Cor. 38) | analogue |
| Base case of that order (NOTE7.md Prop. 32) | not found |

## Marberg's order is different

Marberg, [arXiv:1709.07996](https://arxiv.org/abs/1709.07996), orders involutions of the affine symmetric group by Bruhat order. This is the setting of NOTE7.md Prop. 37 with one boundary circle and m = 0. A hand check with four wire ends per period (our comparison, not a statement from the paper): write the three pairings as separate (12)(34) = 2143, crossed (13)(24) = 3412, nested (14)(23) = 4321.

- Bruhat order: 2143 < 3412 < 4321 (nested on top).
- Uncrossing order used here: smoothing the crossed pair gives both others, so 2143 < 3412 > 4321 (crossed on top).

So the two orders are neither equal nor dual on the same set. Only pp. 1–3 and the statements of Section 8 were read.

## Searches done

| Group | What was done, and its limit |
|---|---|
| Source | arXiv:1104.4998v1 read in the parts used (Sections 2, 4, 5.1, 6) |
| Named papers | Text search and passages, not read in full: arXiv 1709.07996, 1402.6261, 1406.5671, 1008.1949, 0812.0840, 1203.1256, 1309.2697, 1803.06217. Earlier in the day also parts of 1812.01517 and de Graaf–Schrijver (1997) |
| Citations | Semantic Scholar (1104.4998, 1008.1949) and OpenAlex (1104.4998, Lam–Pylyavskyy loop groups I, Lam 1402.6261, Kenyon): **titles only**. The OpenAlex citing lists of 1008.1949 and Alman–Lian–Tran were not pulled |
| Text screening | arXiv 2607.05576, 2408.03431, 2108.12692, 2611.15043, 2609.14385, 1905.03522, 1707.04683, 2003.00649: only 1707.04683 relevant |
| Topic search | arXiv API, OpenAlex and web searches on annular and cylindrical electrical networks, closure orders, affine involutions, periodic matchings, winding and absorption: nothing further |
| DataCite, 29 December | "electrical networks" together with "cylindrical" or "annular" in the abstract: 6 records, only the source is relevant |
| Deposits | DataCite, Hexagon, Zenodo (one Zenodo query got no response); aixiv front page only |
| AI-result collections | File names in public trees; several trees truncated (trureturing, open-math-agents, formalpedia, OpenProblemsInNLA, openai/math); kiwi-math-slopdrop returned 404; other branches not read |
| Issues and pull requests | "electrical" in a few AI-result repositories: nothing relevant |
| Earlier GitHub repository, issue and PR searches | "cylindrical electrical network", "annular electrical network", "Pylyavskyy electrical", "1104.4998", "uncrossing order": one hit, on a different paper. Code search was not part of this pass; see Group 1 |
| Registries | Palomar; prove2.me and mathdiscoveries front pages; conjectures.io answered HTTP 522 |
| A second, separate search (15:12) | Abstracts, titles and search results only, no full papers: nothing found for the counterexample; the known parts are those listed above |

## Not read or not searched

- GitHub code search: 79 of the 179 hits for "1104.4998" were not listed or read; the two broad terms were not searched in code.
- The journal (SIAM) version of the source, and the published version of Kenyon's paper.
- Geck–Pfeiffer (Adv. Math. 102, 1993), cited through He–Nie; its theorem number is unconfirmed.
- Hass–Scott (1994).
- T. George's papers beyond their titles.
- arXiv 1411.7425 and 0901.0020; "2n to 1 Graphs" (REU, 2004).
- The literature on affine involutions and periodic matchings beyond the pages of Marberg named above. **This is the likeliest place for overlap.**
- Theses (Kim on the uncrossing order, Su, Chang). Jekel's report read in part.
- Lee Marshall and graph-theory-AI repositories.
- Most citing papers themselves.
- MathSciNet, zbMATH, Google Scholar, MathOverflow and Stack Exchange.

If you know of an earlier proof, please tell us.
