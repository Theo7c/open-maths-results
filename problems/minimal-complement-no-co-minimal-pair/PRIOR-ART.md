# Prior art

28 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** No earlier answer to Q3 (part 3 of the Theorem) was found in the sources listed. Part 1 was known and part 2 is close to known work. **Main weakness: the journal version of the question has not been read. It could word the question differently or answer it.**

## What was already known

| Source | What it has | Overlap |
|---|---|---|
| Burcroff and Luntzlara, [arXiv:2006.12481v2](https://arxiv.org/abs/2006.12481) (TeX read) | Q3, left open; bounded-below sets with arbitrarily large gaps are in co-minimal pairs | the question |
| Chen and Yang, SIAM J. Discrete Math. 26 (2012) 1532-1536, Theorem 1 (read as quoted in the source) | every set of integers unbounded above and below has a minimal complement | **covers part 1** |
| Zhou, [arXiv:2010.12162](https://arxiv.org/abs/2010.12162), Proposition 2; Proposition 6 in the journal version, [Electron. J. Combin. 30(4) (2023) P4.34](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v30i4p34) | sets mN ∪ F, with F finite and in one class mod m, arise as minimal complements | **related to part 2**; our F is infinite. Its theorem on two-sided sets has a size condition that our C does not meet. No mention of co-minimal pairs in its text |
| Biswas and Saha, [arXiv:1906.05837](https://arxiv.org/abs/1906.05837), Lemma 2.1 | 2Z ∪ {1} has a minimal complement but never arises as one, so it is in no co-minimal pair | weaker separation; does not answer Q3, which asks for a set with both properties |

## Searches (28 December 2026)

| Where | Terms | Result |
|---|---|---|
| Papers | arXiv searches; papers citing the source (14) and Zhou (8); text of 14 related arXiv papers searched for "co-minimal" and their questions listed | no answer to Q3 |
| Repeat for this note | three web searches on Q3 and the 2025-26 papers; [arXiv:2607.27059](https://arxiv.org/abs/2607.27059) and [arXiv:2610.26608](https://arxiv.org/abs/2610.26608) searched again; the authors' 2020 conference handout; Chen and Ding, *On a problem of Nathanson on nonminimal additive complements*, Bull. Aust. Math. Soc. (web text searched for "co-minimal") | no answer to Q3; co-minimal pairs appear only in reference titles, if at all |
| Deposits | DataCite (author names, "minimal additive complement", "co-minimal pair"); Hexagon | nothing relevant; for one author only the first 25 of 46 records seen |
| AI-result collections | `openai/math` contents; `google-deepmind` formal-papers; Graph-Theory-LLM-Proofs; issues and pull requests of seven collections | no answer found; branches not searched |
| Registries | Palomar | nothing relevant |
| Question sites | MathOverflow and Mathematics Stack Exchange, two phrasings | nothing relevant |
| GitHub repositories, issues and pull requests | 2006.12481; "part of a co-minimal pair"; "co-minimal pair"; "minimal additive complement" | 0; 0; 0 and 29; 1 and 4 hits. **All 34 opened, none on Q3** (list below) |
| GitHub code | 2006.12481; "part of a co-minimal pair" (answered 17:57 UTC); "co-minimal pair" (earlier round) | 10; 0; 4 hits. **All 14 opened, none on Q3** (list below) |

## GitHub hits, each opened (28 December 2026)

The search reported COMPLETE at 17:57 UTC. Every stored hit was then opened: for code, the file was downloaded and the matching line read; for issues and pull requests, the page's text was read by program for the key words and by eye at its start and at the matches. No new search was made. Comments that GitHub hides behind "load more" were not expanded (seen on one unrelated page).

**Hits that touch the subject (6 of 48):**
- epoch-research/LeanOpenProblems-results, `nt_ids.txt`: a bare list of arXiv numbers; our source is one entry, with no comment
- jpsaha/home, `papers.bib`: J. P. Saha's own publication list; three co-minimal papers with Biswas, all known; nothing on Q3
- AlexenderSokolov/cross-theory-formal-database, `source0.tex`: a copy of arXiv:2607.27059; the phrase "co-minimal pair" is only in its references
- sciknoworg/llms4subjects: library record of a book containing Biswas and Saha, "Infinite co-minimal pairs in the integers and integral lattices"
- Carl-Aslund/modular-complement-bash: scripts for minimal complements in the integers mod n; only its one-line README was read; nothing on Q3 there
- bguanmath/ArXiv_MathNT, issue 356: arXiv listing of 31 July 2026; the match is arXiv:2607.27059

**Unrelated (the other 42):** 9 code files where the digits of the arXiv number occur by chance, 1 code file on another subject, and 32 issues and pull requests that share only words with the search (other mathematics, language data, software and similar). None is about additive complements.

## Not checked

- **Journal version of the source**, J. Number Theory 247 (2023) 15-34: the journal version of the question has not been read; it could word the question differently or answer it. Only the ScienceDirect preview was readable.
- **2025-26 papers seen only as previews or titles:** Ma and Chen, J. Number Theory 284 (2026) 178-187; He and Tang, Discrete Math. 349 (2026) 115121, and its corrigendum; Chen and Tang, Ramanujan J.; Guo and Tang, Bull. Aust. Math. Soc. 112 (2025) 410-417 and Acta Arith. 224 (2026) 159-172; Phuc, Bull. Aust. Math. Soc. (2026).
- GitHub code search was narrowed on purpose: "minimal additive complement" and 2010.12162 were not searched in code.
- Earlier Lean work: a bounded search on 28 December 2026 found no Lean version of this result, which does not show that none exists. A program searched the .lean and .md files of seven public collections; "co-minimal pair" and the paper number occur in none. One of them, formal-papers, already defines minimal additive complements in Lean and has criteria for eventually periodic sets; its statements were listed, its proofs not read, and nothing was copied from it. GitHub code search for "co-minimal pair" in Lean files was not completed.
- Conjectures.io (server error), Prove2Me (front page only), mathdiscoveries.org, aixiv (no usable answer), Google Scholar, MathSciNet, zbMATH.
