# Prior art

28 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** No earlier proof of all three conditions was found in the sources listed. That every finite abelian group is an autocentre (condition (i), apart from finiteness of the larger group, which is not stated) was announced earlier by Brescia. **The preprint cited for it has not been read; it could word the question differently or answer it. This is the main weakness of this note.**

## Brescia's preprint (checked first)

M. Brescia, *On the absolute centre and the autocommutator subgroup of a group*, [Ars Math. Contemp. 27 (2027) #P1.01](https://doi.org/10.26493/1855-3974.3554.51c) (received 1 March 2025, online 25 November 2026; also hdl 11588/1019414), read in the journal's open copy: "We also mention that every finite abelian group can occur as the autocentre of a group [2]." Reference [2] is "M. Brescia, On groups with finitely many automorphisms, 2025, preprint."

| Where we looked for the preprint | Result |
|---|---|
| Web search, four queries (title; title with author; subject; ResearchGate and Academia wording) | only the reference above, never the preprint |
| arXiv: author query in math.GR; phrase "finitely many automorphisms"; author page | not there |
| Crossref (title and author); DataCite (phrase; author) | not there |
| OpenAlex search | not there |
| MaRDI list of the author's papers | not listed |
| The university repository (iris.unina.it) | refused our automated requests (403); not worked around, so **not checked directly** |
| Semantic Scholar | refused (429); **not checked** |
| Google Scholar, MathSciNet, zbMATH | **not checked** |

Unknown, therefore: its proof, whether its groups are finite, and whether it covers conditions (ii) and (iii). The author was not contacted. Brescia is credited with announcing that every finite abelian group is an autocentre, not with a finite witness.

## Other sources

| Source | What it has |
|---|---|
| [arXiv:2310.12372](https://arxiv.org/abs/2310.12372) | the conjecture; Theorem 1.1 proves the cyclic case. One arXiv version only |
| Journal version, [Comm. Algebra 52 (2024) 1826-1831](https://doi.org/10.1080/00927872.2023.2274954) | the conjecture is there too, as reported by the final reviewer; we did not read the journal text ourselves |
| [arXiv:2303.15636](https://arxiv.org/abs/2303.15636) | the authors' earlier paper: definition of completely f-realisable groups |
| [arXiv:2612.10229](https://arxiv.org/abs/2612.10229) | a later paper citing the source; text searched, nothing on the conjecture |
| Brescia, Ferrara, Russo, [Adv. Group Theory Appl. 19 (2024) 177-189](https://doi.org/10.32037/agta-2024-013) | text searched, nothing on the conjecture |
| [google-deepmind/formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023), folder arxiv/2310.12372 | Lean version of the source, arXiv v1. Proves Theorem 1.1 (cyclic groups). States the conjecture but leaves it unproved; some consequences are proved assuming it. Its README reports errors in arXiv v1, in Section 2 (Theorem 2.1, Corollaries 2.2 and 2.3, Theorem 2.4, for general ZM-groups) and in one step of the Section 3 proof of Theorem 1.1, which it repairs; **our proof uses neither section** |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), AbsoluteCenter.lean | general facts on absolute centers; theorem names read, no realisation of non-cyclic groups |

## Queries (28 December 2026, second round, 16:03 to 16:50 UTC)

| Place | Terms | Result |
|---|---|---|
| Web search, 8 queries (four of them for the preprint, above) | the conjecture; "completely L-realisable"; absolute center with MathOverflow and Math.SE; with AI proof and Lean | the source and its predecessor; no proof |
| arXiv API | autocentre; source id; Brescia; finitely many automorphisms | nothing relevant |
| OpenAlex, 4 searches | groups with finitely many automorphisms autocentre; absolute center finite abelian group realisable; completely realisable groups absolute center; autocentre finite abelian group automorphism | source and the two Brescia papers; nothing else relevant |
| Crossref | absolute center finite abelian groups realisable, from 2024; source record | nothing relevant; two citations counted, not listed |
| DataCite | "absolute center" with groups; autocentre | only the source |
| Hexagon | absolute center; autocentre | 0 |
| Palomar | absolute center | its search ignores the words and returns the whole list: **not usable** |
| Local copies of 25 public proof collections | source number; L-realisable; autocentre; absolute center of | only the DeepMind files above. For prove2me/formalpedia and facebookresearch/atlas-lean only file names could be searched |
| GitHub repositories and issues | 2310.12372; completely L-realisable; absolute center finite abelian group; autocentre; groups with finitely many automorphisms; autocentre finite abelian group | 140 hits, 13 of them not seen; none of the others appears to concern the conjecture |
| GitHub code | 2310.12372; completely L-realisable | source number: 12 hits, 8 of them the DeepMind files above and 4 unrelated to the conjecture; phrase: 0 |

An earlier round the same day (13:39 to 13:56 UTC) also covered Semantic Scholar citations (3 papers), OpenAlex citations (4), the Stack Exchange API and GitHub code for "absolute centers of finite groups" and "autocentre finite abelian". It found no proof of the conjecture.

## Not checked

- Brescia's preprint (above): has not been read; it could word the question differently or answer it.
- **GitHub code search was narrowed** in the second round to the two exact terms shown. A later code search for "autocentre" (23:28 UTC) gave 8112 hits, nearly all about cars and web addresses; the tool lists only the first 100. Most of those were seen, by file name only, with nothing relevant; the other 8012 were not seen. *Not checked in code:* "absolute center finite abelian group", "groups with finitely many automorphisms", "autocentre finite abelian group". For "autocentre", 13 GitHub issue hits beyond the first 100 were not seen. Of the rest, some were not listed by our search tool and most were judged by title only.
- Refused in the second round: Semantic Scholar (429), the Stack Exchange API (limit reached; web search used instead), iris.unina.it (403).
- Google Scholar, MathSciNet, zbMATH, Conjectures.io, Prove2Me, Nilradical, Evidence Press, aixiv and mathdiscoveries.org were not searched or could not be.
- Collections not in the local copies: lefttosolve2/open-math-agents, aadrianvv/kiwi-math-slopdrop, ai-math-results, the graph-theory-AI repositories. In the local copies, only the latest version of the main branch, no pull requests.
