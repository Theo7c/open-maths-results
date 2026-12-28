# Prior art

28 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** No earlier answer to either question found in the sources listed. The argument is short, so an unnoticed earlier proof is a real possibility.

| Source | What it has |
|---|---|
| [arXiv:2404.18122](https://arxiv.org/abs/2404.18122) | the questions; Main Theorem: for finite S, ℤ × S has countably many subdirect products exactly when S is regular. v1 is the only arXiv version. The [journal version](https://doi.org/10.1017/S0004972724000613) (online 4 October 2024) still asks both questions |
| [arXiv:2311.04994v3](https://arxiv.org/abs/2311.04994v3) | Main Theorem and Proposition 3.11: ℤ × ℤ has continuum many semigroup subdirect products up to isomorphism. A route to the counterexample in (a); it does not discuss a finite factor. Credited |
| [arXiv:1803.08091](https://arxiv.org/abs/1803.08091) ([journal](https://doi.org/10.1017/S1446788718000605)) | Theorem E: the case ℕ × S. Question 4.2 asks the version of (b) with one fixed infinite factor; Theorem B settles its subdirect-product part for ℕ₀² only. Credited. Read in the arXiv version |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), `Subdirect.lean`, `FiniteStructure.lean`, `IntSubsemigroup.lean` | Lean files that cite arXiv:2404.18122. By their descriptions and (for the third) its list of theorems: general facts on subdirect products, structure of finite semigroups, and the classification of subsemigroups of ℕ and ℤ. No answer to either question seen; the Lean proofs were not read |
| [google-deepmind/formal-papers-2024](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2404.18122) | a Lean version of the source paper, including its Main Theorem (ℤ × S). Its README says the three questions at the end of Section 5 are left unformalized, so it does not answer them. Only the README was read. The separate Lean proof of our theorems does not use it |

## Searches on 28 December 2026

| Where | Query | Result |
|---|---|---|
| arXiv | record of 2404.18122; abstracts with "subdirect" and "semigroup", newest first | only v1; 8 papers, the one later paper (September 2025) is on semigroup rings, by its title unrelated |
| Citing papers | Semantic Scholar and OpenCitations for 2404.18122; Crossref count | none |
| Citing papers | OpenAlex, for all three papers above | 8 works, none answers the questions by title. One, *Lattice paths and submonoids of ℤ²*, also checked by abstract: a different topic |
| Citing papers | Semantic Scholar for 1803.08091 | 9 entries, none answers the questions by title |
| OpenAlex text search | "subdirect products finite semigroup countably many"; "subdirect products infinite cyclic group finite regular semigroup" | first 25 of 358 and of 209, by title: nothing beyond the papers above |
| Web | four searches on the wording of the questions, later work, and an AI-made answer | nothing beyond the papers above |
| DataCite deposits | "subdirect products" AND semigroups; Clayton AND subdirect | 5 records each, all earlier papers or the source |
| Registries | Palomar and Hexagon, "subdirect" | Palomar none; Hexagon 8 titles, none on this |
| AI-result collections | an index of 23 public collections, for "2404.18122"; the contents list of one of them, for "subdirect" | only the three Lean files above; nothing in the other 22 collections |
| Front pages only | Evidence Press, aiXiv, Is It Solved, Prove2Me | no mention of "subdirect"; their full contents were not searched |
| GitHub: repositories, issues and pull requests | "2404.18122"; "countably many subdirect products"; "S0004972724000613" (15:42-15:47 UTC) | none |

## Not searched or not readable

- **GitHub code search, 28 December 2026, narrowed.** Repositories and issues: 0 hits for every term. Code: the search for the source paper's own arXiv number (2404.18122) was **not checked**, because GitHub timed out on it twice (the narrower terms below did complete). Searched instead: the arXiv number of the companion paper (2311.04994), the phrase "countably many subdirect products", and the exact title of the source paper. Two wide terms ("subdirect products semigroup", "semigroups countably many subdirect products") were not searched in code.
  - Phrase search, 13 code hits, all opened or judged by file: the source paper's formalisation in `google-deepmind/formal-papers-2024` (its README says the three closing questions are left unformalized); `Subdirect.lean` in `google-deepmind/formal-papers` (general infrastructure only; its witnesses concern the integers; it does not mention the questions); two arXiv listing feeds (`ehijano/rss_fetch`, 2 hits) that quote only the abstract of the source paper; and 3 files of our own work on these questions. Nothing answers the questions.
  - Title search, 7 code hits: the same three places (the formalisation README, the arXiv listing feed, our own file). Nothing new.
  - Companion-number search (2311.04994), 12 code hits: 2 of our own files, 6 in an arXiv listing feed (an abstract of the companion paper, which is about infinite factors and does not address the questions), and 4 files that are unrelated data (judged by file name only: a spreadsheet of papers, a physics run, a PDF test corpus, an epidemic-model result file).
  - An answer that exists only inside a repository file could still have been missed, because the number search failed.
- MathSciNet, zbMATH and Google Scholar were not searched. An answer, or the same question in other words, could be there.
- MathOverflow and Mathematics Stack Exchange directly (their search refused us today); only through a web search.
- Conjectures.io could not be opened (server error 522). It could list an answer.
- Semantic Scholar's citing list for 2311.04994 (rate limit); OpenAlex was used instead.
- The contents of `prove2me/formalpedia`, `facebookresearch/atlas-lean` and `lefttosolve2/open-math-agents` were not read; any of them could hold an answer. In the 23 collections, only the default branch was searched, except for one where a second branch was included.
- Papers citing the sources were judged by title, except where stated, so an answer inside one of them could have been missed.
