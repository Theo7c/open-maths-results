# Prior art

28 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** No earlier answer to Question 5.2 was found in the sources listed. **Two relevant papers could not be read in full** (next table); this is a main weakness of this note.

## Papers checked first

| Source | What it has | How we read it |
|---|---|---|
| Araujo, Branco, Fernandes, Gomes, Ruskuc, [Semigroup Forum 63 (2001), 49-62](https://doi.org/10.1007/s002330010053) | Example 3.4: a non-finitely-presented union of two finitely presented parts, namely {a} x U and {b,c,0} x U with U any infinite finitely presented semigroup. The second part is not free, so this does not answer the question. Also a positive theorem on band unions (below) | **Not read in full.** Paywalled; the publisher's page gave an error (503) and ResearchGate refused (403), each tried once and not worked around; an author's page has only the citation. The example is taken from the thesis, pp. 28-29. The question itself was asked in 2012 by one of its authors (Ruskuc) |
| Abu-Ghazalh, thesis, St Andrews 2013, [hdl 10023/3687](https://research-repository.st-andrews.ac.uk/handle/10023/3687) | Chapter 6: only "balanced" semigroups (Definition 6.1.1: eight defining equations, all between words of length 2); exactly six are such unions, all finitely presented and residually finite. Chapter 10, Question 2 (p. 147) asks our question again, "what if we removed this condition" | text searched and the relevant parts read; also read by the final reviewer |
| Abughazalah, *A classification of unions of the free semigroup in two generators in the ideal case*, Math. Reports (Bucharest) 22 (2020), 341-350 | A search summary of the abstract says: up to isomorphism only two such semigroups, with finite presentations. The final reviewer reports that it assumes eight equations of the balanced kind and that a part is an ideal. In our example neither part is an ideal, so there is no conflict | **Full text not found by us**; the catalogue page showed no text and the journal site refused (403). We rely on the final reviewer |
| Gray and Ruskuc, [arXiv:1003.3176](https://arxiv.org/abs/1003.3176), Example 5.6 | a union of two residually finite parts (a group with identity adjoined, and a zero semigroup) that is not residually finite | example read |
| [arXiv:1205.6169v2](https://arxiv.org/abs/1205.6169) | the question; the rank 1 case | read; journal version not opened |

## The Golubov trap

The introduction of [arXiv:1505.02149](https://arxiv.org/abs/1505.02149) says that Golubov showed "a semigroup which is a disjoint union of residually finite subsemigroups is residually finite". That would settle (b) at once, but **it is false as stated**: Example 5.6 of Gray and Ruskuc is a counterexample. The source paper and the thesis quote Golubov (1975) correctly, for parts that are residually finite *groups*. Free semigroups are not groups, so Golubov does not answer (b). Our proof does not use him. We did not open Golubov's paper.

## A positive theorem that our example must avoid

If every product of two parts lies inside a single part (a "band" union), finitely many finitely presented parts give a finitely presented union. This is credited to Araujo et al. in [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), file BandUnion.lean, which proves it in Lean (from arXiv:2404.05244). There is no conflict with Theorem 1: there, products of an element of S_1 with an element of S_0 fall in both parts (b_1 a_0 is in S_0, a_1 a_0 is in S_1).

## Queries (28 December 2026)

| Place | Terms | Result |
|---|---|---|
| Web search, 8 queries | the 2001 paper; the question in words; the 2020 paper (4); AI proof, Lean, MathOverflow | only the papers above and rank 1 papers |
| OpenAlex citations | of 1205.6169 (8), of the thesis (0), of the 2001 paper (25) | judged by title: none on this question |
| OpenAlex search, 4 queries | disjoint unions free semigroups; finiteness conditions for unions of semigroups; generators and relations for unions; copies of the free semigroup of rank two | nothing further, judged by title, first 10 to 25 results |
| Crossref | the author with "semigroups union"; the 2001 record | two rank 1 papers; no abstract |
| DataCite, 4 queries | free semigroup with disjoint union; source number; unions of semigroups; free semigroups with finitely presented | only known or unrelated papers |
| arXiv API | "free semigroups" with "disjoint union" in abstracts | 0 |
| Hexagon | disjoint unions of semigroups; free semigroup; residually finite semigroup | 0; 5 unrelated titles; 0 |
| Palomar | semigroup | 7 titles with the word, all unrelated; source number absent. Its search is unreliable |
| GitHub repositories and issues (with pull requests), 16:52 UTC | 1205.6169; union of two free semigroups; disjoint unions of semigroups; free semigroup residually finite; union of free semigroups finitely presented | 0 for every term |
| GitHub code, 18:03 to 18:14 UTC | 1205.6169; "union of two free semigroups" | phrase: 0. Source number: 167 hits, of which only the first 100 (in 77 repositories) could be listed. **Of those 100, 2 were opened;** the others were judged by file name only. The 2 opened, an arXiv listing (HeinrichHartmann/arxiv_meta) and a text-overlap table (orzuk/Saranga), mention the paper but do not answer the question. One more is a copy of our own proof. By their names, the rest are data and output files where the digits occur by chance |
| GitHub code, repositories and issues, narrower search, 18:17 to 18:59 UTC | "arXiv:1205.6169"; "arxiv.org/abs/1205.6169" | repositories and issues: 0. Code: 5 and 2 hits, **all opened**. One is public, the arXiv listing named above (title, authors, abstract). The other six are in five of our own unpublished files on this result. No earlier answer |
| Local copies of public proof collections (22 searched in full text) | source number; Abu-Ghazal; union(s) of (free, two) semigroups; copies of the free semigroup | only BandUnion.lean (above) and one unrelated file |

An earlier round the same day also covered Semantic Scholar citations (9 records), the Stack Exchange API, four arXiv queries, GitHub issues by title, and the first 10 GitHub code hits for the source number. It found no answer.

## Not checked

- The full text of the 2001 and 2020 papers (above); Golubov's paper; the journal version of the source.
- **GitHub code search was narrowed** to the source number (three forms) and one phrase. *Not checked in code:* the three broader terms. For the bare source number, only the first 100 hits were listed; the 67 hits beyond the first 100 could not be read.
- Google Scholar, MathSciNet, zbMATH, Conjectures.io, Prove2Me, Nilradical, Evidence Press, aixiv and mathdiscoveries.org.
- Collections not in the local copies: lefttosolve2/open-math-agents, aadrianvv/kiwi-math-slopdrop, ai-math-results, the graph-theory-AI repositories. For prove2me/formalpedia and facebookresearch/atlas-lean only file names could be searched. In the local copies, only the latest version of each branch copied, no pull requests, and no text inside PDF files.
