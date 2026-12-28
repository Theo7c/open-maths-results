# Prior art

28 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** No earlier answer to Question 5.1 was found in the sources listed. **Main weakness: the published journal version of the source has not been read; it could word the question differently or answer it.** Several places could not be searched (last section).

**Code search: covered by the companion note's search.** The [companion note on Question 5.2](../unions-of-two-free-semigroups-rank-two/README.md) of the same paper ran a narrower code search for arXiv:1205.6169 ("arXiv:1205.6169" and "arxiv.org/abs/1205.6169"): 7 code hits, all opened, none an earlier answer to Question 5.1 or 5.2 (five were files of our own work on this question and two were a public arXiv listing and one of our own files again; none answers it). The earlier bare-number search (167 hits) was only read to 100 (see the companion note); 67 hits were not read. The answers already received are in the table below.

## Closest sources

| Source | What it has | How we read it |
|---|---|---|
| Abu-Ghazalh and Ruskuc, [arXiv:1205.6169v2](https://arxiv.org/abs/1205.6169) | the question; both properties when every piece is a copy of the free monogenic semigroup | read; also the authors' version in the [St Andrews repository](https://research-repository.st-andrews.ac.uk/handle/10023/3341), dated 4 January 2013, with the same Question 5.1. **Published version** ([Semigroup Forum 87 (2013) 243-256](https://doi.org/10.1007/s00233-013-9468-9)): **has not been read** (publisher's page gave error 503); it could word the question differently or answer it |
| Abu-Ghazalh, thesis, St Andrews 2013, [hdl 10023/3687](https://research-repository.st-andrews.ac.uk/handle/10023/3687) | Chapter 10, Question 1 is the same question, left open | text searched by keyword and the matching passages read; not read in full |
| Araujo, Branco, Fernandes, Gomes, Ruskuc, [Semigroup Forum 63 (2001) 49-62](https://doi.org/10.1007/s002330010053) | a non-finitely-presented union of two finitely presented parts; finite presentability of band unions | **has not been read**; it could contain more general results on unions. Known to us from the thesis and from a Lean file in google-deepmind/formal-papers that credits it |
| Gray and Ruskuc, [arXiv:1003.3176](https://arxiv.org/abs/1003.3176) (J. Algebra 407 (2014) 21-45) | residual finiteness through Schutzenberger groups, for example Theorem 7.2 (finitely many left and right ideals) | Sections 1 to 4 read, the rest searched by keyword. No result on unions of commutative semigroups seen. Its hypotheses fail in our class (the free monogenic semigroup has infinitely many ideals), so it does not give Theorem 5 directly |
| Tamura, *Finite union of commutative power joined semigroups*, Semigroup Forum 1 (1970) 75-83 | despite the title, about splitting one commutative semigroup into power joined parts | first three pages read in a library scan (machine-read text) |
| *On right zero unions of commutative semigroups*, [Pacific J. Math. 41 (1972) 355](https://doi.org/10.2140/pjm.1972.41.355) | when given commutative semigroups have a disjoint union in which each is a left ideal | **abstract only**; the paper has not been read; the abstract does not mention either property |

## The Golubov trap

The introduction of [arXiv:1505.02149](https://arxiv.org/abs/1505.02149) says that Golubov showed that "a semigroup which is a disjoint union of residually finite subsemigroups is residually finite". That would settle (b) at once, but **it is false as stated**: Example 5.6 of Gray and Ruskuc is a union of residually finite parts that is not residually finite (its parts are not all finitely generated and commutative, so it does not contradict Theorem 5). The source and the thesis quote Golubov (1975) for parts that are residually finite *groups*, which does not answer (b). Golubov's paper has not been read.

## Searches (28 December 2026)

| Where | Terms | Result |
|---|---|---|
| Web search, 8 queries | the question in words; the thesis and follow-ups; coverings by commutative subsemigroups; permutation property; AI proof or Lean | only the papers above, papers on copies of the free monogenic semigroup, and unrelated ones |
| Citing papers | OpenAlex, 8 records; Semantic Scholar, 9 records including duplicates | 4 arXiv papers searched by keyword, the rest judged by title: no answer |
| OpenAlex search, 4 queries | unions of commutative semigroups residually finite; commutative subsemigroups finite union; residually finite union semigroups; union commutative semigroups (titles) | judged by title: no answer; the two closest titles are in the table above |
| arXiv, abstracts | "commutative subsemigroups"; "unions of commutative semigroups"; and five earlier queries | 5 unrelated; 0; nothing relevant |
| DataCite | "commutative semigroups" with "residually finite"; "commutative subsemigroups"; "union of commutative semigroups" | 1 unrelated; 5 unrelated; 0 |
| zbMATH | the Tamura paper only | record found, no review text |
| Mathematics Stack Exchange | one web search restricted to the site | no results; the site's own search was refused, see below |
| Registries | Palomar: 1205.6169; semigroup. Nilradical, mathdiscoveries.org, World Research State: front page text searched for "semigroup" | 0; only unrelated titles. No related entry on the other three |
| AI-result collections, listing pages | openai/math contents; 1337isnot1337/solved-conjectures; lefttosolve2/open-math-agents (README and `statements/`); PrincipiaMathOrg/math-solutions; isitsolved/lean-receipts; 10m-u/open-problems-catalog; kolinhuang0427/open-math-results; the-omega-institute/trureturing (`Problems/`) | front or listing page only, searched for "semigroup", the source number and the authors: no related entry |
| AI-result collections, local copies | see the next section | no answer |
| GitHub repositories, issues, pull requests | 1205.6169; "finite disjoint union of finitely generated commutative semigroups"; "residually finite semigroups"; "unions of commutative semigroups" | one hit, a pull request in facebookresearch/atlas-lean on varieties of semigroups; matching lines read, not this question |
| GitHub code | 1205.6169; "finite disjoint union of finitely generated commutative semigroups" | phrase: 0. Number: 167 hits, the first 100 judged by file name, plausible ones opened: an arXiv listing, a text-overlap table, the companion note on Question 5.2. The rest look like data files where the digits occur by chance. No answer |

## Local copies of public collections

Text searched for the source number, the first author's name and "union(s) of (finitely generated) commutative (sub)semigroups". Latest version of the main branch only.

- **Searched to the end, all text files, no match:** 10m-u/open-problems-catalog, Infinilux/xiaoti-kuangzuo, Pengbinghui/pipeline-math, Okidoki9903/unsolved-science, TheJustinSunPrize/awards, PrincipiaMathOrg/math-solutions, alunik/kourovka-lean, isitsolved/lean-receipts, kolinhuang0427/open-math-results.
- **Searched to the end, only .md and .tex files, no match:** 1337isnot1337/solved-conjectures (`main` and `research`), BoundlessResearch/OpenProblems, ajt60gaibb/OpenProblemsInNLA. **Only .md, .tex and .lean files, no match:** google-deepmind/formal-conjectures, jacksundaynature/discrete-notes, suvrit/count-ex-machina.
- **FlareZ123/sniper:** source number 0; "commutative semigroups" occurs in files on other problems (semigroup and medial magma matchings), judged by file name.
- **Search did not finish (time limit), so not covered by it:** blakestone-x/math, the three google-deepmind/formal-papers collections, openai/math, the-omega-institute/trureturing.
- **File names only:** facebookresearch/atlas-lean (no title on this question seen).

The companion note's search of 22 local copies for the source number and the first author's name found only a Lean file on band unions (credited above) and one unrelated file.

## Not checked

- The published journal version of the source; the 2001 paper; Golubov (1975); the body of the 1972 paper. None has been read; any of them could word the question differently or answer it.
- MathOverflow: not checked. The Stack Exchange search service refused with "too many requests", and the site does not allow our search tool. Mathematics Stack Exchange: only the one web search above.
- Conjectures.io (server error 522), Hexagon (refused, 403; an earlier search for unions of semigroups found nothing), Evidence Press (no answer), aixiv and Prove2Me (front page only, no usable search).
- aadrianvv/kiwi-math-slopdrop (not found), ai-math-results, the graph-theory-AI repositories, prove2me/formalpedia contents; branches and pull requests of the collections.
- GitHub code search was narrowed: "residually finite semigroups" and "unions of commutative semigroups" were not searched in code, and the 67 hits beyond the first 100 for the source number were not read.
- Google Scholar, MathSciNet, and zbMATH beyond one record. Older work under other names, especially in Russian, may have been missed.
