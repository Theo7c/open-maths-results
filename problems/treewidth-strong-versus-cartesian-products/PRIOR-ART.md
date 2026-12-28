# Prior art

28 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** No earlier answer found in the sources listed, searched again on 28 December 2026 (from 15:41 UTC, last updated 20:22 UTC). The question was still called open in July 2026 (arXiv:2607.16778v1) and in a GitHub survey last changed in November 2026.

| Source | What it has |
|---|---|
| [arXiv:2110.00721v1](https://arxiv.org/abs/2110.00721); journal version [doi:10.1002/jgt.23023](https://doi.org/10.1002/jgt.23023) | the question; the only arXiv version. The journal text and Hickingbotham's thesis (p. 68) also state it as open (read earlier the same day) |
| [arXiv:2607.16778v1](https://arxiv.org/abs/2607.16778) | repeats it as Question 23; lower bounds for tw and pw of both products; Neel Kaul's bound with the factor degen(G)+1, so the two treewidths were known to be polynomially tied |
| [arXiv:2402.14181](https://arxiv.org/abs/2402.14181), "Grid Minors and Products" | grid minors in products of connected graphs, treewidth of products of trees; no constant-factor bound for all graphs (word search) |
| [arXiv:2406.08985](https://arxiv.org/abs/2406.08985) | treewidth under graph operations: no upper bound for products in terms of the factors' treewidths; does not compare the two products (word search) |
| [arXiv:2612.04784](https://arxiv.org/abs/2612.04784), "Iterated Treewidth" | product results for a different parameter (word search) |
| [arXiv:1105.1586](https://arxiv.org/abs/1105.1586) | lower bounds for Cartesian products of highly connected graphs |
| [arXiv:1408.3869](https://arxiv.org/abs/1408.3869), [arXiv:2611.20777](https://arxiv.org/abs/2611.20777) | treewidth is at most a constant times the separation number (15, then 4). Close to Lemma 4 here; the second has no mention of strong products |
| [Alex-Linhares/The_Pathwidth_Complex](https://github.com/Alex-Linhares/The_Pathwidth_Complex/blob/HEAD/paper2/survey_products_structured.md) | survey of pathwidth of products (repository last changed 12 November 2026); lists Question 23 under open problems |

**Searched, with no answer found** (all on 28 December 2026)

| Where | What was asked | Result |
|---|---|---|
| GitHub: repositories, issues and pull requests | 2110.00721; 2607.16778; "treewidth of strong products"; "strong product"; "Cartesian product"; treewidth | the paper numbers: no hits. The phrase: one issue, opened, about clustered colouring of strong products. Broad terms: nothing on this question in the first 100 hits of each, judged by one title per repository |
| GitHub code | 2110.00721 | 16 hits, the relevant ones opened: the survey above, citations, a list of collected papers, and notes on a different problem; the others are data files where the digits match by chance |
| GitHub code | 2607.16778 | **not checked: GitHub timed out** in all three full runs (ended 17:01, 18:18 and 19:05 UTC) |
| GitHub code | "treewidth of strong products"; the title "Treewidth of Products of Graphs with High Treewidth" (used because the number could not be searched) | the phrase: no hits. The title: 5 hits in two repositories: the reading list of the survey above, and saved arXiv announcements of the paper (4 files, one opened) |
| OpenAlex | works citing the source (17) and Kaul (0); treewidth with "strong product" and "Cartesian product" (98 works, newest 50 looked at); titles since June 2026 | by title, nothing on this question apart from Kaul |
| arXiv listing | treewidth with product (60 newest), treewidth with "strong product" (25 newest) | nothing, by title |
| DataCite, Zenodo, Crossref, zbMATH Open | treewidth with "strong product" or "Cartesian product"; Hickingbotham with treewidth | nothing, by title |
| Web search (4 queries) | the question in words, with "AI proof", with MathOverflow | only the papers above |
| Copies of AI-result collections, fetched the same day: 10m-u/open-problems-catalog, solved-conjectures (both branches), BoundlessResearch, xiaoti-kuangzuo, unsolved-science, pipeline-math, PrincipiaMath, awards, OpenProblemsInNLA, kourovka-lean, blakestone-x/math, formal-conjectures, formal-papers (all three collections), count-ex-machina, discrete-notes, lean-receipts, open-math-results, openai/math, trureturing | both arXiv numbers; "treewidth of strong/Cartesian"; treewidth near "strong product" | only product-structure results about other questions, and notes on a different problem that cite the source |
| FlareZ123/sniper (copy, default branch) | both arXiv numbers; Hickingbotham | nothing |
| lefttosolve2/open-math-agents | statement and proof files for both arXiv numbers | none exist |
| oamd-org/research, loose-ends, left-to-solve-dossiers, open-math-swarm (default branch), graph-theory-AI (5 repositories), formalpedia, atlas-lean | file names (and the OAMD catalogue text) | nothing on this question |
| Palomar, Hexagon, mathdiscoveries.org | treewidth; strong product | other treewidth questions only |

**Not opened or not searched.**
- MathOverflow, Math.SE and cstheory: their search refused us (request limit). Only a general web search covered them.
- Semantic Scholar's citing lists (request limit twice today); an earlier check the same day saw no work citing arXiv:2607.16778.
- conjectures.io (server error 522). Prove2Me, aixiv.online, Evidence Press and World Research State: only the front page was read.
- Other branches of FlareZ123/sniper and of open-math-swarm were not searched in this round; kiwi-math-slopdrop no longer exists on GitHub; the ai-math-results repository could not be located.
- Google Scholar and MathSciNet were not searched. ResearchGate and OSF only through DataCite.
- Papers relevant to the subject but not opened: Kozawa, Otachi and Yamazaki, "Lower bounds for treewidth of product graphs" (2014); Kinnersley (1992); Dvořák and Norin, arXiv:1408.3869 (its result is quoted from arXiv:2611.20777); Wood, arXiv:1105.1586 (its result is quoted from arXiv:2607.16778).
- OpenAlex lists 17 works citing the source. Read or searched by word: arXiv:2607.16778, "Grid Minors and Products", "On the isolation numbers in graph products". Judged by title only: "Shallow Minors, Graph Products, and Beyond-Planar Graphs"; "Product structure of graphs with an excluded minor"; "Finding irrelevant vertices in linear time on bounded-genus graphs"; "Bounds on the complete forcing numbers of graphs"; "On the treewidth of token and Johnson graphs"; "An efficient algorithm for F-subgraph-free Edge Deletion on graphs having a product structure"; "Catching an infinitely fast robber on a grid"; "High-Speed Cops and Robbers"; "Structural properties on lexicographic products of graphs"; "Problems on colourings and reconstruction"; "Regularity Properties of Generalized Cartesian Product of Semiring-Valued Graphs"; "Feedback Vertex Set, Max Cut, and Edge Coloring on the Strong Product of a Graph and a Path"; and two works titled "HyperGraph and SuperHyperGraph Theory with Applications".
- The GitHub code search was narrowed to the two paper numbers and one phrase. Code search for "strong product", "Cartesian product" and treewidth: not checked.
- GitHub code search for the number 2607.16778: not checked, GitHub timed out. The title search covers files that give the title but not files that give only the number.
- In repositories and issues the broad terms return far more hits than can be read (for example about 152,900 issues for "strong product"). Only the first 100 of each were fetched, and they were judged by one title per repository.
