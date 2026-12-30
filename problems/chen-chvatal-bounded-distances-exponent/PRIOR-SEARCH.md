# CC-NODIAM second prior-work search (30 Dec 2026, about 01:31-01:36 UTC)

## Verdict: NOT FOUND (not a claim of novelty)
No statement, proof or immediate implication was found of "for every fixed k, a metric space with at most k distances has at least c_k n^(1+c) lines, c independent of k", for c = 1/11 or any other c, for general k. This is a short AI search, not an expert review.

## Closest results
| Source | What it says | Why it does not give the bound |
|---|---|---|
| Aboulker et al., arXiv 1412.8283 (source read today), DCG Theorem 4.3 and Corollary 5.1 | at least n/(5w) lines for w distance values; n/(5k) for k-metric spaces | linear only |
| Same, DCG Conjecture 1.3 | constant number of distances gives Omega(n^(4/3)) | stated as a conjecture; it would imply ours |
| Same, DCG Theorem 5.3 | 3-metric spaces (distances 1,2,3): Theta(n^(4/3)) | stronger, but integer distances 1,2,3 only |
| Same, DCG Theorem 7.4 (arXiv label thm.d_graph) | graph metric of diameter <= D: at least (2^(-7/3)-o(1))(n/D)^(4/3) lines | stronger, but graph metrics only; integer distances 1..k need not be a graph metric on the same points |
| Chvatal survey, arXiv 1812.06288 (source read today) | lists Conjecture 1.3 as a Problem, with n/(5k) as "a partial result in its direction" | open in 2018 |
| Huang, arXiv 2310.15058 (source searched) | Omega(n^(2/3)) without a universal line; quotes Omega(n) for constantly many distances | weaker |
| 1337isnot1337/solved-conjectures, issue 304 and research/chen-chvatal (README read in part) | aspect ratio at most 2, any number of values: first n^(8/7), then "sharp order" Theta(n^(4/3)) (their claim; Lean claimed, not checked by us) | exponent independent of k and stronger, but only when max distance <= 2 x min |
| Theo7c/open-maths-results, chen-chvatal-bounded-distances (public, committed 30 Dec 01:03 UTC) | n^(1+1/(20*9^k)) for k distances. This is the CC-EXT release | exponent depends on k |

Consistency: 12/11 is below the 4/3 of the special cases and of Conjecture 1.3, so nothing found contradicts it. For k <= 2, distances {1,2,3}, bounded-diameter graph metrics and aspect ratio <= 2, stronger bounds are already stated, so the theorem adds nothing there. Say so in any write-up.

Why aspect ratio <= 2 does not imply the general case (my inference): with several widely separated scales, a subspace of aspect ratio <= 2 need only have about n^(1/k) points, so restricting to it gives an exponent that depends on k.

## What was searched (30 Dec 2026)
- Web search, 7 queries: k distances and n^(1+c); 2023-2026 few-distance results; surveys 2025-2026; superlinear for every fixed k; bounded-diameter graphs and {1,2,3}; titles of citing papers; December 2026 preprints. None showed the bound. Two of the search tool's summaries wrongly or loosely said n^(4/3) is known for constant many distances; the 1412.8283 source shows it is Conjecture 1.3.
- arXiv sources downloaded (keyword search, closest parts read): 1412.8283, 1812.06288, 2310.15058, 1803.07154, 2405.19208 (quasimetric, few lines), 2209.14361 and 2401.05259 (degenerate triangles), 2207.11811 (metric hypergraphs), 2512.12047, 2510.19601, 1708.01272. Apart from those in the table, no hit giving a k-distance bound.
- OpenCitations: citers of the DCG article, still the same count of 22 as in the [earlier entry's search](../chen-chvatal-bounded-distances/PRIOR-SEARCH.md); titles listed through Crossref (one arXiv-only entry not found there).
- GitHub: repository, issue/PR and code searches (Chen-Chvatal, the arXiv ID, "lines in metric spaces", "metric lines distinct distances"); google-deepmind/formal-conjectures (PR 11244, header of its file: it calls even the {1,2,3} case of Chen-Chvatal open, which DCG Theorem 5.3 settles for large n); solved-conjectures; lefttosolve2/open-math-agents (issue and PR titles for 1812.06288, the body of 342966, and 396448, a corrected statement only). The 342966 entry is a reduction with its inputs open, not about k distances.

## Could not read, or not done
- DCG journal version: not re-read today. Its theorem numbers are taken from the [earlier entry's search](../chen-chvatal-bounded-distances/PRIOR-SEARCH.md); 4.3, 5.3 and Conjecture 1.3 match the survey's citations.
- The proofs in the citing and 1337 papers were not checked. Citers of the other papers (Chen-Chvatal 2008, the survey) were not re-screened; CC-EXT screened their titles earlier today.
- Not every citing paper was opened: graph-class papers and journal-only items were screened by title.
- zbMATH, Semantic Scholar, OpenAlex: not tried, because they refused or limited earlier searches. export.arxiv.org and erdosproblems.com: not fetched.
- First arXiv download attempt returned 301 redirects; repeated following the redirect, all 200. No refusals today.
- No theses searched for separately.
