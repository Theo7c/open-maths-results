# CC-EXT second prior-work search (30 Dec 2026, about 00:08-00:25 UTC)

## Verdict: NOT FOUND for the full statement (not a claim of novelty)
"For every fixed k, every large metric space with at most k distances has at least n^(1+gamma) lines" was not found stated, proved or immediately implied, for general k or in the weaker "at least n lines" form. Special cases are known (below). This is an AI search, not an expert review.

## Closest results
Journal version now read: Aboulker, Chen, Huzhang, Kapadia, Supko, "Lines, Betweenness and Metric Spaces", DCG 56 (2016), doi 10.1007/s00454-016-9806-2 (Springer article page). arXiv 1412.8283 lists only v1.

| Source | Quote | Why it does not give the statement |
|---|---|---|
| DCG Theorem 4.3 | "If M=(V,rho) is an n-point metric space (n>=2) and W={rho(a,b)}, then M has at least |V|/(5|W|) distinct lines." Corollary 5.1: "every k-metric space on n points has at least n/(5k) lines" | below n |
| DCG Conjecture 1.3 | "Any n-point metric space (n>=2) with a constant number of distinct distances has Omega(n^(4/3)) lines." | stated as a conjecture; it would imply CC-EXT |
| DCG Theorem 5.3 | "The smallest number t(n) of lines in a 3-metric space on n points is Theta(n^(4/3))." | distances 1,2,3 only |
| DCG Theorem 7.4 (also 7.5, 7.7) | "Any metric space induced by a graph on n vertices with diameter no more than D has at least (2^(-7/3)-o(1))(n/D)^(4/3) lines when n/D -> infinity." | graph metrics only. A space with integer distances 1..k need not be one on the same points |
| Chvatal survey, arXiv 1812.06288v1 (only version) | Problem (label prb:masym): "Conjecture 1.3 of ACH: Every metric space on n points with a constant number of distinct distances has Omega(n^(4/3)) distinct lines." Then Theorem 4.3 (n/5k) as "A partial result in its direction" | lists it as open (2018) |
| Huang, arXiv 2310.15058v3 | quotes "a Omega(n) lower bound" for constantly many distances and Omega(n^(4/3)) for {0,1,2,3} | no improvement for this class; its general bound is Omega(n^(2/3)) without a universal line |
| 1337isnot1337/solved-conjectures, issue 304, merged PR 2825 (re-listed, not re-read) | aspect ratio at most 2: Theta(n^(4/3)) | two scales only |

**Special cases already known** (the report should say so): k=1 is trivial. k=2: if the larger distance is not twice the smaller, no three points are collinear; otherwise it is a 1-2 space (Chiniforooshan-Chvatal, DCG Theorem 5.2). So CC-EXT adds nothing for k<=2. Also known: distances {1,2,3}; graph metrics of bounded diameter; largest distance at most twice the smallest.

## What was searched (30 Dec 2026)
- arXiv abstract pages (version lists): 1412.8283, 1812.06288, 2310.15058, 1803.07154, 2512.12047, 2510.19601.
- arXiv sources, keyword-searched: 1812.06288v1, 2310.15058v3 (whole file), 2410.21433, 2502.20628 (the last two: no hit on the distance-count terms).
- OpenCitations citation index: all 22 listed citers of the DCG article; citers of Chen-Chvatal 2008 (36), of the survey chapter (13) and of Huang's Combinatorica paper (0). Titles screened; no title concerns a bounded number of distances.
- Web search (7 queries): bounded/distinct distances, k-metric spaces, the survey, 2025-2026 preprints, theses, degenerate triangles.
- GitHub: repository and issue/PR searches for Chen-Chvatal and "lines in metric spaces"; code and issue search in google-deepmind/formal-conjectures (PR 11244 still open, unmerged) and 1337isnot1337/solved-conjectures; code search for the two arXiv IDs.
- lefttosolve2/open-math-agents: statements arxiv-1812.06288 and -c2, the oneski dossier, PR 282098 summary. Its solved leaf R1.H3 covers spaces with at most 5 points or two distances, nothing wider.

## Could not read, or not done
- zbMATH: a browser challenge (403) on its robots.txt; left alone.
- Semantic Scholar citation API: 429 on the first request; not retried.
- OpenAlex: not tried (refused on the earlier search). export.arxiv.org, erdosproblems.com, researchrepository.ucd.ie: not fetched.
- OpenCitations and Crossref mostly miss arXiv-only citers; recent preprints rest on web and GitHub search.
- Citing papers were screened by title only. The four recent ones I looked up (degenerate triangles, quasimetric few lines, metric hypergraphs, low-diameter digraphs) had no abstract in Crossref; only the digraph one had its arXiv source searched.
- DCG article: read by keyword and theorem statements, not proof by proof. The survey's book-chapter version was not read.
- No theses located or read.

## Check before release (30 Dec 2026, about 01:00 UTC)
A further AI search: GitHub repository, issue/PR and code search for three phrasings (all answered, no hits) and one web search. No statement or proof of this result was found. This does not establish novelty.
