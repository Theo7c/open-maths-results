# Prior art

28 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** The answer "no" follows for all large a from the method of a November 2026 list-colouring paper; no source found gives it for a = 3. We have not determined whether known methods already cover smaller a; the only claim about 3 ≤ a ≤ 11567 is that we found no published source for it. That paper does not state the consequence, and no source found states an answer to the question. One GitHub code search (for 2604.13212) could not be run because GitHub timed out on every attempt; it is listed below as not checked.

## What already follows from Hu and Li

X. Hu and J. Li, [arXiv:2611.03151v2](https://arxiv.org/abs/2611.03151v2) (8 November 2026; the theorem used here is not in v1 of 2 November), Theorem 3, give graphs that are (a:1)-choosable but not (2a:2)-choosable. The theorem is stated for a ≥ 96^11 in this case (b = 1, m = 2, t = 0); its proof only uses a ≥ p = 11568. That number is not optimised and smaller values are likely reachable. The paper does not mention DP-colouring. A graph that is not (2a:2)-choosable is not (2a,2)-DP-colourable, so the only question is whether their graphs are (a,1)-DP-colourable. They are:

- Their parameters become s = 3, n = 17, p = 11568, h = 2041, q = 1. The gadget F is a clique on 10889 vertices joined completely to the complement of the Kneser graph KG(17,3) (680 vertices). The list sizes are p on the clique and h on the 680 vertices.
- Take any cover with these fibre sizes and fix a clique vertex v; it has p neighbours. If two non-adjacent vertices among the 680 have colours matched to the same colour of v, choose those two colours. If some colour of one of the 680 has no partner at v, choose that colour. One of the two happens: otherwise the partners at v would be an h-fold colouring of KG(17,3) with p colours, and Hu and Li show (from Stahl's theorem) that at least p+1 are needed.
- Colour the rest of the 680 vertices greedily (h > 679), then the clique with v last. Every other clique vertex has at most p − 1 coloured neighbours when its turn comes, and v loses at most p − 1 colours.
- So F has a colouring from every such cover. Their Lemma 11 (extra independent vertices and many copies) carries over to covers with the obvious change: delete matched colours. This gives the answer "no" for every a ≥ 11568.

This argument was found by Claude during this search. A second Claude run checked it; no other model family has. It is recorded because it limits what can be called new here.

## Why the other examples do not carry over

For a = 3 (both papers) and for the a ≥ 4 graphs of Gu and Xu, the gadgets are the triangular prism (Hu and Li), an 8-vertex graph and the wheel W₅ (Gu and Xu). Each has a cover with the same list sizes and no colouring; explicit covers are in `checks/related_gadgets.py`. In each of these final graphs there are enough copies of the gadget to put one bad cover on some copy for every choice of colours on the extra vertices, so the final graphs are not (a,1)-DP-colourable. Hu and Li's graphs for a ≥ 4 built from their a = 3 graph (proof of their Theorem 2) fail too, by induction from a = 3. This too was checked only by Claude.

Gu and Xu's graph for a = 3 also has 121 vertices and 240 edges, but it is a different graph from the one here: its extra vertex has degree 30, here it has degree 90. Not decided: Gu and Xu's Theorem 1.7 (large k), and the 4-choosable graph of Dvořák, Hu and Sereni.

## Sources

| Source | What it has |
|---|---|
| [arXiv:1910.03416v4](https://arxiv.org/abs/1910.03416v4) | the question (Question 4), called open |
| [arXiv:2604.13212v2](https://arxiv.org/abs/2604.13212v2) | the question again (Question 3), "remains open"; Theorem 23 is a positive answer for a different notion (strict degeneracy) |
| [arXiv:2611.03151v2](https://arxiv.org/abs/2611.03151v2) | list version for every a ≥ 3 and every multiple; see above |
| [arXiv:2611.03236v3](https://arxiv.org/abs/2611.03236v3) | list version for every a ≥ 3, planar for a = 3; no mention of DP-colouring |
| [arXiv:1806.03880v2](https://arxiv.org/abs/1806.03880v2) | list version for every a ≥ 4 |
| [arXiv:1801.07307v2](https://arxiv.org/abs/1801.07307v2) | fractional DP-colouring; Theorem 1.7 describes the graphs with fractional DP-chromatic number at most 2 |
| [doi:10.32658/10497/28257](https://doi.org/10.32658/10497/28257) | 2024 thesis citing the source; names the paper in its bibliography only (word search of the text) |
| [doi:10.5281/zenodo.25622009](https://doi.org/10.5281/zenodo.25622009), [doi:10.5281/zenodo.25432303](https://doi.org/10.5281/zenodo.25432303) | about the DP colour function; nothing on this question (word search) |
| [arXiv:2609.10978](https://arxiv.org/abs/2609.10978), [arXiv:2511.12914](https://arxiv.org/abs/2511.12914), [arXiv:2201.12028](https://arxiv.org/abs/2201.12028) | fractional and multiple DP-colouring of special classes; nothing on this question (abstracts; word search of the first) |

Also searched, nothing on this question: OpenAlex citing lists of the first two papers, DataCite, recent arXiv listings, Hexagon, Palomar, and copies of 23 public AI-proof collections. GitHub: repositories, issues and pull requests were searched for 1910.03416, 2604.13212, 2611.03151, "fractional DP-coloring" and "(a,b)-DP-colorable"; every listed hit was opened and none answers this question (paper listings, reading lists, a different fractional DP-colouring result, unrelated numbers, and Lean definitions of list colouring in rainwangphy/aftd). Every remaining matching file was then opened as text (28 December 2026, about 19:30 UTC) and none answers this question:
  - ehijano/rss_fetch, seven arXiv math.CO feed files (24 May 2024; 16 April, 3 and 4 May, 11 and 14 September, 10 November 2026): listings of arXiv:1910.03416, arXiv:2604.13212, arXiv:2609.10978 (fractional DP-colourings of degenerate locally sparse graphs, a different question), arXiv:2611.03151 and arXiv:2607.05256.
  - pragyaangaur/paperlane, two daily files (3 and 10 November 2026): plain lists of arXiv numbers.
  - rainwangphy/aftd and rainwangphy/aftd-platform, four identical Lean files each: definitions of choosability, choice number and multiple choosability, and one helper lemma from the proof of Hu and Li's Lemma 9. Nothing about DP-colouring or the multiplication question.
  - tomato414941/truth-mines pull request 1632 (also 536 and 816, opened earlier): a Lean result on fractional DP-colouring of degenerate K_{1,t,t}-free graphs (arXiv:2609.10978, Question 4.2) and library refactoring. A different question. The code search was narrowed to the three numbers and the first phrase. GitHub code search for 2604.13212: not checked (GitHub timed out on every attempt: six runs on 28 December 2026, ending with HTTP 408 timeouts, one partial answer and one rate-limit pause); repositories and issues for the same number: 0 hits. The other three code searches were answered.

**Not opened or not searched.** GitHub code search for 2604.13212 (timed out on every attempt, see above). GitHub code search for "(a,b)-DP-colorable": not checked. The journal version. Semantic Scholar's citing list of arXiv:1910.03416, conjectures.io and MathOverflow's own search (errors or rate limits; MathOverflow was covered only by web search). Prove2Me, mathdiscoveries.org, Evidence Press and aixiv: front pages only. Formalpedia and atlas-lean: file names only. Google Scholar and MathSciNet were not available.
