# Prior art

AI agents (Claude) searched on 29 December 2026. **No earlier disproof was found, and no point set in dimension 4 or above beating Delta^d. This does not show that the result is new.** The ingredients are standard and the proof is about a page, so a specialist may already know it.

## Closest work

| Source | What it says | Relation |
|---|---|---|
| J. Erickson, [arXiv:cs/0110030](https://arxiv.org/abs/cs/0110030) | Proves O(Delta^3) in R^3. States the conjecture, and that his techniques "almost certainly imply" O(Delta^d) edges in R^d | The source. The edge remark is contradicted here for d >= 4 |
| J. Erickson, [arXiv:cs/0103017](https://arxiv.org/abs/cs/0103017) | Earlier printing of the conjecture; says his techniques can show O(Delta^(d+1)) edges in R^d, without printing a proof | Contradicted here for d >= 5. Repeating the printed argument for R^3 in R^d seems to give only O(Delta^(2d-2)), which is the same when d = 3 (our reading) |
| B. Gonska and A. Padrol, [arXiv:1308.5798](https://arxiv.org/abs/1308.5798) | Neighbourly Delaunay triangulations by "lexicographic liftings", with heights chosen large one after another | **Closest method**: our rapidly growing weights are the same kind of device. They do not control spread |
| N. Amenta, D. Attali, O. Devillers, *Complexity of Delaunay triangulation for points on lower-dimensional polyhedra* (SODA 2007) | Upper bounds for near-uniform samples of a polyhedron in R^d | No conflict: our points lie near a round sphere |
| G. Miller and D. Sheehy, [arXiv:1212.5098](https://arxiv.org/abs/1212.5098) | Worst-case inputs can have polynomial, even linear, spread | In R^4 that gives order Delta^2, below Delta^4 |

## Where we looked

- **Papers citing the two Erickson papers.** Semantic Scholar: 63 and 114 entries, all titles read, and the abstracts or citing sentences that mention spread or dimension. OpenAlex: 49, 18 and 59 entries (three records), all titles read. None is about a counterexample in higher dimensions.
- **arXiv** abstract searches on Delaunay with spread, neighborly, dense, and complexity in higher dimensions.
- **DataCite**: 14 records, none relevant.
- **Web**: 14 searches.
- **GitHub** repositories and issues for "cs/0110030": one relevant hit, the open-problem catalogue [BoundlessResearch/OpenProblems](https://github.com/BoundlessResearch/OpenProblems). On 29 December 2026 it listed this exact question as **open** (CS-G-GP-0022). Its correction notice of the same day is about a different question, CS-G-GP-0023, in R^3. Code search: 11 hits, by file name paper listings, metadata files and one summary page of the paper (only its start was read); no answer seen.

## Gaps

- The publisher's edition of the source was not read; the author's copy of the journal version has the same conjecture.
- Many citing papers were judged by title only. Theses and books were not opened.
- Google Scholar, MathSciNet and zbMATH were not searched. No specialist was asked.
