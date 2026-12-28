# Prior art

28 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** No earlier proof or disproof of Conjecture 3.2 found in the sources listed. Lemma 1 is already published, and Lemma 2 follows from a published result.

## Known before

| Source | What it gives |
|---|---|
| Geelen, Gerards, Whittle, arXiv 2611.20960v2 | states the conjecture ("We guess that..."); no partial result on it |
| Z. Chen, Z. Li, *Excluding a line from gammoids*, arXiv 2609.21315 (18 September 2026), Proposition 1.3 | **Lemma 1**: in a finite simple gammoid, the sum of (size - 2) over long lines is at most (number of elements) - (rank). Statement read; their proof not compared with ours |
| T. S. Motzkin, *The lines and planes connecting the points of a finite set*, Trans. AMS 70 (1951) 451-464 | every rank-4 real-representable matroid has an ordinary plane; two skew long lines have no three-point plane (both as quoted in the source; paper itself not read). This settles the case with no long lines |
| W. Bonnice, L. M. Kelly, *On the number of ordinary planes*, J. Combin. Theory Ser. A 11 (1971) 45-53 | real configurations with no three-point plane; known here only through Hansen's description |
| S. Hansen, *On configurations in 3-space without elementary planes and on the number of ordinary planes*, Math. Scand. 47 (1980) 181-194 | further real families with no three-point plane; pages 181-187 and 194 read in the first review |
| J. Geelen, M. E. Kroeker, arXiv 2212.03307 | for complex-representable matroids, a plane with exactly three points once the rank is at least 16; does not reach rank 4 (abstract read) |

The Bonnice-Kelly and Hansen families do not contradict the theorem: the first review found that each of them breaks the inequality of Lemma 1, so none is a gammoid.

## Searches

| Source | What was seen |
|---|---|
| arXiv (gammoid; Motzkin and matroid; ordinary plane; since 1 October) | nothing on the question |
| arXiv, latest 12 papers by Geelen | nothing on the question, from titles |
| OpenAlex | one search, titles read: nothing on the question |
| DataCite, Zenodo, Hexagon, Palomar, web searches | only the source |
| GitHub repositories, issues and pull requests, code | paper number and two phrases; hits were arXiv listing copies, unrelated data files and one open pull request on actuator placement that uses gammoids (description read), none about three-point planes. The phrase "rank-4 gammoid" was not run in code search |
| Public AI-proof collections | file names on the default branches of five collections: nothing relevant |

## Cited but not read

- T. S. Motzkin (1951): known only as quoted in the source paper.
- W. Bonnice and L. M. Kelly (1971): known only through Hansen's description.
- S. Hansen (1980), pages 188-193.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Section 3.2 and Corollary 11.2.18: known only as quoted in the source paper.
- The original papers for the Sylvester-Gallai theorem, the de Bruijn-Erdős theorem and Menger's theorem: used as standard facts.
- The proof of Proposition 1.3 in Chen and Li (only the statement was read).

## Not checked (weaknesses)

- Papers citing 2611.20960 or 2609.21315 (Semantic Scholar refused; no OpenAlex citation check was made).
- Later papers by Gerards or Whittle; the unread sources listed above.
- File contents and other branches of the AI-proof collections, the remaining collections, and most registries.
- Lemma 2 follows by projective duality from Corollary 6 of Jonathan Lenchner and Hervé Brönnimann, *On the Number of Euclidean Ordinary Points for Lines in the Plane*, Geombinatorics 16(1), 2006. (Found by the final reviewer.)
