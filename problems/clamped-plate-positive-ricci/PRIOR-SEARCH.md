# Prior-work search, 29 December 2026

Claim searched for: the theorem in README.md (closed M^n, n >= 4, Ric >= n-1, every volume fraction in (0,1)), or anything stronger.

**Result: in what was read and searched, no paper, preprint or repository was found that states this or a stronger theorem. The search has gaps. This is not a novelty claim.**

The main search was run by one AI agent (Claude Sonnet). The GitHub search at the end was run separately, during preparation for publication, and is recorded here as reported.

## Places searched
| Place | Query or item | Result |
|---|---|---|
| arXiv 2204.11455 (abstract page) | versions | Only v1 (25 Apr 2022). n = 2, 3 all plates; n >= 4 "sufficiently large" plates only. |
| arXiv API | all:"clamped plate", newest first | 67 records, newest 60 seen (back to 2010). No curved-space all-volume result by title. |
| arXiv API | abstracts: clamped/biharmonic + Ricci/sphere/curved/RCD + eigenvalue/Rayleigh | 18 records: nothing on the claim. |
| arXiv API | "Rayleigh conjecture" + plate(s) | 10 records: nothing on the claim beyond 2204.11455. |
| arXiv TeX source, searched for curvature words only | 2612.19965v2, 2611.29957v2, 2611.11250v1 | Flat space; no Ricci or manifold statement among the hits. |
| same | 2610.29840v1 (Bucur, Laugesen) | Flat-space paper. Its introduction describes Kristaly's curved result as "sufficient size in higher dimensions". |
| same | 2409.04337v1 (Kristaly, Mondino) | RCD(0,N), that is nonnegative curvature; does not contain the Ric >= n-1 statement. |
| same and abstract page | 2608.29498v1 (Harman) | Scaling inequalities and limits for caps and hyperbolic disks; the abstract has no comparison of general domains with caps. |
| DataCite | title "clamped plate" | 67 records, all seen; nothing on the claim. |
| DataCite | title "Rayleigh conjecture" | 7 records: nothing on the claim. |
| DataCite | clamped/biharmonic/fundamental tone/vibrating plates + curvature/manifold/sphere words | 84 matches, 62 rows returned: nothing on the claim by title. |
| DataCite | author Sungwoo Kang + title words | 14 records: none on plates. |
| Zenodo | "clamped plate" | 15 records, all seen. Nearest: 25596165 (compliance, not an eigenvalue) and 25223605 v3 (flat space, by its description). |
| GitHub search | repositories "clamped plate" (35), "Rayleigh conjecture plate" (1), "clamped plate Ricci" (0); issues "clamped plate" Ricci (0) | SRestia/rayleigh-clamped-plate (flat space, by its README headings) and other flat or unrelated work. Titles and descriptions only for the rest. |
| Web search | several queries | Nothing on the claim. |
| BoundlessResearch/OpenProblems | earlier look the same day; a repeat did not succeed | One flat-space entry (MATH-AN-AN-0120); no curved-space entry. |

## Later GitHub search (completed 29 Dec 2026, 19:53 UTC)
Queries "arXiv:2204.11455", "abs/2204.11455", "clamped plate", "Kristaly conjecture" over code, repositories and issues.
- No hit states a curved-space all-volume result.
- The arXiv-number code search had one hit: MColbrook/AIM, research/solution-status-audit-2026-11-03/lane-a/006.json (its target is flat Euclidean; it cites Kristaly).
- "Kristaly conjecture": 0 hits.
- "clamped plate": broad, mostly engineering code and flat-space items. **Only the first 100 code and issue hits were listed; the rest were not read.**

## Gaps
1. **No list of citing papers.** Semantic Scholar answered 429. Papers citing 2204.11455 and the closest related results were not enumerated; web searches are not a citation index.
2. **google-deepmind/formal-conjectures and 1337isnot1337/solved-conjectures were not searched** (GitHub's API refused, rate limit).
3. A code search for "2609.12180" remains incomplete.
4. **Journal texts not read:** Kristaly, GAFA, 10.1007/s00039-022-00606-7; Lin, 10.1007/s10231-025-01654-0. Their hypotheses may differ from arXiv. An arXiv title search found no copy of Lin.
5. conjectures.io was not searched.
6. Full texts were scanned by keyword, not read. Zhang's Zenodo paper and SRestia's proof were not opened in full. No MathSciNet, zbMATH, Google Scholar or OpenAlex.
7. arXiv 2612.19965 has a version 2 (26 Dec 2026); the notes use version 1 for the method and the two were not compared.
