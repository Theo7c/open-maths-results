# Checks

Evidence only. The proof does not use these. Python 3 standard library, no installs, one core. Run from this folder.

| Command | What it tests |
|---|---|
| `python check.py SEED SECONDS`, for example `python check.py 1 45` | random gammoids from digraphs with at most 15 vertices, cycles allowed, on all vertices and on a random subset: Lemma 1 (rank 3 and 4); in rank 4 also a point on at most two long lines, and exactly one of the theorem's two outcomes |
| `python check_lemma2.py` (allow about two minutes) | Lemma 2, with the chosen point at vertical infinity, in exact integers: every noncollinear subset of a 4x4 grid, and random subsets of grids up to 6x6 |

A failure stops the script with an assertion error. Run without `-O`, which would switch the assertions off.

**Recorded runs, 28 December 2026**

- `check.py`, seeds 1, 2, 3 and 4, 45 seconds each: 6,670 rank-4 gammoids, no failure. 6,608 had a three-point plane, 62 were two skew long lines. Lemma 1 also held on 2,176 rank-3 gammoids. In 113 rank-4 cases every point was on at least two long lines, the hardest case of the proof.
- `check_lemma2.py`: 68,314 noncollinear sets, no failure. Only the comment at the top of the script was changed after this run. The same is true of `check.py` and its runs above.
- At release preparation: `check.py 1 8` ran without failure (230 rank-4 gammoids, none of them two skew long lines, so a run this short does not reach that outcome). `check_lemma2.py` was not run again.

**What they do not show**

- They do not prove anything beyond the cases drawn. Both cover small sizes only.
- `check.py` draws only special digraphs: as many sinks as the rank, with no arcs out, and every other vertex with 2 or 3 out-neighbours. About one draw in ten uses a fixed family built on a directed cycle of length 8 to 10. Vertices with 1 or more than 3 out-neighbours never occur.
- `check_lemma2.py` is exhaustive only for the 4x4 grid (65,345 of the 68,314 sets); the rest are random and may repeat. The chosen point is always the vertical direction. The lemma is projectively invariant, but only configurations of this grid form are tried.
- The closing remark of the proof is not tested.
- `check.py` uses random weights modulo 2^61 - 1. A wrong rank is very unlikely but not excluded, so this is not a certificate.
- `check.py` stops on time, so counts vary between machines and runs. Repeated or isomorphic gammoids are not removed.
- Neither script checks the steps of the proof, only its conclusions and lemmas.
