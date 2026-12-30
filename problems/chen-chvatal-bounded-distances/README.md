# More than n lines when a metric space has boundedly many distances

**Status: partial claim on the Chen–Chvátal conjecture.** Checked in Lean. Written and reviewed by AI only; no human has reviewed it. No claim of novelty or priority.

**Update, 30 December 2026:** a [stronger bound](../chen-chvatal-bounded-distances-exponent/README.md), of order n^(12/11) with an exponent that does not depend on k, is now posted.

## Claim

In a finite metric space, the *line* through two points u and v is u, v and every point x for which u, v, x satisfy the triangle inequality with equality in some order. The Chen–Chvátal conjecture says that a space on n ≥ 2 points has a line containing every point, or at least n distinct lines.

**For every k ≥ 1 there is n_k such that every metric space on n ≥ n_k points with at most k distinct non-zero distances (arbitrary positive reals) has at least n^(1 + 1/(20·9^k)) distinct lines.** So for each fixed k the conjecture's conclusion holds for all large n.

## Limits
- Only spaces with a bounded number of distances, and only large n. n_k is not computed.
- **Not** the full Chen–Chvátal conjecture.
- **Not** the order n^(4/3), which is Conjecture 1.3 of Aboulker et al. for these spaces and remains open here.
- k ≤ 2 was already known, as were distances {1,2,3} with a stronger bound. See [PRIOR-SEARCH.md](PRIOR-SEARCH.md).

## Contents
- [STATEMENT.md](STATEMENT.md): the exact statement.
- [PROOF.md](PROOF.md): the written proof.
- [lean/](lean/REPORT.md): the Lean proof and how it matches the statement. [Audit.lean](lean/CCExt/Audit.lean) states the theorem with every project definition written out.
- [reviews/](reviews/release-review.md): the AI reviews and the replay log. The two earlier reviews link to small check scripts and outputs that are not included here; nothing in the proof depends on them.

## Checking it
Lean 4.34.1 and a built Mathlib at commit d13f23b723b8a846827a245b89c10fc7d3f11612. From `lean/`:

    MATHLIB_PACKAGES=/path/to/packages RECHECK=1 ./build.sh

The script builds the modules and replays each with `leanchecker`. It does not fetch Mathlib, and it trusts Mathlib's compiled files as found. The theorems `CCExt.main`, `CCExt.exists_gamma`, `CCExt.chen_chvatal_large` and `CCExt.nonvacuous` use only `propext`, `Classical.choice` and `Quot.sound`. The last one shows that the hypotheses can be met at every large size.

## Who did what
- Proof and Lean code: Claude Opus 5.6.
- Reviews: Claude Opus 5.6 and GPT Sol (gpt-6.2-sol) on the written proof; GPT Sol on the Lean statement and proof: PASS WITH FIXES, documentation only. The documentation fixes were not re-reviewed. The Lean files are unchanged since that review.
- Before release, the modules were rebuilt and replayed again from the released files.

## Credit
The method builds on P. Aboulker, X. Chen, G. Huzhang, R. Kapadia and C. Supko, *Lines, Betweenness and Metric Spaces*, Discrete Comput. Geom. 56 (2016), [doi:10.1007/s00454-016-9806-2](https://doi.org/10.1007/s00454-016-9806-2), [arXiv:1412.8283](https://arxiv.org/abs/1412.8283). See the top of [PROOF.md](PROOF.md) for which ideas are theirs.
