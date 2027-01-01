# At least order n^(12/11) lines when a metric space has boundedly many distances

**Since improved:** a [later note](../chen-chvatal-bounded-distances-sharp/README.md) reaches the order n^(4/3) for every fixed k.

**Theorem.** Let V be a metric space on n >= 2k*3^k points with at most k >= 1 distinct non-zero distances, and mu its number of lines. Then max(mu, k^2) >= n^(12/11) / (67 k^(2/11) 3^(12k/11)). So for fixed k and large n there are at least c_k n^(12/11) lines, and there are more than n lines once n >= 67^11 k^2 3^(12k).

**Not claimed:** novelty; the full Chen-Chvatal conjecture; the order n^(4/3) (Conjecture 1.3 of arXiv:1412.8283). It adds nothing where stronger bounds are already stated (distances {1,2,3}, bounded-diameter graph metrics) or claimed (largest distance at most twice the smallest); see PRIOR-SEARCH.md. With two distinct distances, three points can be on a line only if the larger is twice the smaller, so for any other ratio every pair gives its own line and there are n(n-1)/2 lines. It strengthens the exponent of our [earlier bounded-distance entry](../chen-chvatal-bounded-distances/README.md).

**Credit:** the conjecture of Vašek Chvátal and Xiaomin Chen; Pierre Aboulker, Xiaomin Chen, Guangda Huzhang, Rohan Kapadia and Cathryn Supko, *Lines, Betweenness and Metric Spaces*, [arXiv:1412.8283](https://arxiv.org/abs/1412.8283), [doi:10.1007/s00454-016-9806-2](https://doi.org/10.1007/s00454-016-9806-2), which gives the framework, the earlier lower bounds and antecedents of the matching argument (see CC-EXT-PROOF.md). One candidate lemma suggested by GPT Astra led to this work but is not proved and not used.

**Made by AI.** Proof and Lean code: Claude Opus 5.6. No human peer review.

**Code.** All Lean files are this project's own work. The five in lean/CCExt/ are copied unchanged from our earlier bounded-distance entry (chen-chvatal-bounded-distances); no third-party source is included, and Mathlib is used only as a build dependency.

**Lean** (4.34.1): NoDiam.main, consequence_a, consequence_b, nonvacuity; only propext, Classical.choice, Quot.sound. See lean/REPORT.md.

## Review
reviews/review-1.md: Claude Opus 5.6 on the written proof (same family as the author). reviews/release/release-review.md: GPT Sol (gpt-6.2-sol, medium) on the whole folder, PASS WITH FIXES. [reviews/release/release-recheck.md](reviews/release/release-recheck.md): GPT Sol (low) recheck of the fixes, PASS. AI reviews, not human peer review. The review records also discuss a further consequence, "(c)", which is not checked in Lean and is not claimed here.

## Reproducing
From this folder, with Lean 4.34.1 and a built Mathlib at commit d13f23b723b8a846827a245b89c10fc7d3f11612:

    MATHLIB_PACKAGES=/path/to/built/packages RECHECK=1 bash lean/build.sh
