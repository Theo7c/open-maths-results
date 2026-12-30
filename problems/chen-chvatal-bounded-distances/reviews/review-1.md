**HOLDS**

Review 1 of CC-EXT, 30 Dec 2026, by Claude Opus 5.6 (fresh session, did not write the proof). AI review only, and the same model family as the author, so not family-independent and not human peer review. Reviewed: PROOF.md as in commit f81aa50.

I re-derived every step by hand and found no error. The remarks at the end are cosmetic; none affects correctness.

## Step by step (hand check)
| Step | Result |
|---|---|
| Subspaces | Correct. Lines of X are traces of lines of V, so X has no more lines than V. |
| Lemma 1 | Correct. No cross distance can tie with ℓ in the purple case. Diameter ≤ 2ℓ is used only for y ≤ ℓ, which excludes y = ℓ + bc. y = ℓ occurs only in red. |
| Lemma 2 (i), (ii) | Correct; both use only v ∈ line(ab) = line(cd). |
| Lemma 2 (iii) | Correct. A pair with a green relation has one point inside and one outside, so (i)/(ii) make it green to every member, and then every member is green to every other. Pigeonhole has 2k boxes for at least 2k+1 members. The forced cross distance ℓ is impossible for green (y, ℓ−y, ℓ+y with 0 < y < ℓ). |
| Lemma 2 (iv) | Correct. Each member sees one type and all members are related, so there is one type overall. |
| Lemma 3, use of (A), (B) | Correct. F and S are defined by which indices lie on the line, so they depend only on the line. Private lines of different index pairs differ. |
| 2a (purple) | Correct. Full/single formulas checked for r and its partner, including exclusivity. Replacing (p',q') by partners may change the line but not F, S, and only F, S are used afterwards. All five positions of q' (q, q̄, p, p̄, new index) give contradictions; the index of r cannot be i, j, i' or j', since those are full. |
| 2b (red) | Correct. Sign is invariant under renaming; (N) and (Four) hold. The table of F, S is right for positive and negative triples, including y = ℓ (far distance 2ℓ). In (B), each use of the triangle inequality for y is on a triple with some y < ℓ, hence positive. The cases ν near, ν far, j' = j, j' = i, and the exchange of i',j' are all covered; i' = j would give y_i'j' + y_j'j = 0. |
| Corollary 4 | Correct: Q(Q−1) < 2μ₀ gives Q < 1+√(2μ₀) ≤ 3√μ₀. |
| Corollary 5 | Correct. Diameter ≤ 2δ < 2δ' makes the generators disjoint and allows ℓ = δ'. |
| Lemma 6 | Correct. Constants re-derived: N²/4 (needs N ≥ 4), N²/8, N²/16, s = N²/(96μ₀^1.5), T ≥ N²s/64 (needs s ≥ 4), t ≥ Ns/(64μ₀), size of U at least ts/2, s² ≤ 256ζμ₀, 4√96 = 39.2 < 40. Each class at b holds only one generating pair of M (a third class point is at 2δ from both), classes at b are disjoint, so the 2t points are distinct and U misses M. |
| Section 4 | Correct. Σ_{j<i}γ_j = γ(9^(i−1)−1). At most k stages, since δ_0 > ... > δ_(i−1) are i distinct distances. n^1.51 against n^1.85 is right for k ≥ 2. The factor 11 is right (8·4/3 = 10.67). Final exponent 1+γ(9^(i−1)+1) ≥ 1+2γ contradicts 1+γ. n_k depends on k only. |
| "Diameter at most 2ℓ" | Holds at each use: Cor 5 (ℓ = δ' > δ), Lemma 6 (ℓ = δ), and each X_i (points at a common distance δ_(i−1) from b). |

## Numerical tests (COMPUTED, own code)
[rev.py](review-1/rev.py), output [out.txt](review-1/out.txt), seed 1, integer distances, 17 s. No failure.
- T1: Lemma 1 for every four-point case with ℓ ≤ 12.
- T2: every all-purple and all-red family with 3 pairs (ℓ ≤ 6) and 4 pairs (ℓ ≤ 3), plus 5 red pairs (ℓ = 1).
- T3: random families of 5 to 8 pairs, often restricted to very few distance values so that equalities are common.
- T4: weighted cubes with antipodes (purple) and plane L1 or line sets with ℓ equal or close to the largest y (red).
- T2-T4 together: 14,719 families. For every index pair and every allowed choice of λ, μ I tested (A), (B) and the private line directly from the distances. (B) was tested non-vacuously (line(λ) shared with another index pair) 89,250 times.
- T5: families of 3 to 5 pairs containing a green relation, ℓ ≤ 5 (ℓ = 4: up to 4 pairs; ℓ = 5: 3 pairs). All were entirely green and within the 2k+1 bound; the bound was never close to tight.
- T6: the structural facts in Corollary 5 and Lemma 6 (aa' = 2δ, class meets M in two points, points off M are not at δ from both ends, long equal-length generators disjoint) on 600 small spaces.

**Not tested by computer:** the counting in Lemma 6 and the descent. They only bite at sizes far too large to run, so they rest on the hand check. T2-T5 cover small integer cases only.

## Against the source, arXiv 1412.8283 (v1 TeX, read from arxiv.org)
- Its theorem for boundedly many distances (label thm.bounded_dists) gives n/(5w) lines, w the number of distances. This is below n, so the claim here is stronger for large n.
- Its Conjecture (label const.dist) is Ω(n^(4/3)) for a constant number of distances. PROOF.md proves only n^(1+γ), so it does **not** settle that conjecture. STATEMENT.md says this correctly.
- Its n^(4/3) theorems cover distances {0,1,2,3} and graph metrics of bounded diameter. I see no immediate derivation of the present theorem from them. An integer metric embeds in a graph metric only by adding points, and the lines counted there need not come from the original points.
- **Overlap to credit:** the method "many disjoint, mutually related generators of one line give quadratically many lines" is already there, for graph metrics (labels lem.graph_alpha_quad, lem.graph_gamma_quad) and inside the {1,2,3} proof. Its lemma lem.no_dd is the disjointness used in Corollary 5. Lemma 3 looks like an extension of these to general metrics with diameter ≤ 2ℓ.
- One web search (30 Dec 2026) and my own knowledge turned up no earlier superlinear bound for a fixed number of distances. That is not a novelty check; the separate prior-work search must decide it. I did not read the journal version.

## Optional wording changes
1. Lemma 6 divides by ζ^(1/4); say ζ > 0. (If ζ = 0, the inequality s² ≤ 256ζμ₀ already contradicts s ≥ 4.)
2. Credit the 1412.8283 lemmas listed above next to Lemma 3 and Corollary 5.
3. The docstring of matching_check.py calls the matching lemma "Lemma 2"; in PROOF.md it is Lemma 3.
