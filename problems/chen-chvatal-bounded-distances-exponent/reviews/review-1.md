HOLDS

Reviewer: Claude Opus 5.6 (low effort), 30 Dec 2026 UTC, at commit 5513767. I did not write the work. Same model family as the author, so this is **not** a family-independent review, and it is not human peer review. No mathematical fix is needed; the notes at the end are optional.

## Verdict
I re-derived every step and constant by hand, looking for an error, and found none. Given Lemma 3 of CC-EXT, the theorem max(mu, k²) >= n^(12/11)/(67 k^(2/11) 3^(12k/11)) for n >= 2k·3^k is **PROVED**, at the level of this AI check. Lemma 3 was not re-proved here. It is `CCExt.lemma3` in Lean. I compared its hypotheses and conclusion with the use made of them here, and relied on the recorded replays; I did not rebuild.

## Step by step
- **(1).** Lemma 3 is applied to X' = X with ℓ = δ or ℓ = δ' > δ only. diam X <= 2δ <= 2ℓ, X has at most k distances, and the generators are disjoint by construction (maximal matching, or step 2). The small case Q <= 2k+1 <= 3k <= 3√M is covered by the k² in M, including k = 1. M >= mu(V) >= mu(X). OK.
- **Step 1.** Σ_{m<=r} h(m−1)/h(r) = 1/2 exactly, so "more than 1/2" gives a distance with strictly more than its share, and averaging gives a point b with a non-empty sphere. The sphere has diameter <= 2d_m and at most m−1 distances below d_m, which is the induction hypothesis. If fewer than r distances occur, h is monotone. Singletons stop at once. The loss 1/h(r) + (m−1) <= r is right, and n/(2·3^(k−1)) − k >= n/3^k iff n >= 2k·3^k. δ is a real distance. OK. The factor 3^k is the only exponential dependence on k and it is stated.
- **Reductions to s >= 4 and 3kM^1.5 <= N²/32.** 512^(2/3) = 64 and 96^(2/3) = 20.97 < 21. N^(4/3−12/11) = N^(8/33) >= k^(16/33) = k^(2/3−2/11) uses k² <= N. The cases N < 8 and k² > N are right. OK.
- **Step 2.** Two generators ab, ac of one line of length δ' give a collinear triple a,b,c, hence bc = 2δ' > 2δ. OK. 7/32 − 1/32 = 3/16, using N >= 8.
- **Step 3.** The matching cover has at most 6√M points; the edges at end b are exactly P_b(L); E/(24M^1.5) >= s. OK.
- **Step 4.** A class has an integer size >= s, so >= s0, and can be cut. s0 − 1 >= 3s0/4 gives 9/512. 12/1366 < 9/1024. The count of triples with an end in Z needs the pieces (at most 2s0 choices for c'), and they are used. OK.
- **Step 5.** Distinct pairs with the same (b, K) lie in distinct classes at b, because a class meets K in only the two points. So the classes P_j are disjoint, |U| >= t(s0−2), and U misses K. The key claim is sound: vc <= δ, vc' <= δ and cc' = 2δ force [c v c'], so v would be in K. t|U| <= 2tD holds because c_j, c_j' are not in Z. t is a positive integer. OK.
- **Exponent.** N·s²/M <= const·k·M^1.5/N with s² ~ N⁴/M³ gives N⁶ <= const·k·M^(11/2), so 12/11 and k^(2/11). Constant 4·1366·1024·16384/9 = 1.0186·10^10, whose 2/11 power is 66.01 < 67. OK.
- **Where k went.** Densities near 1 are never needed, so there is no iterated loss in the exponent. That is why the exponent is free of k; the k-dependence sits in 3^k and 3kM^1.5.
- **Consequences (a)–(c).** Right. The strictness in (b) also holds in the side cases: when n > k² each of them is either strict or cannot give mu = n. 12·ln 3·0.075 = 0.98875 leaves room for the k² factor.
- **Remark on the lemma without a diameter bound (purple case).** Right: Lemma 2(ii) puts all of L between the ends of a purple member, so all cross distances are below ℓ, and 2a uses nothing else. Not used in the theorem.

## Consistency with known constructions
Complete multipartite graphs with n^(2/3) parts of size n^(1/3) have order n^(4/3) lines (Example 7.7 of 1412.8283), above n^(12/11). COMPUTED: no space tested has fewer lines than the claimed bound (24 structured spaces up to n = 216; lowest lines/n^(12/11) = 0.72, at n = 8). These sizes cannot test the final inequality, whose constant is tiny.

## Own code
[review1_check.py](review1_check.py), output [review1_check.txt](review1_check.txt), exact integers. 24 structured spaces (multipartite, ultrametric, l1 and l∞ products, Hamming, blown-up paths) and 48,772 random ones (closures, graph metrics, perturbed blow-ups, subsets of products). Checked: the descent, taking the last admissible distance each time; Lemma 3's bound with true maximum matchings (tightest ratio 1.008); (1); disjointness and the edge bound of step 2; all facts of steps 3 and 5 for every key (b, K), including t|U| <= degree sum. No failure.
**Not tested numerically:** cutting into pieces and the count over Z (hand-checked only). The regime s >= 4 was not reached by design: it needs mu <= N^(4/3)/64, and Conjecture 1.3 suggests it is empty for large N.

## Prior art (30 Dec 2026)
- I read the statements in arXiv 1412.8283v1 (HTML), which the author could not extract. For k distances it proves only n/(5k) (Theorem 4.3, Corollary 5.1). n^(4/3) is proved for distances {1,2,3} (5.3) and for graph metrics of bounded diameter (7.4, 7.5), and is Conjecture 1.3 in general. The bound here **does not follow from those statements**, and does not contradict them.
- Two web searches plus the citer list in CC-EXT/PRIOR-2.md: nothing found with this exponent or any superlinear bound for general k. Huang, arXiv 2310.15058, still quotes a linear bound for constantly many distances (from the search result, not re-read). I did not redo the citer search or the GitHub registries. Not a novelty claim.

## Lean difficulty: moderate
Estimate (HEURISTIC): 500 to 800 new lines, no new theory, against about 2,000 in LEAN-CCEXT.
- **Reuse unchanged:** Relations, Matching (`lemma3`), `exists_cover`, `cor5`, `sphere`-type averaging, `cls`, `two_gen`. `MatchBound` is already stated for a subset X with ambient lines, which is what is needed.
- **Adapt:** `cor4` assumes 2k+2 <= q, which fails for q = 3√M at k = 1, M = 1; treat k = 1 separately or add the small-Q case. `large_classes` and `lemma6` assume every point has few "bad" partners (`hz`); they need the version with a bound on the number of H-pairs instead.
- **New:** the constant-loss descent (strong induction on r), and a real-power endgame that is easier than `asymp` because it is explicit.
- **Avoid cutting into pieces.** Discard the large classes with at least half their points in Z: they hold at most 2N|Z| points in all. Every other large class has at least s/2 points outside Z, so pairs can be counted there directly. This should change only the constant 67.
A first Lean target could be "for each k there is c_k > 0 with at least c_k n^(12/11) lines for large n", which avoids tracking constants.

## Optional notes for the author
1. REPORT.md can now say the text of 1412.8283 was read, with the theorem numbers above.
2. Consequence (a) should repeat that "large" includes n >= 2k·3^k.
3. Say that the regime s >= 4 is probably empty (it contradicts Conjecture 1.3), so small computations cannot test the final bound.

**Recommendation:** go on to the second prior-work search and one review by a different model family, concentrating on steps 4 and 5.
