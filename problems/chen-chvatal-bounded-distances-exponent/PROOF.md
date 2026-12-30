# Lines in spaces with few distances: exponent 12/11 for every k

Status: written by Claude Opus 5.6 (AI), 30 Dec 2026. Reviewed by AI only (reviews/); no human peer review. The Lean proof (lean/) does steps 4 and 5 by a different count, so it confirms the theorem, not those two written steps. Uses Lemma 3 of CC-EXT-PROOF.md (the matching lemma *with* its diameter assumption). The large-class counting there (its Lemma 6) is reused; the changes are the constant-loss descent (step 1), and steps 4-5, which need no density hypothesis. Credit for the setting: Pierre Aboulker, Xiaomin Chen, Guangda Huzhang, Rohan Kapadia and Cathryn Supko, *Lines, Betweenness and Metric Spaces*, [arXiv:1412.8283](https://arxiv.org/abs/1412.8283), [doi:10.1007/s00454-016-9806-2](https://doi.org/10.1007/s00454-016-9806-2).

**Theorem.** V a metric space, n >= 2k*3^k points, at most k >= 1 distinct distances, mu lines. Then max(mu, k²) >= n^(12/11) / (67 k^(2/11) 3^(12k/11)).

Conventions of CC-EXT section 0. In particular a subspace has at most as many lines as V.
**Cited, Lemma 3 of CC-EXT.** If X has diameter <= 2ℓ and at most k distances, and a line of X has Q >= 2k+2 pairwise disjoint generators of length ℓ, then X has at least C(Q,2) lines.

Put M = max(mu, k²). By Lemma 3, for X ⊂ V of diameter <= 2ℓ,
(1) no line of X has more than 3√M pairwise disjoint generators of length ℓ:
either Q <= 2k+1 <= 3k <= 3√M, or Q(Q−1)/2 <= M and Q <= 1+√(2M) <= 3√M.

## Step 1. Descent with constant loss
Let h(0) = 1 and h(r) = 2(h(0)+...+h(r−1)), so h(r) = 2·3^(r−1) for r >= 1.
**Claim.** Let W be a finite non-empty space of diameter <= 2δ*, with at most r distinct distances below δ*. Then there are X ⊂ W and δ (either δ* or a distance below it) such that diam X <= 2δ, at least half the pairs of X have distance >= δ, and |X| >= |W|/h(r) − r.
Proof. Induction on r. If at least half the pairs of W have distance >= δ* (as when |W| = 1), take X = W. This is the case if r = 0. Otherwise let d_1 < ... < d_r be the distances below δ* (if there are fewer than r, use the actual number in place of r; h is increasing, so the bound still follows). They cover more than 1/2 = Σ_m h(m−1)/h(r) of the pairs. So some d_m has more than the fraction h(m−1)/h(r) of the pairs, and some b ∈ W has at least (|W|−1)h(m−1)/h(r) > 0 points at distance d_m. Let W' be the set of these. diam W' <= 2d_m, and at most m−1 distances are below d_m. By induction we get X with |X| >= |W'|/h(m−1) − (m−1) >= (|W|−1)/h(r) − (m−1) >= |W|/h(r) − r. ∎

Apply this to W = V with δ* larger than all distances, r = k. We get X, δ, N = |X| >= n/(2·3^(k−1)) − k >= n/3^k, as n >= 2k·3^k. Here δ is a real distance, since n >= 2 forces at least one descent step. From now on lines are lines of X; there are at most M.

**It suffices to show** (2) M >= N^(12/11) k^(−2/11)/67.
(2) is clear if N < 8, and if k² > N (then M >= k² = k^(24/11)k^(−2/11) > N^(12/11)k^(−2/11)). So let N >= 8, k² <= N. Put s = N²/(128 M^1.5).
- If s < 4 then M > N^(4/3)/64 and (2) holds.
- If 3kM^1.5 > N²/32 then M > N^(4/3)k^(−2/3)/21, and (2) holds because N^(8/33) >= k^(16/33).
So assume s >= 4 and 3kM^1.5 <= N²/32.

## Step 2. Pairs longer than δ are rare
Let H be the graph on X of pairs at distance > δ. For a distance δ' > δ, two generators ab, ac of length δ' of one line would give bc = 2δ' > 2δ, impossible. So the generators of length δ' of a line are pairwise disjoint, and by (1) (diam X <= 2δ') there are at most 3√M. Hence H has at most 3kM^1.5 edges.
At least N(N−1)/4 >= 7N²/32 pairs have distance >= δ, so the number E of pairs at distance exactly δ is at least 7N²/32 − N²/32 = 3N²/16.

## Step 3. Large classes
For b ∈ X and a line L let P_b(L) = {a : ab = δ, line(ab) = L}. For fixed b these classes are disjoint. Two points a, a' of one class are at distance 2δ: b, a, a' are collinear and ab = a'b = δ.
Let H_L be the graph of the h_L generators of L of length δ. Lines with h_L < E/(2M) contain fewer than E/2 of the E pairs in all, so the other ("rich") lines have Σh_L >= E/2. For a rich L, by (1) the ends of a maximal matching of H_L are at most 6√M points meeting every edge. Assign each edge to one such end in it. Ends b with |P_b(L)| < h_L/(12√M) receive at most h_L/2 edges. The other ends receive at least h_L/2, and satisfy |P_b(L)| >= E/(24M^1.5) >= s. Call classes with at least s points *large*. So the sum of |P_b(L)| over all large classes (over all b, L) is at least E/4 >= 3N²/64.

## Step 4. Good triples
Let s0 = ⌈s⌉ >= 4. Cut every large class into pieces of size between s0 and 2s0−1. Let T be the number of triples (b,{c,c'}) with c ≠ c' in one piece of a large class at b. Then T >= (3N²/64)(s0−1)/2 >= 9N²s0/512.
Let D = 1366 k M^1.5/N and let Z be the set of points of H-degree >= D. |Z| <= 6kM^1.5/D. A triple with an end c ∈ Z is fixed by c, b (these give the piece) and c' in that piece, so there are at most |Z|·N·2s0 <= 12 k M^1.5 N s0/D <= 9N²s0/1024 of them. So at least 9N²s0/1024 triples are *good*: neither c nor c' is in Z.

## Step 5. One line with many generators of length 2δ
Sort good triples by (b, line(cc')). There are at most NM keys, so some b and some line K have t >= 9N s0/(1024 M) good pairs {c_j,c_j'}, t >= 1, each generating K, each in a large class P_j at b.
- K ∩ P_j = {c_j,c_j'}, since three points of a class are pairwise at distance 2δ and so not collinear. Hence different pairs lie in different, so disjoint, classes, and the 2t points c_j, c_j' are distinct.
- Let U be the union of the sets P_j \ {c_j,c_j'}. |U| >= t(s0−2) >= t s0/2 and U ∩ K = ∅.
- **Every v ∈ U is H-adjacent to c_i or c_i', for every i.** Otherwise vc_i <= δ and vc_i' <= δ, while vc_i + vc_i' >= c_ic_i' = 2δ. So equality holds, v is between c_i and c_i', and v ∈ line(c_ic_i') = K. Contradiction. (v differs from c_i, c_i' as v ∉ K.)
So t|U| <= Σ_i (deg_H c_i + deg_H c_i') <= 2tD, i.e. |U| <= 2D and t s0 <= 4D. Inserting t, D and s0 >= s:
 9N s²/(1024 M) <= 5464 k M^1.5/N, with s² = N⁴/(16384 M³),
so N⁶ <= 1.02·10^10 · k · M^5.5. As (1.02·10^10)^(2/11) < 67, this is (2).
With N >= n/3^k the theorem follows. ∎

## Consequences
(a) For fixed k and large n the right side exceeds k², so mu >= n^(12/11)/(67 k^(2/11) 3^(12k/11)).
(b) If n >= 67^11 k² 3^(12k), the right side is at least n > k², so mu = M >= n. For strictly more than n: the constants above are not sharp ((1.02·10^10)^(2/11) < 66.1), and the side cases of (2) give constants at most 64, so 66.1 may replace 67 in every case, and in fact mu > n.

## Computed (evidence only)
[steps_check.py](steps_check.py): step 1 on 23,022 random spaces, the local facts of steps 3 and 5 on those and some structured spaces: no failure ([output](records/steps_check.txt)).
