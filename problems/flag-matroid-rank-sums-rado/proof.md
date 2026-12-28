# Conjecture 3.18 of arXiv:2611.18989v1 is true (candidate proof)

*Work in progress.* AI-written and AI-reviewed. The conjecture is [proved in Lean](lean/README.md), with some steps done differently. Not peer reviewed. See [provenance](PROVENANCE.md).

## Statement
**Theorem.** Let (M_1,...,M_k) be a flag matroid on a finite set E (M_i is a quotient of M_{i+1}; repeats and rank 0 allowed). If sum_i a_i r_{M_i} is a Rado valuation for one choice of positive reals a_1..a_k, then sum_i b_i r_{M_i} is a Rado valuation for every choice of positive reals b_1..b_k, using the same graph and the same matroid. (The converse is trivial.)

Rado valuation (Def. in the source): finite bipartite graph (E,V;G), weights c:G->R, matroid M on V; v(X) = max c(J) over *feasible* J, i.e. matchings J whose left ends lie in X and whose right ends are independent in M. J may be empty and need not cover X.

## Setup
r_i = r_{M_i}, r_0 = 0. A_i = a_i+...+a_k, A_{k+1} = 0, so A_1 > ... > A_k > 0. v = sum a_i r_i, represented by (G,c,M).
Delete edges with c < 0 and edges ending at loops of M: v is unchanged.
G_i = {e : c(e) >= A_i}; so G_1 ⊆ ... ⊆ G_k. "G_i induces M_i" means: X is independent in M_i iff some feasible J ⊆ G_i covers X (all of X matched).
N_i(Y) = right ends of G_i-edges with left end in Y. We write an edge as xp, x in E, p in V. "Sorted" = in decreasing order of c.

Standard tools, CITED (Oxley, *Matroid Theory*, sections on matroid union and matroids induced by bipartite graphs):
- (R) Rado/Perfect: the sets covered by feasible J ⊆ G_i are the independent sets of a matroid with rank function X -> min_{Z⊆X} ( r_M(N_i(Z)) + |X-Z| ).
- (U) Matroid union: the rank of Y in N^1 v ... v N^m is min_{W⊆Y} ( sum r_{N^l}(W) + |Y-W| ).
- (Q) Quotients: for l<=i, r_l(Y)-r_l(X) <= r_i(Y)-r_i(X) when X⊆Y. Hence independent in M_l implies independent in M_i, and if M_i|Y has no coloop then neither has M_l|Y.

## Step 1. The priced valuation (PROVED)
For L >= 0 put v_L(X) = max over feasible J with left ends in X of c(J) - L|J|.

**Lemma 1.** If A_{i+1} <= L <= A_i (1<=i<=k), then v_L(X) = sum_{l<i} a_l r_l(X) + (A_i-L) r_i(X) = sum_{l<=i} (A_l-L)(r_l-r_{l-1})(X).

Proof. v_L(X) = max_{X'⊆X} ( v(X') - L|X'| ): if J covers exactly X' then c(J) <= v(X'); conversely an optimal J for v(X') has |J| <= |X'| and L >= 0.
Upper bound: for l>i use r_l(X') <= |X'|; what remains is sum_{l<i} a_l r_l(X') + a_i r_i(X') - (L-A_{i+1})|X'|, and 0 <= L-A_{i+1} <= a_i with r_i(X') <= |X'| gives at most sum_{l<i} a_l r_l(X') + (A_i-L) r_i(X').
Equality: by (Q) choose nested sets B_1⊆...⊆B_i, B_l a basis of M_l|X, and X'=B_i; then r_l(B_i)=r_l(X) for l<=i and r_l(B_i)=|B_i| for l>=i. The second form is summation by parts. ∎

**Lemma 2.** For each X and i there is a feasible J with left ends in X that is optimal for v_L(X) for all L in [A_{i+1},A_i]. Every such J has |J| = r_i(X), c(J) = sum_{l<=i} A_l (r_l-r_{l-1})(X), and J ⊆ G_i.

Proof. Take J optimal at one interior L. The function L' -> c(J)-L'|J| is affine, lies below v_{L'}(X), which is affine on the interval with slope -r_i(X), and touches it at an interior point; so they coincide on the interval. This gives size and weight. At L = A_i, deleting an edge e cannot increase the value, so c(e) >= A_i. ∎
Call such a J *i-optimal for X*. In particular (taking X independent in M_i):

(2.1) every independent set of M_i is covered by a feasible J ⊆ G_i.

## Step 2. Weight bound outside the tight span (PROVED)
**Lemma 3.** Let 0 <= j <= k and suppose G_l induces M_l for all l <= j. Let Y ⊆ E be such that M_j|Y has no coloop (no condition if j=0). Put F_l = cl_M(N_l(Y)) for 1<=l<=j and F_0 = cl_M(∅). Then
 (a) F_0⊆F_1⊆...⊆F_j and r_M(F_l) = r_l(Y);
 (b) if x in Y, xp in G and p not in F_j, then c(xp) <= A_{j+1}.

Proof. (a) By (Q), M_l|Y has no coloop. In (R) for r_l(Y), if the minimum is attained at Z ≠ Y, take y in Y-Z: the same Z gives r_l(Y-y) <= r_l(Y)-1, so y is a coloop, a contradiction. So Z=Y.
(b) Induction on j. j=0: c(xp) <= v({x}) <= A_1. Let j>=1; the claim holds for Y and every smaller index, i.e. for l<j an edge from Y of weight > A_{l+1} ends in F_l. Let K be j-optimal for Y-x. As x is not a coloop of M_l, r_l(Y-x)=r_l(Y) for l<=j, so |K| = r_j(Y) and c(K) = sum_{l<=j} A_l (r_l-r_{l-1})(Y). By Lemma 2, K ⊆ G_j, so all its right ends lie in F_j; there are r_M(F_j) of them and they are independent, so they span F_j. If p is not in F_j, K+xp is feasible with left ends in Y. By Lemma 1 at L=A_{j+1}, v_L(Y) = c(K)-L|K|. So c(xp) - A_{j+1} <= 0. ∎
(The induction on j is not actually needed for (b); each j is proved directly. For j=k this says c(xp) <= 0.)

**Lemma 4 (sorting).** Assume an index m and numbers 0=s_0<=s_1<=...<=s_m, and a set K of s_m edges, such that for each l=0..m-1 at most s_l edges of K have weight > A_{l+1}. Then c(K) <= sum_{l<=m} A_l (s_l-s_{l-1}), and equality forces the sorted edges number s_{l-1}+1..s_l to have weight exactly A_l, for every l.
Proof. In sorted order the edges numbered s_{l-1}+1..s_l have weight <= A_l. Sum up. ∎

## Step 3. Weight levels induce the constituents (PROVED)
**Proposition 5.** G_i induces M_i for every i=1..k.

Proof. Strong induction on i; assume it for all l<i. By (2.1) it remains to show that no M_i-dependent set is covered by a feasible subset of G_i. Otherwise some circuit Y of M_i is, since coverable sets are closed under subsets; say J ⊆ G_i is feasible, covers Y, |J| = |Y| = t. So r_i(Y)=t-1, and M_i|Y has no coloop, hence neither has M_l|Y, l<=i. For l<i let F_l be as in Lemma 3 (applicable with each j<i). Write s_l=r_l(Y) for l<=i, and d_l = s_l-s_{l-1}.

*Layers.* For 1<=l<i let N^l be the matroid on Y induced, through the edges of weight exactly A_l with right end in F_l, by (M|F_l)/F_{l-1}. Let N^i be the matroid on Y induced, through the edges of weight exactly A_i, by M/F_{i-1}. Then r(N^l) <= d_l for l<i.

*Y-y splits.* Let y in Y and K be i-optimal for Y-y. No coloops, so r_l(Y-y)=s_l for l<=i; thus |K|=s_i=t-1, K covers Y-y, and c(K)=sum_{l<=i}A_l d_l. By Lemma 3(b) with j=l<i, an edge of K of weight > A_{l+1} ends in F_l, so there are at most r_M(F_l)=s_l of them. Lemma 4 with m=i gives equality: K has d_l edges in the l-th block, of weight exactly A_l. For l<i the first s_l edges have weight >= A_l > A_{l+1}, so they end in F_l, and being s_l independent elements they span F_l. So the ends of the l-th block (l<=i) are independent over F_{l-1}, and lie in F_l if l<i. Hence the left ends of the l-th block are independent in N^l. In particular r(N^l) = d_l for l<i, and Y-y is a disjoint union of independent sets of N^1,...,N^i, the last of size d_i = t-1-s_{i-1}.

*N^i is large.* The t right ends of J are independent in M, so their rank in M/F_{i-1} is at least t-s_{i-1}. Choose t-s_{i-1} of them independent in M/F_{i-1}. They are not in F_{i-1}, so by Lemma 3(b) with j=i-1 the corresponding edges of J have weight <= A_i; as J ⊆ G_i, weight exactly A_i. So r(N^i) >= t-s_{i-1}. Let N' be the truncation of N^i to rank t-s_{i-1}.

*Contradiction.* Let U = N^1 v ... v N^{i-1} v N'. The ranks of its parts on Y add up to s_{i-1} + (t-s_{i-1}) = t. Each Y-y is independent in U by the splitting above (d_i <= t-s_{i-1}). If Y were dependent in U, then r_U(Y)=t-1, and by (U) some W⊆Y has sum r(W)+|Y-W| = t-1. W≠Y because W=Y gives t. For y in Y-W the same W gives r_U(Y-y) <= t-2, a contradiction. So Y is independent in U: Y is a disjoint union of I_1,...,I_i independent in N^1,...,N^{i-1},N'. Sizes add to t = the sum of the ranks, so |I_l|=d_l for l<i and |I_i|=t-s_{i-1}.
Choose for each I_l the edges witnessing independence. Ends of layer l<i lie in F_l and are independent over F_{l-1}; ends of layer i are independent over F_{i-1}. So all ends together are distinct and independent in M, and we get a feasible J' covering Y with |J'|=t, c(J') = sum_{l<i}A_l d_l + A_i(t-s_{i-1}).
Take A_{i+1} < L < A_i. Then c(J')-L|J'| = sum_{l<i}(A_l-L)d_l + (A_i-L)(t-s_{i-1}), which exceeds v_L(Y) = sum_{l<i}(A_l-L)d_l + (A_i-L)(t-1-s_{i-1}) (Lemma 1) by A_i-L > 0. Contradiction. ∎

## Step 4. One matching optimal at all levels (PROVED)
**Proposition 6.** For every X ⊆ E there is a feasible J ⊆ G_k with left ends in X and |J ∩ G_i| = r_i(X) for all i.

Proof. Let J be k-optimal for X: |J|=r_k(X), c(J)=sum_{l<=k}A_l(r_l-r_{l-1})(X). Fix 1<=j<k and let Z_j = X minus the coloops of M_j|X. M_j|Z_j has no coloop and r_j(X)=r_j(Z_j)+|X-Z_j|. By Proposition 5 and Lemma 3 with Y=Z_j, the span F of N_j(Z_j) has rank r_j(Z_j), and an edge of J of weight > A_{j+1} has left end in X-Z_j or right end in F. So at most |X-Z_j|+r_j(Z_j) = r_j(X) edges of J have weight > A_{j+1}. For j=0: none has weight > A_1. Lemma 4 (m=k, s_l=r_l(X)) applies with equality, so exactly r_l(X)-r_{l-1}(X) edges have weight A_l for each l, all weights being of this kind. Hence |J ∩ G_i|=r_i(X). ∎

## Step 5. Conclusion (PROVED)
Given positive b_1..b_k, keep the graph with edge set G_k, the matroid M, and set c'(e) = sum_{i : e in G_i} b_i. For feasible J with left ends in X, c'(J) = sum_i b_i |J ∩ G_i| <= sum_i b_i r_i(X), since J ∩ G_i covers a set independent in M_i (Proposition 5). Proposition 6 gives equality for some J. So the Rado valuation of (G_k,c',M) is sum_i b_i r_i. ∎

**Corollary (PROVED).** For a flag matroid the following are equivalent: (i) the sum is Rado for some positive weights; (ii) for all positive weights; (iii) there are a finite bipartite graph, a matroid M on its right side and nested edge sets G_1⊆...⊆G_k such that G_i induces M_i from M, and every X has one feasible J with |J ∩ G_i|=r_i(X) for all i. (The proof also allows some b_i=0.)

## Hand checks of the smallest cases
- k=1: v=a r_1 is Rado (identity graph); the theorem is trivial.
- Source's example, r_{U_1}+r_P with P=U_{1,2}+U_{1,2}: not Rado for equal weights (source Prop. 3.17) and, by the source's remark, for no positive weights. Consistent.
- Coinciding weights, the case most likely to fail (k=2, a_1=a_2=1, levels 2 and 1). Free right side {p,q,r,s}, edges xp,yp,zq,wq of weight 2 and xq,yq,zr,zs,wr,ws of weight 1. All of {x,y,z,w} is covered by xp,yq,zr,ws. The marginals along x,z,y are 2,2,0 but along x,y,z are 2,1,1, so v is not order-neutral and is not of the form a_1 r_1+a_2 r_2. The hypothesis fails, so it is no counterexample. It shows that the flag hypothesis (Lemma 1) is really needed: here equal gaps hide the failure from a check of marginal values alone.
- Intermediate weights: x,y parallel in M_1=U_{1,2}, M_2=U_{2,2}. Top edges xp,yp' of weight A_1 have p,p' parallel; if xs,yt are independent with weights summing to A_1+A_2, one of s,t is not parallel to p, and exchanging shows that edge has weight <= A_2, so the weights are exactly A_1 and A_2, as Lemma 4 says.
