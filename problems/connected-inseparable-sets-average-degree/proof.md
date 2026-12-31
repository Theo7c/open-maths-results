# Partial answer (average degree only; the minimum-degree half is open): proof

*28 December 2026.* AI-written, reviewed by AI only (Claude, then GPT Sol). The main statements have since been [checked in Lean](lean/REPORT.md). Not peer reviewed, novelty not established. See [provenance](PROVENANCE.md).

**Scope.** This answers the average-degree question only, NOT the minimum-degree half of the 2013 problem (Carmesin-Diestel-Hamann-Hundertmark, arXiv:1305.4557, Problem 1).

**Credit.** Most of sections 2, 4, 6, 7 and 8 is the method of J. Devine, arXiv:2612.22879v1 (an unrefereed preprint). Each borrowed item carries his printed number and TeX label as [Dev 4.2 halfGraph];
"adapted" means the statement differs from his. All are proved here in full. Exact originals are in his paper.
blakestone-x/math (Connected-k-Blocks-Minimum-Degree-Neighborhood-Spread-20261224) claimed earlier that minimum degree 2k-3 forces a connected k-block; Theorem A gives, under minimum degree 2k-3, a connected inseparable set of at least k vertices. This is weaker than their conclusion, which is about the maximal set. Their claim predates this work and is not implied here (their proof was not checked).

**Outside results used.** Only Konig's theorem: in a bipartite graph the largest matching and the smallest vertex cover have the same size (CITED, classical).

**Labels.** Every numbered statement below is PROVED here, given Konig's theorem. GAP: none known to the author.

## 0. Definitions and statements
Graphs are finite and simple; k >= 3; c = k - 3/2. "A\B" is set difference, "n" intersection, "u" union. N(X) is the set of vertices outside X with a neighbour in X. K_S is the complete graph on a set S; "H + K_S" means H with S completed to a clique.

- *Separation* of G: (P,Q) with P u Q = V(G) and no edge between P\Q and Q\P. *Order* |P n Q|. *Proper*: P\Q and Q\P both non-empty. It *separates* x and y if one is in P\Q and the other in Q\P. (Q,P) is then also a separation. "Small" means order < k.
- A set is *inseparable* if no small separation separates two of its vertices. (Two vertices are separated by a small separation iff they are non-adjacent and deleting some fewer than k other vertices leaves them in different components.) A subset of an inseparable set is inseparable, and so is every clique.
- *Block*: a maximal inseparable set among those with at least k vertices. Every inseparable set with >= k vertices lies in a block.
- *Good set*: an inseparable set of >= k vertices that induces a connected subgraph of G.
- eps(G) = e(G) - c|G| + (k-1)^2/2 [Dev 3.3]. **(E)** eps(K_t) = t(t-1)/2 - (k-3/2)t + (k-1)^2/2 = (k-1-t)^2/2 for t >= 0 [Dev 3.5 cliqueExcess]. Adding an edge raises eps by 1.

**Theorem A.** A graph with n >= k-1 vertices and no good set satisfies eps(G) <= 0, that is, e(G) <= ((2k-3)n - (k-1)^2)/2.

**Corollary.** For k >= 3 every non-empty graph of average degree >= 2k-3 has a good set. If average degree >= d forces a block, then d >= 2k-3, so average degree >= d also forces a good set.

**Theorem M.** Let n = |G| >= k-1 and let K_1,...,K_m (m >= 0) be all the blocks of G. If every K_i is a clique, then eps(G) <= Psi(G) := sum_i (|K_i|-k+1)^2/2.

*Proof of the Corollary from Theorem A.* If n >= k-1 and there is no good set, then 2e(G)/n <= 2k-3 - (k-1)^2/n < 2k-3. If 1 <= n <= k-2, the average degree is at most n-1 < 2k-3. This proves the first sentence.
For the second we need block-free graphs of average degree arbitrarily close to 2k-3 [Dev 3.1, 3.2 sharpnessConstruction, sharpness]. Let S be a clique on k-1 vertices, a and b distinct vertices of S, r >= 1.
For 1 <= i <= r add adjacent vertices x_i, y_i, with x_i joined to S\{a} and y_i joined to S\{b}. All x_i and y_i have degree (k-2)+1 = k-1. Suppose K is a block. As |S| = k-1, K has a vertex v outside S. The separation ({v} u N(v), V\{v}) has order k-1, so K is in {v} u N(v), and as |K| >= k they are equal.
If v = x_i then b (in S\{a}) and y_i are in K. But b is not adjacent to y_i, so ({y_i} u N(y_i), V\{y_i}), of order k-1, separates b from y_i, a contradiction. If v = y_i, use a and x_i in the same way. So there is no block.
Its excess is eps(K_{k-1}) + 2r(k-2) + r - 2rc = 0, so its average degree is 2k-3 - (k-1)^2/(k-1+2r), which tends to 2k-3. QED

## 1. Basic facts
**(F1)** Let J be inseparable, |J| >= k, and (P,Q) small. Then J lies in exactly one of P, Q. *Proof.* J cannot meet both P\Q and Q\P, so it lies in P or in Q; it cannot lie in P n Q, which has < k vertices.

**(F2)** Let G+ be obtained from G by adding edges, each between two vertices forming an inseparable pair of G. Then G and G+ have the same small separations, hence the same inseparable sets and blocks. *Proof.* No small separation of G separates the ends of a new edge, so it stays a separation of G+. The converse is clear.

**(F3)** Let (P,Q) be a separation of G, T = P n Q inseparable in G, |T| < k, and G_P = G[P] + K_T. Every inseparable set of G_P is inseparable in G. *Proof.* Let (U,W) be a small separation of G separating a, b in P. T lies in U or in W, since (U,W) does not separate two vertices of T.
So no added edge joins U\W to W\U, and (U n P, W n P) is a small separation of G_P separating a and b.

**(F4) Gluing count.** With the notation of (F3) (T need not be inseparable here), eps(G_P) + eps(G_Q) >= eps(G) + eps(K_T). *Proof.* Every edge of G is in G[P] or G[Q], and in both iff inside T. So e(G_P)+e(G_Q) = e(G) + e(G[T]) + 2(C(|T|,2) - e(G[T])) >= e(G) + C(|T|,2). Also |P|+|Q| = n+|T|. Insert in the definition of eps.

**(F5) Corners.** For separations (A,B), (P,Q) of G, (A n P, B u Q) and (A u P, B n Q) are separations, and their orders add up to |A n B| + |P n Q|.
*Proof.* A vertex of (A n P)\(B u Q) is in A\B and in P\Q, so its neighbours are in A n P. The second is the first with (A,B), (P,Q) replaced by (B,A), (Q,P) and the sides swapped. The two separators are (A n P n B) u (A n P n Q) and (B n Q n A) u (B n Q n P). A vertex of A n B n P n Q is in both; one in A n B outside P n Q lies in exactly one (first if in P\Q, second if in Q\P); similarly for P n Q outside A n B. No other vertex is in either. QED

## 2. Tools [all from Devine]
**2.1 Half-graph lemma** [Dev 4.1, 4.2 halfGraphDefinition, halfGraph; adapted to inseparable sets]. Let U u W = V(G), s = |U n W| < k, and let u_1,u_2,... and w_1,w_2,... be orderings of U\W and W\U. Let 0 <= l <= k-s be an integer such that every edge u_p w_q of G has p+q <= l. Let J be inseparable, |J| >= k.
If l+s < k, then J is in U or in W. If l+s = k and J meets both U\W and W\U, then U n W is in J.
*Proof.* Let J meet both U\W and W\U, with i, j the largest indices such that u_i, w_j are in J. If l = 0, (U,W) is a small separation separating u_i from w_j, impossible. So l >= 1.
Suppose i+j >= l+1. As 2 <= l+1 <= i+j, choose integers 1 <= a <= i, 1 <= b <= j with a+b = l+1. Put U' = U u {w_q : q < b}, W' = W u {u_p : p < a}. Then U'\W' = {u_p : p >= a} and W'\U' = {w_q : q >= b}. An edge between them has p+q >= l+1, impossible.
So (U',W') is a separation, of order s+(a-1)+(b-1) = s+l-1 < k, and it separates u_i from w_j, a contradiction. So i+j <= l, and |J| <= |J n U n W| + i + j <= |J n U n W| + l <= s+l.
As |J| >= k, this excludes s+l < k; and if s+l = k then |J n U n W| = s. QED

**2.2 Matching lemma** [Dev 4.3 matchingExists]. Let (U,W) be a proper separation of least order among all proper separations of G, X in U n W. There is a matching of size min(|X|, |U\W|) between X and U\W. (By symmetry also between X and W\U, of size min(|X|,|W\U|).)
*Proof.* If not, by Konig there is Z in X u (U\W), |Z| < min(|X|,|U\W|), meeting every edge between X and U\W. Put P = (U\X) u Z, Q = W u Z. Then P u Q = V(G); P\Q = (U\W)\Z is non-empty as |Z| < |U\W|; Q\P = (W\U) u (X\Z) contains W\U, which is non-empty.
An edge between P\Q and Q\P would go from (U\W)\Z to X\Z (it cannot go to W\U), but Z meets it. So (P,Q) is a proper separation, with P n Q = ((U n W)\X) u Z of order |U n W| - |X| + |Z| < |U n W|, a contradiction. QED

**2.3 Replacement** [Dev 4.5, 4.6 replacementSetting, replacementHalfGraph]. Let (U,W) be a separation, X = {x_1,...,x_r} in U n W, r >= 1, u_1,...,u_r distinct vertices of U\W and w_1,...,w_r distinct vertices of W\U, with x_i adjacent to u_i and w_i for all i.
G' is obtained from G-X by adding u_i w_j for all 1 <= j <= i <= r such that x_i w_j and x_j u_i are edges of G.

**2.4** [Dev 4.4 replacementInseparable]. If J is in U\X, or in W\X, and J is inseparable in G', then J is inseparable in G.
*Proof.* Let J be in U\X, and suppose a small separation (C,D) of G has a in C\D, b in D\C with a, b in J. Let Z = {w_i : x_i in C n D}, C' = (C\X) u Z, D' = (D\X) u Z. Then C' u D' = V(G'), C'\D' is in C\D and D'\C' in D\C.
An edge of G' between C'\D' and D'\C' is not in G, so it is some u_i w_j, with x_j u_i in E(G). Now x_j is adjacent to u_i and to w_j, one in C\D and the other in D\C, so x_j is in C n D and w_j is in Z, a contradiction. So (C',D') is a separation of G', of order at most |(C n D)\X| + |Z| = |C n D| < k.
As a, b are in U, they are not in Z, so (C',D') separates them: contradiction. If J is in W\X, use Z = {u_i : x_i in C n D}: for the edge u_i w_j, x_i is adjacent to u_i and to w_j, so x_i is in C n D and u_i in Z. QED

**2.5** [Dev 4.8 replacementExcess]. eps(G') >= eps(G) + (k - 1/2 - |N(X)|)|X|.
*Proof.* For j < i let P_ij = {x_i x_j, x_i w_j, x_j u_i}, and P_ii = {x_i u_i, x_i w_i}. These sets of pairs are disjoint: x_a w_b occurs only in P_ab (b <= a), x_a u_b only in P_ba (a <= b).
Passing to G' we delete the edges of G in P_ij and add u_i w_j if both x_i w_j and x_j u_i are edges. For j < i this loses at most 2 edges: at most 3-1 if both are present, at most 2 otherwise. For j = i it loses exactly 2-1 = 1. The added pairs are distinct and are not edges of G.
Every other deleted edge joins X to N(X) and is in no P_ij. There are r|N(X)| pairs between X and N(X), and each P_ij (j <= i) contains exactly two of them, so there are at most r|N(X)| - r(r+1) other deleted edges.
Total loss <= r|N(X)| - r(r+1) + r(r-1) + r = r|N(X)| - r. As r vertices disappear, eps rises by at least cr - r|N(X)| + r. QED

## 3. Two lemmas on blocks, and how Theorem M gives Theorem A [ours]
**3.1 Lemma.** The blocks can be numbered K_1,...,K_m so that for each i >= 2 there is a set X_i, |X_i| <= k-1, with K_i n K_j in X_i for all j < i.
*Proof.* It suffices to show: any family S of at least two blocks has a member K and a small separation (P,Q) with K in P and every other member of S in Q. (Give K the last number, X = P n Q, and repeat with S\{K}.)
A small separation *distinguishes* two blocks if they lie in different sides (see F1). Two distinct blocks K, K' are always distinguished: K u K' is not inseparable, by maximality, so some small separation separates two of its vertices x, y. They are not both in K or both in K'; say x in K is in P\Q and y in K' in Q\P. Then K is in P and K' in Q by (F1).
Choose (P,Q) of least order among the small separations distinguishing two members of S. Let S_P be the set of members of S lying in P, and L a member lying in Q. Then
 (*) S_P is non-empty, L in S lies in Q, and every small separation distinguishing L from a member of S_P has order >= |P n Q|.
Whenever (*) holds and |S_P| >= 2 we find a new small (P',Q') and L' with (*) and smaller S_P. Let (U,W) have least order among small separations distinguishing two members of S_P, named so that L is in W. Let J_1 in U, J_2 in W be such members.
The separation (P u U, Q n W) has J_1 in its first and L in its second side. If it is small, it distinguishes them and has order >= |P n Q| by (*); if not, its order is >= k > |P n Q|. By (F5), (P',Q') = (P n U, Q u W) has order <= |U n W| < k.
A member of S lying in P' lies in P and in U, so it is in S_P and is not J_2; J_1 is such a member. So the new set S_P' is non-empty and smaller than S_P. Put L' = J_2, which lies in W, so in Q'.
A small separation distinguishing J_2 from a member of S_P' distinguishes two members of S_P, so has order >= |U n W| >= |P' n Q'|. So (*) holds again. The process ends with |S_P| = 1, and then all other members of S lie in Q. QED

**3.2 Lemma.** Let G have no good set, K a block, X in K, |X| <= k-1 (X may be empty), H = G[K] + K_X. Then eps(H) <= 0.
*Proof.* The components S_1,S_2,... of G[K] are inseparable and connected, so |S_i| <= k-1. Put q = k-1-|X| >= 0, t_i = |S_i n X|, y_i = |S_i\X|, g_i = k-1-t_i. Then g_i >= q and 0 <= y_i <= g_i.
Build H from K_X, which has eps = q^2/2, by adding the sets S_i\X. The i-th adds y_i vertices and at most y_i t_i + y_i(y_i-1)/2 edges, so it changes eps by at most y_i t_i + y_i(y_i-1)/2 - (k-3/2)y_i = -f_i with f_i = y_i(g_i - y_i/2) >= 0. We need sum f_i >= q^2/2.
If some y_i >= q: y(g_i - y/2) is non-decreasing for y <= g_i, so f_i >= q(g_i - q/2) >= q^2/2. If all y_i < q: f_i >= y_i(q - q/2) = q y_i/2, and sum y_i = |K|-|X| >= k-(k-1-q) = q+1, so sum f_i >= q(q+1)/2. QED

**3.3 Theorem M implies Theorem A.** Let G have no good set, n >= k-1, blocks numbered as in 3.1. Let G+ be G with every K_i completed. By (F2) G+ has the same blocks, now cliques, so eps(G+) <= Psi(G+) = sum_i eps(K_{|K_i|}) by Theorem M and (E). If m = 0 this is eps(G) <= 0. Let m >= 1.
Let N_i be the set of non-adjacent pairs of G inside K_i, and N their union. Then
 eps(G) = eps(G+) - |N| <= sum_i ( eps(K_{|K_i|}) - |N_i| ) + sum_i |N_i| - |N| = sum_i eps(G[K_i]) + ( sum_i |N_i| - |N| ).
A pair lying in exactly s >= 1 of the N_i contributes s-1 to the last bracket: charge 1 to each of these i except the smallest. A pair charged to i lies in K_i n K_j for some j < i, so in X_i n K_i. So the bracket is at most the sum over i >= 2 of the number of non-adjacent pairs of G in X_i n K_i, and
 eps(G) <= eps(G[K_1]) + sum_{i>=2} eps(G[K_i] + K_{X_i n K_i}) <= 0 by Lemma 3.2. QED

It remains to prove Theorem M.

## 4. Theorem M: the minimal counterexample
Suppose Theorem M fails and let G be a counterexample with n least. K_1,...,K_m are the blocks of G, all cliques, and eps(G) > Psi(G) >= 0. On k-1 vertices eps <= eps(K_{k-1}) = 0, so n >= k. For a set I of indices put Psi_I = sum_{i in I} (|K_i|-k+1)^2/2.

**4.0 Transfer principle** [ours]. Let G' be a graph with |G'| < n and V(G') in V(G), such that
 (a) every inseparable set of G' with >= k vertices is contained in some K_i;
 (b) for each i, either |K_i n V(G')| < k, or K_i is in V(G') and is a clique of G'. Let I be the set of i of the second kind.
Then eps(G') <= Psi_I + max(k-1-|G'|,0)^2/2.
*Proof.* If |G'| < k-1, then eps(G') <= eps(K_{|G'|}) = (k-1-|G'|)^2/2, and Psi_I >= 0. Let |G'| >= k-1. The blocks of G' are exactly the K_i with i in I. Indeed for i in I, K_i is a clique of G' with >= k vertices, so lies in a block J of G', and J is in some K_j by (a). Then K_i is in K_j, so i = j by maximality in G, and J = K_i.
Conversely a block J of G' is in some K_j; then |K_j n V(G')| >= k, so j is in I, K_j is inseparable in G' and contains J, so J = K_j. So all blocks of G' are cliques, and eps(G') <= Psi_I by minimality of n. QED

**4.1 Every vertex has degree >= k-1; and |P| >= k for every proper separation (P,Q) of any order** [Dev 4.9 minimumDegree, adapted].
*Proof.* Let d(v) <= k-2. No K_i contains v, since K_i is a clique with >= k vertices. If a small separation (P,Q) of G separates two vertices of G-v, so does (P\{v},Q\{v}) in G-v. So inseparable sets of G-v are inseparable in G and (a) holds; (b) holds with all i in I.
As |G-v| = n-1 >= k-1, eps(G-v) <= Psi(G). But eps(G-v) = eps(G) + c - d(v) >= eps(G) + 1/2, a contradiction. A vertex of P\Q and its >= k-1 neighbours lie in P. QED

**4.2 No small proper separation (P,Q) has T = P n Q inseparable** [ours; cf. Dev 4.10].
*Proof.* Suppose it does; t = |T|. Take G_P = G[P] + K_T and G_Q. (a) holds for both by (F3). Each K_i lies in exactly one of P, Q (F1). If in P, it is a clique of G_P. If not, |K_i n P| <= |P n Q| < k. So (b) holds, and the index sets of G_P and G_Q partition {1,...,m}.
Both graphs have at least k vertices (4.1) and fewer than n. So eps(G_P) + eps(G_Q) <= Psi(G). By (F4) the left side is >= eps(G) + eps(K_t) >= eps(G) > Psi(G), a contradiction. QED

**4.3 Lemma** [Dev 4.7, 4.10 replacementBlocks, neighbourhoodLarge; adapted: blocks exist but avoid X]. Let (U,W) be a small separation, X in U n W non-empty, with matchings from X into U\W and from X into W\U that saturate X, and K_i n X empty for every i. Then |N(X)| >= k.
*Proof.* Suppose |N(X)| <= k-1. Let r = |X|, X = {x_1,...,x_r}, u_i and w_i the vertices matched to x_i, G' as in 2.3. The matchings show |U\W|, |W\U| >= r >= 1, so (U,W) is proper and |U|, |W| >= k by 4.1.
|G'| = |U| + |W\U| - r >= |U| >= k, and |G'| < n. By 2.5, eps(G') >= eps(G) + r/2 > Psi(G). Every K_i avoids X, so is a clique of G', and (b) holds with all i in I. If (a) held for G', then eps(G') <= Psi(G), a contradiction. So G' has an inseparable set J, |J| >= k, contained in no K_i. J is not inseparable in G.
By 2.4, J is not in U\X and not in W\X. So J meets both U\W and W\U.
Apply 2.1 to G' with the sets U\X and W\X, whose differences are U\W and W\U and whose intersection is Z = (U n W)\X. Order U\W as u_r,...,u_1 followed by the rest, W\U as w_1,...,w_r followed by the rest. An edge of G' between them is some u_i w_j with j <= i, with positions r+1-i and j of sum <= r+1. Take l = r+1; |Z| + l = |U n W| + 1 <= k.
Since J meets both differences, 2.1 gives |U n W| = k-1 and that Z is in J. So Z is inseparable in G', and in G by 2.4. Also |Z| = k-1-r.
Consider G-X with its separation (U\X, W\X), and G_U = G[U\X] + K_Z, G_W = G[W\X] + K_Z.
Inseparable sets of G_U are inseparable in G: a small separation (P,Q) of G separating a, b in U\X does not separate two vertices of Z, so its restriction to U\X is a small separation of G_U separating a and b. Same for G_W. So (a) holds.
Each K_i lies in exactly one of U, W and avoids X. If in U, it is a clique of G_U; if not, |K_i n U| <= |U n W| < k. So (b) holds and the index sets of G_U, G_W partition {1,...,m}.
|G_U| = |U\W| + |Z| >= r + (k-1-r) = k-1, |G_U| < n, and the same for G_W. So eps(G_U) + eps(G_W) <= Psi(G).
On the other hand, deleting X removes at most r|N(X)| + r(r-1)/2 <= (k-1)r + r(r-1)/2 edges, so eps(G-X) >= eps(G) + (k-3/2)r - (k-1)r - r(r-1)/2 = eps(G) - r^2/2.
By (F4) in G-X, eps(G_U) + eps(G_W) >= eps(G-X) + eps(K_{k-1-r}) = eps(G-X) + r^2/2 >= eps(G) > Psi(G), a contradiction. QED

## 5. G has a proper separation of order <= k-2 [5.1-5.3 ours; 5.4 follows the proof of Dev 4.12; the configuration is the T-shaped separation of CDHH Lemma 4.4]
If G has no small proper separation, V(G) is inseparable, n >= k, so V(G) is the only block and a clique, and eps(G) = eps(K_n) = Psi(G), a contradiction. So there are small proper separations. Suppose the least order of a proper separation is k-1.

Call a non-empty set C *admissible* if |N(C)| <= k-1 and C u N(C) != V(G). Then (C u N(C), V(G)\C) is a proper separation of order |N(C)|, so |N(C)| = k-1. Admissible sets exist (P\Q for a proper separation (P,Q) of order k-1). Let C be a smallest one, T = N(C), |T| = k-1, D = V(G)\(C u T), non-empty. N(D) is in T.
By 4.2 a small separation (U,W) separates two vertices of T. It is proper, so of order k-1. Let u, w, z be the numbers of vertices of T in U\W, W\U, U n W; mu = |C n U n W|, d = |D n U n W|. So u, w >= 1 and
 u + w + z = k-1 = mu + z + d.   (1)

**5.1 If mu + z + u >= k, then mu >= w+1, u >= d+1, and D n (W\U) is empty.** The first two follow from (1). The set D n (W\U) has all its neighbours in (T n W) u (D n U n W), of size w+z+d = k-1-u+d <= k-2. If it were non-empty, it would be admissible (its union with its neighbourhood misses C) with a neighbourhood of size <= k-2, impossible.
By symmetry, if mu + z + w >= k then mu >= u+1, w >= d+1, and D n (U\W) is empty.

**5.2 C is in U n W.** Suppose C_1 = C n (U\W) is non-empty. C_1 != C: otherwise C is in U\W and T = N(C) is in U, but w >= 1. N(C_1) is in (T n U) u (C n U n W), of size u+z+mu, and C_1 u N(C_1) misses D. As C_1 is smaller than C it is not admissible, so u+z+mu >= k, and 5.1 applies.
 - If C n (W\U) is non-empty too, the same argument with U, W exchanged gives w+z+mu >= k. So D n (W\U) and D n (U\W) are empty, |D| = d < w < mu <= |C|. D is non-empty, |N(D)| <= |T| = k-1 and D u N(D) misses C, so D is admissible and smaller than C, a contradiction.
 - If C n (W\U) is empty, W\U is in T, so |W\U| = w < mu <= |C|. It is non-empty, N(W\U) is in U n W, and its union with N(W\U) lies in W, which misses C_1. So it is admissible and smaller than C, a contradiction.
The case that C n (W\U) is non-empty is symmetric.

**5.3 No K_i meets C.** Suppose K_i does. K_i is a clique, so K_i is in C u N(C) = C u T. By (F1) and symmetry let K_i be in U. Then K_i is in C u (T n U), so mu+z+u >= |K_i| >= k. By 5.1, w < mu and D n (W\U) is empty. By 5.2, C n (W\U) is empty.
So W\U is in T and has w < mu = |C| vertices; it is admissible, as in 5.2 (its union with its neighbourhood lies in W != V(G)), a contradiction.

**5.4 End.** U\W and W\U are admissible (non-empty, neighbourhood in U n W, union with it not V(G)), so both have at least |C| vertices. (U,W) has least order among proper separations, so 2.2 with X = C gives matchings saturating C into U\W and into W\U. By 5.3 and 4.3, |N(C)| >= k, but |N(C)| = k-1. This contradiction shows that G has a proper separation of order <= k-2. QED

## 6. The setting
From now on (A,B) is a proper separation of least order, a = |A n B| <= k-2. By 4.1, |A|, |B| >= k.

**6.0 Links and corners** [Dev 5.1 and his section 2]. For a separation (P,Q) of G, always relative to (A,B): the P-link is (A n B) n (P\Q), the Q-link (A n B) n (Q\P), the centre A n B n P n Q, the A-link (A\B) n P n Q, the B-link (B\A) n P n Q; the AP-corner is (A\B) n (P\Q), and AQ, BP, BQ are similar. We write [P],[Q],[A],[B],z for the sizes of the four links and the centre. So
 a = [P]+[Q]+z, |P n Q| = [A]+[B]+z.   (2)
(P,Q) is *A-dominant* if [A] >= max([P],[Q]), and *B-dominant* if [B] >= max([P],[Q]).

**6.1** [Dev 5.2 nonDominantCorner]. Let (P,Q) be a separation that is not A-dominant, [P] <= [Q]. Then [A] < [Q] and the AP-corner is empty. (The same with A, B exchanged; and with P, Q exchanged.)
*Proof.* Not A-dominant means [A] < max([P],[Q]) = [Q]. The separation (A n P, B u Q) has order [P]+z+[A] < [P]+z+[Q] = a. Its second-minus-first side contains B\A, non-empty. By minimality of a it is not proper, so its first-minus-second side, the AP-corner, is empty. QED

**6.2** [Dev 6.1 largeLink, adapted]. Every small proper separation (P,Q) is A-dominant or B-dominant.
*Proof.* Suppose neither, and [P] <= [Q]. By 6.1, [A] < [Q], [B] < [Q], and the AP- and BP-corners are empty. So P\Q is the P-link, non-empty as (P,Q) is proper. By minimality of a and (2), [A]+[B] >= [P]+[Q]. With [B] < [Q] this gives [A] > [P], and likewise [B] > [P]. So |P\Q| = [P] < |A\B|, |B\A|, and 2.2 for (A,B) with X = P\Q gives matchings saturating X into A\B and into B\A.
No K_i meets X: let x be in both. K_i is in P, as x is not in Q (F1). K_i is in A or in B, say A. Then K_i is in A n P, which is the union of the P-link, centre, A-link and the empty AP-corner, so |K_i| <= [P]+z+[A] < [P]+z+[Q] = a < k, a contradiction. For B the same with [B].
Now 4.3 with (U,W) = (A,B) gives |N(X)| >= k. But N(P\Q) is in P n Q, of order < k. Contradiction. QED

**6.3 Choices** [Dev 5.5, 6.3 sideGraphSetting, countingSideGraphSetting]. S_A is the set of small proper separations (P,Q) that are not A-dominant and have [P] <= [Q]. S_B is the set of those that are not B-dominant and have [P] <= [Q]. L_A is the union of the P-links over all (P,Q) in S_A, L_B the union of the P-links over S_B.
So for (P,Q) in S_B: it is A-dominant (6.2), the BP-corner is empty and [B] < [Q] (6.1). For S_A exchange A and B.
If L_B is empty put X_A = Y_A = empty. Otherwise choose (U_A,W_A) in S_B with non-empty U_A-link such that the size of its B-link is largest; call that link Lambda_A and its size b_A. Let x_A = max(b_A + a - (k-1), 0), and let X_A, Y_A be subsets of the U_A-link and the W_A-link, each of size x_A.
X_B, Y_B, (U_B,W_B) in S_A, b_B, x_B are defined in the same way with A and B exchanged. We state things for A; everything holds with A and B exchanged.

**6.4 The choice is possible, and bounds** [Dev 6.2, 6.4 countingSettingRefinement and the remark after 6.3]. Let L_B be non-empty.
 (i) The U_A- and W_A-links have size >= x_A. *Proof.* Write [.] for the links of (U_A,W_A). It is A-dominant, so b_A + [W_A] + z <= [B]+[A]+z = |U_A n W_A| <= k-1. As [W_A]+z = a-[U_A], we get [U_A] >= b_A+a-(k-1). Similarly for [W_A].
 (ii) Every neighbour in B\A of a vertex of U_A\W_A is in Lambda_A. *Proof.* It is in U_A and not in the empty BU_A-corner.
 (iii) b_A >= 1. *Proof.* A vertex of the U_A-link has a neighbour in B\A by 2.2; use (ii).
 (iv) x_A <= b_A - 1, by a <= k-2 and (iii). So x_A <= |B\A|, and since b_A + |A n U_A n W_A| = |U_A n W_A| <= k-1, x_A <= k-2-|A n U_A n W_A|.
 (v) For every v in L_B, all neighbours of v in B\A lie in the B-link of some (P,Q) in S_B with non-empty P-link, so |N(v)\A| <= b_A. *Proof.* v is in the P-link of some (P,Q) in S_B, whose BP-corner is empty; argue as in (ii), and use the choice of (U_A,W_A).
Also: X_A is in L_B; X_A n Y_A is empty; no edge of G joins X_A to Y_A.

**6.5 Representatives** [Dev 5.6, 6.5 sideGraphRepresentatives, countingRepresentatives]. For x in X_A there are distinct vertices u(x) in B\A adjacent to x, and for y in Y_A distinct vertices w(y) in B\A, such that w(y) is adjacent to y if y is in L_B and w(y) is in Lambda_A if y is not in L_B. All u(x) are in Lambda_A. (u- and w-representatives may coincide.)
*Proof.* As x_A <= |B\A|, 2.2 gives a matching saturating X_A into B\A, defining u, and one saturating Y_A n L_B into B\A, defining w there. u(x) is in Lambda_A by 6.4(ii). Among the x_A distinct vertices u(x), at least x_A - |Y_A n L_B| = |Y_A\L_B| are not of the form w(y) with y in Y_A n L_B; use distinct such vertices as w(y) for y in Y_A\L_B. QED

**6.6 The graph G_A** [Dev 5.7, 6.6 sideGraphConstruction, countingSideGraphConstruction]. Order X_A as x_1,x_2,... with the vertices of L_A last. Order Y_A as y_1,y_2,... with the vertices of Y_A\L_B first and those with w(y) outside Lambda_A last (the latter are in L_B by 6.5, so this is consistent). Write u_i = u(x_i), w_j = w(y_j).
The pair x_i y_j is *eligible* if x_i w_j is in E(G) and, in case y_j is in L_B, also y_j u_i is in E(G). F_A is the set of eligible pairs x_i y_j with i+j <= x_A+1 and x_i, y_j not in L_A. G_A = G[A\L_A] + F_A. The pairs in F_A are not edges of G.

**6.7 The graph G_A\*** [Dev 5.9, 5.11, 6.8 blockFreeSetting, completedSideGraphSetting, countingSetting]. T = (A n B)\(L_A u L_B). Among all small proper separations of G ((A,B) is one) let (C,D) be one for which min([C],[D]) is largest; the same (C,D) is used for both sides. R_A = (A\L_A) n ((C n D) u L_B).
T\D and T\C are disjoint. Order T\D as p_1,p_2,... and T\C as q_1,q_2,..., in each case with the vertices of Y_A first. G_A\* is G_A with T n C and T n D completed to cliques and with all p_i q_j such that i+j <= k-1-|R_A| added.
V(G_A\*) = A\L_A, and every edge of G_A\* that is not in G_A has both ends in T. G_B\* is defined with L_B, R_B = (B\L_B) n ((C n D) u L_A) and orderings of T\D, T\C with the vertices of Y_B first. |G_A\*|, |G_B\*| < n because B\A and A\B are non-empty.

**6.8 Restriction** [Dev 5.8 restrictedSeparation]. Let (P,Q) be a separation of G and Z in A\L_A with |Z| <= [B], containing an end of every edge of F_A between P\Q and Q\P. Then P' = (P n (A\L_A)) u Z, Q' = (Q n (A\L_A)) u Z is a separation of G_A of order <= |P n Q|, and P'\Q' = ((P\Q) n (A\L_A))\Z, Q'\P' = ((Q\P) n (A\L_A))\Z.
*Proof.* An edge of G_A between P'\Q' and Q'\P' is not in G, so in F_A, so has an end in Z, a contradiction. |P' n Q'| <= |P n Q n A| + |Z| <= |P n Q n A| + [B] = |P n Q|. The rest is clear. QED

## 7. The blocks of G_A\* and G_B\*
**7.1 If K_i is in A, then K_i avoids L_A** [ours]. *Proof.* Let v be in K_i and in the P-link of (P,Q) in S_A. K_i is in P by (F1). The AP-corner is empty and [A] < [Q] by 6.1. So K_i is in A n P, of size [P]+z+[A] < a < k, a contradiction. QED

So (b) of 4.0 holds for G_A\*: K_i in A gives K_i in A\L_A, a clique of G and so of G_A\*; K_i not in A lies in B and has |K_i n A| <= a < k. By (F1) each K_i is in exactly one of A, B, so the index sets for G_A\* and G_B\* partition {1,...,m}.

**7.2 Proposition** [Dev 5.16 completionFree, adapted]. Every inseparable set J of G_A\* with |J| >= k is inseparable in G. (Same for G_B\*.)
For the proof suppose that J is a counterexample. J is in A\L_A.

**7.3** [Dev 5.12 nonDominantCrossing]. Let (P,Q) be in S_B. Then T is in Q, and every edge of G_A\* between P\Q and Q\P is a pair x_i y_j in F_A with u_i and w_j in the B-link of (P,Q).
*Proof.* The P-link is in L_B, so T, a subset of A n B avoiding L_B, is in Q. Let e be such an edge. It is not in G; not both its ends are in T, since one is in P\Q; so e is in F_A, e = x_i y_j. Let v be its end in P\Q. As v is in A n B, it is in the P-link, so in L_B.
If v = x_i: v is adjacent to u_i, and to w_j by eligibility. If v = y_j: as y_j is in L_B, v is adjacent to w_j by 6.5 and to u_i by eligibility. So u_i, w_j are neighbours of v, in B\A, so in P, and not in the empty BP-corner (6.3): they are in the B-link. QED

**7.4** [Dev 5.13 blockAvoidsOneSet]. J is disjoint from X_A\L_A or from Y_A\L_A.
*Proof.* Clear if L_B is empty. Otherwise (U_A,W_A) is in S_B, X_A is in U_A\W_A and Y_A in W_A\U_A. Consider G_A\* with the sets U_A n (A\L_A), W_A n (A\L_A), whose intersection has size s <= |A n U_A n W_A| <= k-2-x_A by 6.4(iv).
Order the first difference by X_A\L_A in the order of 6.6, then the rest; the second by Y_A\L_A, then the rest. By 7.3 every edge between the differences is x_i y_j in F_A, with positions at most i and j, so of sum <= x_A+1. As (x_A+1)+s <= k-1, 2.1 gives that J is in U_A or in W_A. In the first case J misses Y_A\L_A, in the second X_A\L_A. QED

Fix Z_0 to be one of X_A\L_A, Y_A\L_A that is disjoint from J. Every pair in F_A has one end in each of these sets, so Z_0 contains an end of every pair in F_A.

**7.5** [Dev 5.14 transferSeparations]. Every small separation (P,Q) of G that separates two vertices of J is B-dominant.
*Proof.* Suppose not; it is proper, and we may name it so that [P] <= [Q]; then (P,Q) is in S_B. Let Z' be the set of vertices of Z_0 that are ends of edges of G_A\* between P\Q and Q\P. By 7.3 all these edges are in F_A, and Z' contains an end of each.
If Z_0 = X_A\L_A, the vertices u_i for x_i in Z' are distinct and in the B-link by 7.3; if Z_0 = Y_A\L_A, the same holds for the w_j with y_j in Z'. So |Z'| <= [B]. By 6.8 (P',Q') (with Z') is a separation of G_A of order <= |P n Q| < k. By 7.3 T is in Q, so in Q', so the edges added inside T do not join P'\Q' to Q'\P', and (P',Q') is a separation of G_A\*.
As J is disjoint from Z', it separates two vertices of J, a contradiction. QED

**7.6** [Dev 5.15 completionHalfGraph]. Let Z be in (A n B)\L_A such that Z n (T\D) and Z n (T\C) are initial segments of p_1,p_2,... and q_1,q_2,.... Let C' = (C n (A\L_A)) u Z and D' = (D n (A\L_A)) u Z. If (C',D') is a separation of G_A of order < k, then J is in C' or in D'.
*Proof.* Let z_C = |Z n (T\D)|, z_D = |Z n (T\C)|. A vertex of C' n D' outside R_A is in Z, not in C n D and not in L_B, so in T\D or T\C. So s := |C' n D'| <= |R_A| + z_C + z_D.
Order C'\D' by (T\D)\Z in the order of the p's, then the rest; and D'\C' by (T\C)\Z in the order of the q's, then the rest. (Note T n (C'\D') = (T\D)\Z and T n (D'\C') = (T\C)\Z.)
An edge of G_A\* between C'\D' and D'\C' is not in G_A, so it joins T\D to T\C and is not inside T n C or T n D; so it is some p_g q_h with g+h <= k-1-|R_A|. Because Z removes initial segments, its new positions are g-z_C and h-z_D, of sum <= k-1-|R_A|-z_C-z_D <= k-1-s. Now l = k-1-s >= 0 and l+s < k, so 2.1 applies. QED

**7.7** [Dev 5.3, 5.4 blockLocation, commonCut, adapted]. (C,D) separates two vertices of J.
*Proof.* By assumption J is not inseparable in G: some small (U,W) separates two vertices of J. It is proper, and B-dominant by 7.5. The separation (A n U, B u W) of G has order [U]+z+[A] <= [B]+z+[A] = |U n W| < k. Restricted to A\L_A it is a separation of G_A\*:
the edges of G_A\* not in G have both ends in A n B, which is in B u W. J has a vertex in W\U, which is not in A n U. As J is inseparable in G_A\*, J has no vertex in (A n U)\(B u W), the AU-corner. Similarly, with (A n W, B u U), none in the AW-corner. So J is in (A n B) u (A-link).
So J u (A n B) is contained in the union of the U-link, the centre, the A-link and the W-link, whose size is |(A n U) n (B u W)| + [W] <= k-1+[W]. Its size is |J| + |(A n B)\J| >= k + |(A n B)\J|. So [W] > |(A n B)\J|, and similarly [U] > |(A n B)\J|.
By the choice of (C,D), its C-link and D-link are both larger than |(A n B)\J|. They are subsets of A n B, so each contains a vertex of J. QED

**7.8 Proof of 7.2.** By 7.7 and 7.5, (C,D) is B-dominant. Let Z = Z_0 if F_A is non-empty, and Z = empty otherwise. Then Z is disjoint from J and contains an end of every pair in F_A.
|Z| <= [B], the B-link of (C,D): this is clear if Z is empty. Otherwise L_B is non-empty and |Z| <= x_A <= the size of the U_A-link, which is the smaller of the two links of the small proper separation (U_A,W_A). By the choice of (C,D), |Z| <= min([C],[D]) <= [B].
By 6.8, C' = (C n (A\L_A)) u Z, D' = (D n (A\L_A)) u Z is a separation of G_A of order <= |C n D| < k, and it separates two vertices of J, by 7.7 and as Z misses J.
Z is in (A n B)\L_A. As X_A is in L_B, X_A n T is empty, so Z n T is empty or equals Y_A n T. The vertices of Y_A come first among the p's and among the q's, so Z n (T\D) and Z n (T\C) are initial segments. By 7.6 J is in C' or in D', a contradiction. For G_B\* exchange A and B: all definitions, including the choice of (C,D), are symmetric. QED

**7.9 Consequence.** 7.2 gives (a) of 4.0 for G_A\* and G_B\* (an inseparable set of G with >= k vertices lies in a block). With 7.1 and 4.0,
 eps(G_A\*) + eps(G_B\*) <= Psi(G) + max(k-1-|G_A\*|,0)^2/2 + max(k-1-|G_B\*|,0)^2/2.   (3)

## 8. Counting [Devine's section 6.2]
M_A is the set of non-adjacent (unordered) pairs of distinct vertices of A n B that meet L_A; M_B the same for L_B. We prove
 eps(G_A\*) + eps(G_B\*) >= eps(G) + (k-1-a)^2/2 + max(k-1-|G_A\*|,0)^2/2 + max(k-1-|G_B\*|,0)^2/2.   (4)

**8.1** [Dev 6.10 survivingPairsOneSide]. Let Y' be the set of the last y' vertices of Y_A in the order of 6.6 (0 <= y' <= x_A). Let C_A be the set of pairs x_i y_j with i+j <= x_A+1, y_j not in Y', and x_i, y_j not in L_A. Let P_A be the set of pairs between X_A and Y_A that meet L_A. Then
 |C_A| >= (x_A^2 - y'^2)/2 - |P_A| + |Y_A n X_B|^2/2 + |X_A n X_B| |Y_A n Y_B|/2.
*Proof.* Write x = x_A. Let T_A be the set of pairs x_i y_j with i+j <= x+1 and y_j not in Y'. For j = 1,...,x-y' there are x+1-j of them, so |T_A| = x(x+1)/2 - y'(y'+1)/2. As C_A = T_A\P_A,
 |C_A| = |T_A| - |P_A| + |P_A\T_A| = (x^2-y'^2)/2 - |P_A| + (x-y')/2 + |P_A\T_A|.
Let R be the set of pairs x_i y_j with y_{x+1-i} and y_j both in X_B, and S the set of pairs between X_A n X_B and Y_A n Y_B. X_B is in L_A, so R and S are in P_A. X_B n Y_B is empty, so R n S is empty. |R| = |Y_A n X_B|^2 and |S| = |X_A n X_B| |Y_A n Y_B|. It suffices to show |R|+|S| <= 2|P_A\T_A| + (x-y').
At most |P_A\T_A| pairs of R u S are outside T_A. Exactly x-y' pairs of T_A have i+j = x+1. For the remaining pairs, those of R u S in T_A with i+j <= x, consider the map x_i y_j -> x_{x+1-j} y_{x+1-i}. It is injective, and its images have index sum 2x+2-i-j > x+1, so are not in T_A.
They are in P_A: for x_i y_j in R because y_{x+1-i} is in X_B, so in L_A; for x_i y_j in S because x_i is in X_B, so in L_A, the vertices of L_A come last in the order of X_A, and x+1-j > i, so x_{x+1-j} is in L_A. So there are at most |P_A\T_A| remaining pairs. QED

**8.2** [Dev 6.11 survivingPairCount]. With Y'_A, Y'_B final segments of sizes y'_A, y'_B and C_A, C_B as in 8.1 for the two sides,
 |C_A| + |C_B| + |M_A n M_B| >= (x_A^2 - y'_A^2 + x_B^2 - y'_B^2)/2.
*Proof.* Every pair in P_A meets L_A by definition and L_B because X_A is in L_B, lies in A n B, and is non-adjacent. So P_A is in M_A n M_B; likewise P_B. A pair in P_A n P_B, written {p,q} with p in X_A and q in Y_A, has either p in X_B, q in Y_B or p in Y_B, q in X_B; conversely such pairs meet L_A and L_B. So
|P_A n P_B| = |X_A n X_B||Y_A n Y_B| + |X_A n Y_B||Y_A n X_B|. Add 8.1 for both sides. The terms with intersections add up to |X_A n X_B||Y_A n Y_B| + (|Y_A n X_B|^2 + |X_A n Y_B|^2)/2 >= |P_A n P_B|. So |C_A|+|C_B| >= (...)/2 - |P_A| - |P_B| + |P_A n P_B| = (...)/2 - |P_A u P_B|. QED

From now on Y'_A is the set of the last y'_A := min( |Y_A n L_B|, |B|-k+1-x_A ) vertices of Y_A, and r_A := |L_B\(X_A u Y'_A)|. This makes sense: if x_A = 0 then Y_A is empty and y'_A = 0, as |B| >= k. If x_A > 0 then x_A + k-1 = a + b_A and
 |B|-k+1-x_A = |B|-a-b_A = |(B\A)\Lambda_A| >= 0.   (5)
As the vertices of Y_A\L_B come first, Y'_A is in L_B. It is disjoint from X_A, so |L_B| = x_A + y'_A + r_A.

**8.3** [Dev 6.12 sideGraphEdgeCount]. With h = k-1-a+x_A and e_B = e(L_B, B\A) (the number of edges of G between L_B and B\A),
 |F_A| >= |C_A| - h|L_B| + e_B - y'_A r_A.
*Proof.* If L_B is empty both sides are 0. Let L_B be non-empty. By the definition of x_A, h >= b_A. So |N(v)\A| <= b_A <= h for v in L_B, by 6.4(v).
If y_j is not in Y'_A, then w_j is in Lambda_A: otherwise x_A > 0, and the y with w(y) outside Lambda_A are in L_B, come last, and by (5) number at most min(|Y_A n L_B|, |B|-k+1-x_A) = y'_A, so all are in Y'_A.
Eligible pairs in C_A are in F_A. A non-eligible pair x_i y_j in C_A has x_i w_j not in E(G), or y_j in L_B and y_j u_i not in E(G).
 - Fix x_i. By 6.4(ii) all its |N(x_i)\A| neighbours in B\A are in Lambda_A. The w_j with y_j not in Y'_A are distinct vertices of Lambda_A. So at most b_A - |N(x_i)\A| <= h - |N(x_i)\A| of them are not adjacent to x_i.
 - Fix y_j in (Y_A\Y'\_A) n L_B. Then y'\_A < |Y_A n L_B|, so y'\_A = |B|-k+1-x_A = |(B\A)\Lambda_A| by (5). So y_j has at least |N(y_j)\A| - y'\_A neighbours in Lambda_A. The u_i are distinct vertices of Lambda_A (6.5). So at most h - |N(y_j)\A| + y'\_A of them are not adjacent to y_j.
X_A and (Y_A\Y'\_A) n L_B are disjoint subsets of L_B, and the second is in L_B\(X_A u Y'\_A), so has at most r_A vertices. As h - |N(v)\A| >= 0 for all v in L_B, the number of non-eligible pairs in C_A is at most sum_{v in L_B} (h - |N(v)\A|) + y'\_A r_A = h|L_B| - e_B + y'\_A r_A. QED

**8.4** [Dev 6.13 compensationCount].
 eps(G_A) + eps(G_B) >= eps(G[A]) + eps(G[B]) + |M_A u M_B| + max(k-1-|G_A|,0)^2/2 + max(k-1-|G_B|,0)^2/2.
*Proof.* Let L = |L_B|. Deleting L_B from G[B] deletes e_B edges to B\A and C(a,2) - C(a-L,2) - |M_B| = aL - L^2/2 - L/2 - |M_B| edges inside A n B. So
 eps(G[B\L_B]) - eps(G[B]) = (k-3/2)L - e_B - aL + L^2/2 + L/2 + |M_B| = |M_B| - e_B + (k-1-a)L + L^2/2.
Add 8.3: the e_B terms cancel, and
 eps(G[B\L_B]) + |F_A| >= eps(G[B]) + |M_B| + |C_A| + L^2/2 - x_A L - y'_A r_A.
With L = x_A+y'_A+r_A: L^2/2 - x_A L = L(L-2x_A)/2 = ((y'_A+r_A)^2 - x_A^2)/2. So the last three terms equal (y'_A^2 + r_A^2 - x_A^2)/2, and
 eps(G[B\L_B]) + |F_A| >= eps(G[B]) + |M_B| + r_A^2/2 + |C_A| - (x_A^2 - y'_A^2)/2.
Add the same with A and B exchanged. The left side becomes eps(G_A) + eps(G_B), since eps(G_A) = eps(G[A\L_A]) + |F_A| and eps(G_B) = eps(G[B\L_B]) + |F_B|. By 8.2 the right side is at least eps(G[A]) + eps(G[B]) + |M_A| + |M_B| - |M_A n M_B| + r_A^2/2 + r_B^2/2.
Finally r_A = L - x_A - y'_A >= L - x_A - (|B|-k+1-x_A) = k-1-(|B|-L) = k-1-|G_B|, and r_A >= 0. Similarly r_B >= max(k-1-|G_A|,0). QED

**8.5** [Dev 6.14 completionEdgeCount]. e(G_A\*) - e(G_A) + e(G_B\*) - e(G_B) >= C(|T|,2) - e(G[T]).
*Proof.* Each pair in F_A has an end in X_A, so in L_B, and each pair in F_B an end in L_A. So G_A[T] = G_B[T] = G[T]. We show that every non-edge of G[T] is counted.
A pair in T not joining T\D to T\C lies in T n C or in T n D. If it is a non-edge of G, it is added in both graphs. The pairs between T\D and T\C are all non-edges of G. Let t_1 = |T\D|, t_2 = |T\C|. We show that at least t_1 t_2 such edges are added, in the two graphs together.
First, t_1 + t_2 + |R_A| + |R_B| <= 2k-3. The four sets lie in (A n B) u (C n D). T\D and T\C are disjoint from each other and from R_A u R_B, since vertices of T are not in L_A u L_B. R_A n R_B is in (A\L_A) n (B\L_B) = T, so equals T n C n D. So the sum of the four sizes is at most |(A n B) u (C n D)| + |A n B n C n D| = a + |C n D| <= (k-2)+(k-1).
For 1 <= g <= t_1 and 1 <= h <= t_2: if g+h <= k-1-|R_A|, count the edge p_g q_h of G_A\*. If g+h >= k-|R_A|, then (t_1+1-g)+(t_2+1-h) <= 2k-1-|R_A|-|R_B|-(k-|R_A|) = k-1-|R_B|; count the edge of G_B\* joining the vertices with positions t_1+1-g and t_2+1-h in the orderings used for G_B\*. Different (g,h) counted in the same graph give different edges. QED

**8.6 Proof of (4)** [Dev 6.15 completedSideGraphExcess]. A non-edge of G[A n B] meets L_A u L_B or lies in T, not both, so |M_A u M_B| + C(|T|,2) - e(G[T]) = C(a,2) - e(G[A n B]). Since |G_A\*| = |G_A| and |G_B\*| = |G_B|, 8.5 and 8.4 give
 eps(G_A\*) + eps(G_B\*) >= eps(G[A]) + eps(G[B]) + C(a,2) - e(G[A n B]) + the two max terms.
Now e(G[A]) + e(G[B]) = e(G) + e(G[A n B]) and |A|+|B| = n+a, so eps(G[A]) + eps(G[B]) + C(a,2) - e(G[A n B]) = eps(G) + eps(K_a) = eps(G) + (k-1-a)^2/2. QED

**8.7 End of the proof of Theorem M.** (3) and (4) give eps(G) + (k-1-a)^2/2 <= Psi(G). As a <= k-2 this gives eps(G) < Psi(G), contradicting the choice of G. So Theorem M holds, and with 3.3 so does Theorem A. QED

## 9. Edge cases checked, and where to attack
- No step uses that G is block-free. Existence of blocks is dealt with at five places: 4.0 (transfer), 4.3 (blocks avoid X), 5.3, 6.2 and 7.1 (blocks avoid the deleted sets).
- Small sides: |G_A\*| < k-1 is covered by the max term in 4.0 and matched by r_B in 8.4. a = 0 is allowed: then all links, X, Y, T, F are empty, and (4) reads eps(G[A]) + eps(G[B]) = eps(G) + (k-1)^2/2. L_B empty and x_A = 0 are treated in 7.4, 7.8 and 8.3.
- A negative or zero cutoff k-1-|R_A| in 6.7 means that no p_i q_j is added; 7.6 and 8.5 remain valid.
- The hypotheses "least order" in 2.2 and 6.1 are used only for (A,B), and for (U,W) of order k-1 in section 5, where k-1 is the least order.
- Suggested order of attack: 5.1 to 5.3; 6.2; 7.2 to 7.8 (that J may be any inseparable set and that maximality is never used); 8.1 (the injection) and 8.3; the charging in 3.3.
- No computation and no Lean were done in the original written review (historical note; see [the later Lean proof](lean/REPORT.md)).
