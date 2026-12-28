# Almost all near-regular tournaments are universally decomposable (candidate proof)

Work in progress, 28 December 2026. AI-written, reviewed by AI only (Claude, then GPT Sol). Not peer reviewed. No Lean proof; no computation used.

**Problem** (arXiv 2612.36766v1, last Problem of the Conclusion). For even n, rho(n) is the proportion of universally decomposable (UD) tournaments among near-regular tournaments of order n, up to isomorphism. Determine the asymptotics of rho(2k); is lim rho(2k) = 1?

**Theorem 1.** Yes. There are constants 0 < c < C such that for all large even n, e^{-Cn} <= 1 - rho(n) <= e^{-cn}. That is, 1 - rho(n) = e^{-Theta(n)}. The same holds for labelled tournaments.

(Not determined: the constant in the exponent, or whether it converges.)

**Theorem 2 (deterministic).** There is n0 such that every near-regular tournament T of even order n = 2m >= n0 satisfying (Q) below is UD.

**Input used, CITED.** McKay, Combinatorica 10 (1990) 367-377, Theorem 3.1: for odd N, the number RT(N) of labelled regular tournaments is (1+o(1)) (2^{N+1}/(pi N))^{(N-1)/2} (N/e)^{1/2}. (Read in the author's own copy; the theorem states it as 2^{(N^2-1)/2} e^{-1/2} / (pi^{(N-1)/2} N^{N/2-1}) with relative error O(N^{-1/2+eps}), which is the same expression.) Also the Gallai-Milgram theorem, Hall's theorem and Hoeffding's (Chernoff-type) bound for sums of independent indicators. Everything else is proved here.

Notation: V+ / V- are the vertices with out-degree m / m-1. |V+| = |V-| = m. N+(x), N-(x) are out-/in-neighbourhoods. "n large" is used freely. A trail may repeat vertices, not arcs. All inequalities have slack; rounding is ignored.

**(Q)** With n = 2m:
- (Q1) |N+(x) ∩ N-(y)| >= 0.24n for all ordered pairs x != y;
- (Q2) |N+(x) ∩ V-| >= 0.24n for x in V+; |N-(y) ∩ V+| >= 0.24n for y in V-; |(N+(x) ∪ N+(x')) ∩ V-| >= 0.36n for distinct x, x' in V+.

---
## Part A. Proof of Theorem 2

**A0. Reduction.** All total degrees are n-1, odd, so k >= m trails are allowed. Merging two entries of a length list and later splitting the trail shows it is enough to treat k = m. Fix a_1,...,a_m >= 1 with sum n(n-1)/2.

Constants: eta = 10^{-3}, p = eta/100, kappa = p^2/1000.

**A1. Matching.** There is a perfect matching s_i -> t_i (i = 1..m) of arcs from V+ to V-. Hall: let S ⊂ V+ be non-empty. If |S| <= 0.24n use one vertex. If 2 <= |S| <= 0.36n use the third part of (Q2). If |S| > 0.36n then |V+ \ S| < 0.14n < 0.24n, so every y in V- has an in-neighbour in S. The pairs (s_i,t_i) use each vertex once. Let M be the set of these arcs and M1 = {s_i t_i : a_i = 1}.

**A2. The long lengths B.** The a_i < (1-eta)n sum to less than (1-eta)n^2/2, so the a_i >= (1-eta)n sum to more than eta n^2/2 - n/2 >= eta n^2/10. Let B be a minimal set of indices with a_i >= (1-eta)n and sum_B a_i >= eta n^2/10. Put J = |B| >= 1. By minimality (J-1)(1-eta)n < eta n^2/10, so J <= eta n/5. Let I = [m] \ B. (If one a_i is of order n^2, B may be a single index. That is fine.)

**A3. The set H.** Put each vertex in H independently with probability 0.6, Z = V \ H. By Chernoff and (Q1) we can fix H so that, for all x != y:
0.59n <= |H| <= 0.61n; |N+(y) ∩ H| >= 0.29n; |N-(y) ∩ Z| <= 0.21n; |N+(x) ∩ N-(y) ∩ H| >= 0.14n.

**A4. Flexible trails T_j, j in B.** *Claim.* There are pairwise arc-disjoint trails T_j (j in B) from s_j to t_j, avoiding M, of lengths b_j with 0.59n <= b_j <= 0.64n, such that
(F) for every h in H and q in {1000,1001,1002}, the arcs of T_j can be ordered as a trail from s_j to t_j whose q-th vertex (starting from 0) is h.
Moreover their union U0 uses at most 0.016n arcs at every vertex.

*Construction.* Choose distinct hubs h_j in Z \ {s_j,t_j}. (|Z| >= 0.39n > J+2.) Build the T_j one after another. T_j consists of a 2-path s_j -> . -> h_j, a 2-path h_j -> . -> t_j, and closed trails through h_j ("petals"):
 * long petals. Let G_j be the digraph of arcs of T[H] neither in M nor used so far. By Gallai-Milgram H is partitioned into at most alpha(G_j) directed paths of G_j. Cut these into pieces with at most 200 vertices. Reserve all arcs within the pieces before choosing any connecting arcs. A piece u_1...u_r becomes the petal h_j -> w -> u_1 -> ... -> u_r -> w' -> h_j, of length r+3 <= 203;
 * 340 petals of length 3 and 2 petals of length 4.
The vertices w, w' and those in the middle of the 2-paths, and all non-hub vertices of short petals, are called mid visits. A vertex may be chosen for a mid visit only if it has had fewer than eta n mid visits so far (over all j).

*Counts.* At a non-hub vertex the arcs of U0 ∪ M number at most: 2 per j from its place in a piece, at most 1 as some s_j or t_j, 1 from M, and 2 per mid visit. The total is at most 2J + 2 + 2(eta n + 1) <= 3 eta n. An independent set of G_j is a clique in the graph of excluded pairs in H, which has maximum degree <= 3 eta n (hubs lie in Z, so no vertex of H is a hub). So alpha(G_j) <= 3 eta n + 1 and there are at most 0.003n + 1 + |H|/200 <= 0.0062n pieces. Hence a hub carries at most 2(0.0062n + 342) + 2 + 3 eta n <= 0.016n arcs. The total number of mid visits is at most J(2·0.0062n + 700) <= (eta n/5)(0.013n), so at most 0.0026n vertices are ever saturated.

*The choices are possible.* For a 2-path x -> w -> y with x != y there are >= 0.24n candidates by (Q1). At most 0.0026n are saturated, and at most 0.032n are lost because xw or wy is in U0 ∪ M. The ends of each requested 2-path are distinct (pieces are in H, hubs in Z, h_j != s_j,t_j). For a short petal choose h_j -> w_1 (and w_1 -> w_2, w_2 != h_j, for length 4) greedily, and close it by a 2-path back to h_j.

*Length.* b_j <= |H| + 3·0.0062n + 4 + 1020 + 8 <= 0.64n and b_j >= |H|.

*(F).* h lies on a long petal at distance o in [2,201] from the hub. Traverse s_j -> . -> h_j (2 arcs), then short petals of total length q - 2 - o, then this long petal, then everything else, then go to t_j. We need q-2-o in [797,998] to be 3a+4b with b <= 2, a <= 340. Every such integer has this form. ∎

**A5. Reserve and main circuit.** Let T1 = T - U0 - M1. In T1 every ordered pair x != y has at least 0.2n 2-paths x -> w -> y, at least 0.1n of them with w in H. For each y the number of T1-arcs from y to H is >= 0.273n, and from Z to y is <= 0.21n. Every vertex has out-degree minus in-degree in {-1,0,1} in T1. (T has ±1, and the T_j and M1 are trails joining distinct pairs s_i, t_i.)

Let R contain each arc of T1 independently with probability p, F = T1 - R. By Chernoff we can fix R with:
 (R1) for x != y at least 0.05 p^2 n vertices w in H have x -> w -> y in R;
 (R2) out-degree and in-degree in R differ by at most n^{0.6} at each vertex;
 (R3) for all y, d+_R(y,H) - d-_R(Z,y) >= 0.05 pn;
 (R4) |R| <= 0.51 p n^2;
 (R5) in F, for x != y, there are at least 0.19n 2-paths x->w->y, at least 0.09n with w in H; and d+_F(y,H) >= 0.27n.

*Balancing.* The excess f(v) = d+_F(v) - d-_F(v) satisfies |f| <= n^{0.6}+1 and sums to 0. Choose a multiset of pairs (x,y) with f(x) > 0 > f(y) in which each v occurs |f(v)| times; at most n^{1.65} pairs. Greedily choose arc-disjoint 2-paths x -> w -> y in F for them, with each vertex used at most n^{0.7} times as w. At most n^{0.95} vertices are saturated and O(n^{0.7}) candidates are lost to used arcs, so this is possible. Let Y be the set of arcs of these 2-paths, F' = F - Y. Then F' is balanced (in = out at each vertex), and Y has at most 3n^{0.7} arcs at each vertex.

*Property (G).* A trail or closed trail has (G) if no three (cyclically) consecutive vertices of it lie in Z.

**Lemma 3.** Let D be a balanced digraph on V, a subdigraph of T, such that d-_D(Z,y) <= d+_D(y,H) for all y in Z, and for all distinct h,h' in H there is a w in H with h -> w -> h' in D. Then all arcs of D form one closed trail with (G).
*Proof.* At each y in Z pair the in-arcs with the out-arcs bijectively so that every in-arc from Z is paired with an out-arc to H. At y in H pair arbitrarily. This gives closed trails with (G). Each has length >= 3, as T has no 2-cycles, so it visits H. If two different closed trails visit the same h in H, exchange their successors at h. This merges them, and (G) survives, since the pairings at Z are unchanged. Do this until impossible. If two closed trails A, A' remain, take h in H on A, h' in H on A'. Then h != h'. Take w as in the hypothesis. The closed trail containing h -> w shares h with A so it is A. The one containing w -> h' shares w in H with A so it is A. It shares h' with A', so A = A', a contradiction. ∎

F' satisfies Lemma 3 (0.21n <= 0.27n - 3n^{0.7}; 0.09n > 6n^{0.7}). So F' is one closed trail C with (G).

**A6. The trails T_i, i in I.** If a_i = 1 take the arc s_i t_i in M1. Let I2 = {i in I: 2 <= a_i <= 6}, I7 = {i in I: a_i >= 7}.

*Segments.* Read C as a sequence C(0),C(1),...,C(|C|). Handle i in I7 in any order, keeping a position e (initially 0). Call a vertex full if it has already been chosen at least kappa n times as an x or y. Let e' >= e be least such that x_i := C(e') and y_i := C(e'+a_i-6) are not full. Take the segment C[e', e'+a_i-6], and set e := e'+a_i-6. At most 2m/(kappa n) = 1/kappa vertices are ever full. C visits each vertex at most m+1 times. The skipped values e' are distinct over the whole process, and so are the values e'+a_i-6 for skipped e' (for each i they lie below the new e, which is a lower bound for all later such values). So in total at most 2(m+1)/kappa = O(n) positions are skipped.

*C is long enough.* We need sum_{I7}(a_i-6) + O(n) <= |C|. Here |C| >= n(n-1)/2 - |U0| - m - 0.51pn^2 - 2n^{1.65}, sum_I a_i = n(n-1)/2 - sum_B a_j, and |U0| = sum_B b_j <= 0.64nJ <= 0.65 sum_B a_j. So |C| - sum_I a_i >= 0.35 sum_B a_j - 0.51pn^2 - O(n^{1.65}) >= 0.035 eta n^2 - 0.0051 eta n^2 - O(n^{1.65}), which exceeds any O(n).

*Connectors.* In R choose arc-disjoint trails: from s_i to x_i and from y_i to t_i of length 3 (i in I7), and from s_i to t_i of length a_i (i in I2). Each vertex is an end of at most kappa n + 3 requests. There are at most 2m = n requests and at most 5n internal visits. Allow each vertex at most kappa n internal visits, so at most 5/kappa vertices are saturated, and each vertex has at most 4 kappa n used R-arcs at any time. A trail x -> w_1 -> ... -> w_{l-1} -> y is built greedily: for w_1,...,w_{l-2} take any unused R-arc to an unsaturated vertex different from y (R-out-degrees are >= 0.05p^2 n = 50 kappa n), then finish with a 2-path w_{l-2} -> w_{l-1} -> y from (R1), of which at most 8 kappa n + 5/kappa are blocked. Lengths l >= 3 allow x = y (then w_1 != y). Length 2 occurs only for (s_i,t_i), which are distinct.

For i in I7 let T_i be connector + segment + connector: a trail from s_i to t_i with 3 + (a_i-6) + 3 = a_i arcs. All T_i (i in I) and U0 are pairwise arc-disjoint.

**A7. The leftover.** Let L = T - U0 - union_{i in I} T_i. Every vertex is the start (or the end) of exactly one of the m trails T_i (i in I), T_j (j in B), matching its excess in T. So L is balanced, and |L| = sum_{j in B}(a_j - b_j).

L satisfies Lemma 3. Indeed L is the disjoint union of the unused part of R, of Y, and of the unused stretches of C. For y in Z consider d+(y,H) - d-(Z,y):
 * unused part of R: >= 0.05pn - 4 kappa n by (R3);
 * Y: >= -3n^{0.7};
 * unused stretches of C: by (G) each internal visit to y that enters from Z leaves to H, so the contribution is at least -(number of stretch ends at y) >= -(kappa n + 4), since stretch ends are among the x_i, y_i, C(0), C(|C|).
The sum is positive as kappa = p^2/1000. For h != h' in H, (R1) leaves at least 50 kappa n - 8 kappa n > 0 unused 2-paths h -> w -> h' with w in H.
So L is one closed trail X of length |L| with (G). Index it cyclically with X(0) in H.

**A8. Finish.** Rename B = {1,...,J}, c_j = a_j - b_j >= (1-eta)n - 0.64n >= 0.3n, so |X| = c_1+...+c_J. Put q_0 = q_J = 1000. For 1 <= j < J choose q_j in {1000,1001,1002} such that X(P_j) is in H, where P_j = c_1+...+c_j + q_j - q_0. This is possible by (G). Put P_0 = 0, P_J = |X|. Then 0 = P_0 < P_1 < ... < P_J, P_j - P_{j-1} = c_j + q_j - q_{j-1}, and every h_j^\* := X(P_j) lies in H, with h_0^\* = h_J^\*. By (F) order each T_j so that T_j(q_j) = h_j^\*. Reading T_0 = T_J, define for j = 1..J

W_j = T_{j-1}[0, q_{j-1}] + X[P_{j-1}, P_j] + T_j[q_j, b_j].

These are trails, they partition U0 ∪ L (each T_j is cut once, X is cut at the P_j; for J = 1 this is T_1 with X inserted), and |W_j| = q_{j-1} + c_j + q_j - q_{j-1} + b_j - q_j = a_j. Together with the T_i, i in I, they decompose T into trails of lengths a_1,...,a_m. ∎ (Theorem 2)

---
## Part B. Random near-regular tournaments satisfy (Q)

**B1. Bijection.** Let n = 2m, N = n+1. Adding a vertex 0 with 0 -> V+ and V- -> 0 is a bijection from labelled near-regular tournaments T on [n] to labelled regular tournaments R on {0,...,n}; the inverse deletes 0. So the number NR(n) of the former equals RT(N). Also Aut(T) = {sigma in Aut(R): sigma(0) = 0}, since automorphisms preserve V+ and V-.

**B2. Balancing lemma.** For a score vector s on a labelled vertex set let N(s) be the number of tournaments with scores s. If s_i >= s_j + 2 then N(s) <= N(s - e_i + e_j).
*Proof.* Fix all arcs not meeting {i,j}, and for each other w the number of arcs from {i,j} to w. The items still undecided are the w beaten by exactly one of i, j, and the arc ij: t items, each giving one win to i or to j. If i needs x of them then s_i - s_j = 2x - t >= 2, and the numbers of completions are C(t,x) for s and C(t,x-1) for s - e_i + e_j. As x-1 >= t/2, C(t,x) <= C(t,x-1). ∎
For an odd number N' of vertices the mean score is an integer, so a non-regular s has max >= min + 2; repeating the move ends at the regular vector. Hence N(s) <= RT(N').

**B3. Rows of few vertices.** From McKay's formula there is C0 with RT(N) >= 2^{2N-3} RT(N-2)/(C0 N) for all odd N >= 3. Let S be a set of 2r vertices and e_S the number of pairs meeting S. For a uniform random regular R on N vertices and any fixed orientation O of these pairs,
P(R agrees with O) <= RT(N-2r)/RT(N) <= (C0 N)^r 2^{-e_S}.
(The first step is B2 applied to the remaining N-2r vertices. The second telescopes, as the exponents 2N'-3 sum to e_S.) So any event determined by the pairs meeting S has probability at most (C0 N)^r times its probability in the uniform random tournament.

**B4.** Take S of size 4 containing 0 and x,y (or x,x'). In a uniform random tournament the counts in (Q1), (Q2) are binomial, up to O(1), with means about n/4, n/4, 3n/8 (V- is N-(0), V+ is N+(0)), so each inequality fails with probability e^{-Omega(n)}. By B3 and a union bound over O(n^2) choices, R fails to give (Q) with probability at most e^{-c_1 n}. With Theorem 2: **the proportion of non-UD labelled near-regular tournaments on [n] is at most e^{-c_1 n}** for large n.

**B5. Automorphisms.** *Claim:* sum_T (|Aut T| - 1) <= e^{-c_2 n} NR(n), over labelled near-regular T on [n].
By B1 the sum is at most sum over sigma != 1 fixing 0 of #{R regular : sigma in Aut R}. A tournament automorphism cannot contain a 2-cycle, since that would reverse the arc between those vertices. Every permutation of even order has a nonidentity power of order two, so sigma has odd order. Let sigma move k points, k >= 3.
 * k < N/5. From each nontrivial cycle of length l >= 3 take floor(l/2) >= l/3 disjoint pairs (x, sigma x); in total r pairs, k/3 <= r <= k/2, with union S, |S| = 2r. If sigma in Aut R then for each of the >= N-k fixed points w and each pair, the orientation of {sigma x, w} is determined by that of {x,w}. So at most 2^{e_S - r(N-k)} orientations of the pairs meeting S are possible, and P(sigma in Aut R) <= (C0 N)^r 2^{-r(N-k)} by B3. Summing over at most N^k permutations for each k gives at most sum_{k>=3} (N (C0 N)^{1/2} 2^{-4N/15})^k = e^{-Omega(n)}.
 * k >= N/5. At least k(N-1)/2 >= N(N-1)/10 pairs are not fixed by sigma, and they lie in orbits of size >= 3 (odd order: a pair fixed setwise is fixed pointwise, and orbits have odd size). So sigma has at most C(N,2) - N(N-1)/15 orbits on pairs, and at most 2 to this power tournaments are sigma-invariant. Multiply by N! and compare with RT(N) >= 2^{C(N,2) - N log2 N} (McKay): the total is 2^{-Omega(n^2)} RT(N). ∎

**B6. Upper bound in Theorem 1.** The number of isomorphism classes in an isomorphism-closed family 𝒜 of labelled tournaments on [n] is (1/n!) sum_{T in 𝒜} |Aut T|. So 1 - rho(n) <= [#non-UD + sum_T(|Aut T|-1)]/NR(n) <= e^{-c_1 n} + e^{-c_2 n}. In particular rho(2k) -> 1.

**B7. Lower bound in Theorem 1.** By the source's proof of its Theorem 1.6 (n >= 16): fix V+, V-, A ⊂ V+ with |A| = 5, B ⊂ V- with |B| = 3, a regular tournament on A, all arcs A -> B, V- \ B -> A, A -> V+ \ A. Every tournament on the other N' = n-5 vertices with score vector s, having entries n/2-6 (V- \ B), n/2-1 (B), n/2 (V+ \ A), completes this to a near-regular non-UD tournament. The regular score on N' vertices is n/2-3, so the deviations are -3, 2, 3.

*Claim:* N(s) >= c_3 RT(N'). Go from s to the regular vector by moves s' = s - e_i + e_j with s_i maximum, s_j minimum. At most 3N'/2 moves are needed, and always 2 <= d := s_i - s_j <= 6. In the notation of B2, on each fibre with t items the ratio of completions for s to those for s' is C(t,x)/C(t,x-1) = (t-d+2)/(t+d) >= 1 - 12/t. The number of tournaments with scores s' and t < N'/10 is at most 2·2^{N'} 2^{h(1/10)N'} RT(N'-2) <= 2^{(1+0.47)N' + 1} C0 N' 2^{3-2N'} RT(N') <= 2^{-N'/2} RT(N') for large n (h is binary entropy). So N(s) >= (1 - 120/N')(N(s') - 2^{-N'/2} RT(N')). Starting from RT(N') and going backwards through at most 3N'/2 moves gives N(s) >= (1-120/N')^{3N'/2} RT(N') - 2N' 2^{-N'/2} RT(N') >= c_3 RT(N').

By B2, RT(n+1) <= 2^{6n-15} RT(n-5) (orient the pairs meeting 6 vertices). So at least c_3 2^{-6n} NR(n) labelled near-regular tournaments are not UD. These give at least c_3 2^{-6n} NR(n)/n! classes, while by B5 there are at most 2 NR(n)/n! classes in all. So 1 - rho(n) >= e^{-Cn}. ∎ (Theorem 1)
