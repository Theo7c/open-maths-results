# {H, K_n - e}-free graphs: near optimal colourable exactly when H is a linear forest without P_9 (n >= 4)

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Theorem 6, and Corollary 7 for forests H, are [Lean-verified](lean/README.md), with some steps done differently; Corollary 7 for H with a cycle is not. Not peer reviewed. Novelty and priority are not established. Self-contained except for CITED: Gyárfás's theorem (Section 5) and, in the Corollary, Erdős's theorem on graphs of large girth and chromatic number, and Theorem 1 of [counterexamples-p9.md](counterexamples-p9.md).

mP_8 is the disjoint union of m paths on 8 vertices, with no edges between them.

**Theorem 6.** For all n >= 4 and m >= 1 there is a constant c(n,m) such that chi(G) <= max{c(n,m), omega(G)} for every finite {mP_8, K_n - e}-free graph G.

**Corollary 7.** Let n >= 4 and let H be any graph. The family of {H, K_n - e}-free graphs is near optimal colourable if and only if H is a linear forest all of whose components have at most 8 vertices.

*Proof of Corollary 7 from Theorem 6.* If H is such a forest with m components, it is an induced subgraph of mP_8, so H-free graphs are mP_8-free. Conversely:
 - *H contains a cycle.* For given c let G have girth more than max{|H|, 3} and chi(G) > max{c, 2} (Erdős, CITED). G contains neither H nor a triangle, so it is {H, K_n - e}-free, and omega(G) <= 2.
 - *H is a forest with a vertex of degree >= 3.* Then H contains an induced claw. For d >= 3 let D be K_{d,d} with one edge replaced by a path of length 2. D has 2d+1 vertices, maximum degree d, no triangle and d²+1 edges. A matching has at most d edges, so the line graph L(D) has chi >= d+1 and omega = d. Line graphs are claw-free. L(D) is diamond-free: cliques of size >= 3 in L(D) are sets of edges at one vertex v of D, as D has no triangle; an edge xy of D not at v that meets two edges at v would give a triangle vxy. So L(D) is {H, K_n - e}-free with chi > omega = d, d arbitrary. (That a claw in H rules out near optimal colourability is due to Ju and Huang, with these same graphs L(D): Discrete Appl. Math. 367 (2025) 1–7, Theorem 3(4).)
 - *H is a linear forest with a component on >= 9 vertices.* Then H contains an induced P_9; use the graphs G_q of [counterexamples-p9.md](counterexamples-p9.md), Theorem 1. ∎

## 0. Conventions

n >= 4, r = n-3 >= 1, m >= 1, G is a finite {mP_8, K_n - e}-free graph with vertex set V. Put N = 9m-1. mP_8 is an induced subgraph of P_N, so **G is P_N-free**. A **line** is a maximal clique.

 - (F1) A vertex outside a line L has at most r neighbours in L. So a vertex with more than r neighbours in L is in L.
 - (F2) Two distinct lines share at most r vertices.
 - (F3) There are no n-1 nonempty disjoint sets that are pairwise completely adjacent and of which one contains two nonadjacent vertices.

Let X ⊆ V and let 𝓛 be a nonempty family of lines with |L ∩ X| >= c for all L ∈ 𝓛 (a **c-family**). The members of 𝓛 are **big**, B = ∪_{L∈𝓛} (L ∩ X). An **(h, c0)-pick** is a big line L, a set S of at most h lines different from L, and F ⊆ (L ∩ X) \ ∪S with |F| > |L ∩ X| - c0 and N(F) ∩ B ⊆ L ∪ ∪S.

**Lemma B.** *There are h, c0, C depending only on n, m such that for all G, X as above and c >= C, every c-family has an (h, c0)-pick.*

"Large" means larger than a suitable function of n, m and the constants fixed before. 

**Order of constants.** Let ρ(x) be a number such that every graph on ρ(x) vertices without a clique on n-1 vertices has x vertices that are pairwise not adjacent. Each constant is large in terms of n, m and all earlier ones:
 1. m2, then m1, then m0 (Section 3);
 2. f0 := ρ(ρ(2m-1)), the number of fans; then q1, the number of lines in a fan (Case A);
 3. p0 := ρ(ρ(2ρ(2m-1)-1)), the number of lines i_f; then p1, the size of the sets Y_f (Case B);
 4. k0, the number of further contacts used for one line (both cases);
 5. D0, then d = 2D0, then M, the number of contacts of a line;
 6. h >= max{M, 4·m2}; delta (Section 1; it depends only on n, m), μ; c0, such that c0 - hr - μ is also large; C >= c0.

Within 2. and 3. we often pass to subsets. The number of lines or fans is only reduced by the use of ρ or by a choice between two kinds, as counted above; then f0 and p0 are fixed numbers, and all other subsets are taken of sets whose size is large in terms of f0 or p0 (and, for sets indexed by k or w, in terms of q1, p1 as well).

**Free ends.** If v ∈ L ∩ X, L big, and boundedly many vertices p_i outside L are given, there is v' ∈ L ∩ X, v' ≠ v, adjacent to none of the p_i. A vertex different from v and not adjacent to v is outside L.

**Checking paths.** For a displayed family of m paths we check that two vertices are adjacent exactly if they are consecutive on one of the paths ("not adjacent" allows equality). This suffices: two equal vertices would have the same neighbours among the displayed vertices, but no two vertices of mP_8 have the same neighbours. Where free ends are used, we first apply this to the vertices without the free ends (they form an induced mP_6, which also has no two vertices with the same neighbours); so these are distinct before the free ends are chosen.

**Thinning.** We pass from boundedly many large indexed sets of vertices to large subsets.
 - (Th1) If every vertex of A has at most r neighbours in A', and A, A' are large, there are large subsets without edges between them. Any large A, A' have large subsets that are completely adjacent or without edges between them.
 - (Th2) If a digraph without loops on the union of boundedly many large sets has bounded outdegrees, there are large subsets of these sets whose union has no arc inside. (Take a random subset of fixed size of each.)
 - (Th3) Ramsey's theorem.

"a is adjacent to all or none of a large set" can always be reached by passing to half of the set; for boundedly many a also for all of them together.

**From now on suppose that 𝓛 is a c-family without an (h,c0)-pick.** Then **|𝓛| > h**: otherwise take L ∈ 𝓛, S = 𝓛 \ {L}, F = (L ∩ X) \ ∪S. A vertex of X is of **type I** if it lies in at least two big lines.

## 1. Big lines sharing many vertices

Let K = Nr+1, delta_r = 1, delta_p = delta_{p+1} + K + r + 1 for p = r-1,...,0; delta = delta_0. Let P be a clique (maybe empty). A nonempty 𝓡 ⊆ 𝓛 is **closed over P** if P ⊆ R for all R ∈ 𝓡, and each R ∈ 𝓡 contains at least delta_{|P|} vertices of X \ P that lie in another member of 𝓡.

**Lemma 1.** *No family is closed over a clique P with |P| <= r.*

*Proof.* Induction on r - |P|. If |P| = r, two different members of 𝓡 would share P and a further vertex, against (F2). Let |P| = p < r, let 𝓡 be closed over P, and assume the lemma for cliques of size p+1. A *point of R* is a vertex of (R ∩ X) \ P that lies in another member of 𝓡. We construct points a_1,...,a_N and R_2,...,R_{N+1} ∈ 𝓡 such that for each j: a_1...a_j is an induced path, a_j ∈ R_{j+1}, and a_{j-1} ∉ R_{j+1} if j >= 2. This gives an induced P_N, a contradiction.

Start with any R_2 ∈ 𝓡 and a point a_1 of R_2. Let a_1,...,a_j and R_{j+1} be given, j < N; write a = a_j, and b = a_{j-1} if j >= 2. Call R ∈ 𝓡 with a ∈ R **trapped** if fewer than K points a' ≠ a of R lie in some R' ∈ 𝓡 with a ∉ R'. Let 𝓦 be the smallest subset of 𝓡 such that R_{j+1} ∈ 𝓦, and if R ∈ 𝓦, a' ≠ a is a point of R, R' ∈ 𝓡, R' ≠ R, a, a' ∈ R' and b ∉ R', then R' ∈ 𝓦. So a ∈ R and b ∉ R for all R ∈ 𝓦.

*Some R ∈ 𝓦 is not trapped.* Otherwise let R ∈ 𝓦. It has at least delta_p - 1 points a' ≠ a. All but fewer than K of them lie only in members of 𝓡 containing a, and in at least one such R' ≠ R. If b ∈ R' then a' is a neighbour of b (a' ≠ b as b ∉ R); there are at most r such a' in R. So at least delta_p - 1 - K - r = delta_{p+1} points a' ∉ P ∪ {a} of R lie in another member of 𝓦. So 𝓦 is closed over the clique P ∪ {a}, a contradiction.

Take R ∈ 𝓦 not trapped. a_1,...,a_{j-1} are outside R: b by the choice of 𝓦, and a_i, i <= j-2, as it is different from a and not adjacent to it. They have together fewer than Nr < K neighbours in R, so there is a point a' ≠ a of R adjacent to none of them, lying in some R' ∈ 𝓡 with a ∉ R'. Put a_{j+1} = a', R_{j+2} = R'. ∎

**Lemma 2.** *Let μ >= 4delta + 4r²·delta. At most half of the big lines contain μ or more vertices of type I.*

*Proof.* Let 𝓡 be the set of big lines with at least μ vertices of type I and suppose |𝓡| > |𝓛|/2. By Lemma 1 (P = ∅) every nonempty subfamily of 𝓡 has a member with fewer than delta vertices of X in other members of the subfamily. So we can order 𝓡 as R_1, R_2, ... such that R_j has fewer than delta vertices of X in later members. For a ∈ X let g(a) be the number of members of 𝓡 containing a. Then Σ_{g(a)>=1} (g(a)-1) < delta|𝓡|, so Σ_{g(a)>=2} g(a) < 2delta|𝓡|. So at least half of the R ∈ 𝓡 have at most 4delta vertices a with g(a) >= 2. Each of these has at least μ - 4delta vertices a of type I with g(a) = 1; choose a big line T_a ∋ a, T_a ≠ R; then T_a ∈ 𝓛 \ 𝓡. A line T is T_a for at most r of the a ∈ R. So the bipartite graph between 𝓡 and 𝓛 \ 𝓡, in which R is joined to these T_a, has at least (|𝓡|/2)(μ-4delta)/r >= 2r·delta|𝓡| edges and fewer than 2|𝓡| vertices. So it has a nonempty subgraph of minimum degree at least r·delta >= delta. Let 𝓡' be the set of lines that are its vertices. Each R in it is joined to at least delta different T_a, for different a. Each T in it is joined to at least delta different R, and the common vertices a used are different as g(a) = 1. So 𝓡' is closed over ∅, against Lemma 1. ∎

Let 𝓛_E be the set of big lines with fewer than μ vertices of type I; |𝓛_E| >= |𝓛|/2.

## 2. Contacts

**Lemma 3.** *Each L ∈ 𝓛_E has M pairs (y_k, v_k), y_k ∈ L ∩ X not of type I, v_k ∈ B \ L, such that the y_k are distinct, y_k ~ v_l if and only if k = l, and the v_k are distinct and pairwise not adjacent.*

*Proof.* Let S be a set of at most h lines ≠ L. As there is no pick, at least c0 - hr - μ vertices y ∈ (L ∩ X) \ ∪S that are not of type I have a neighbour u(y) ∈ B \ (L ∪ ∪S). Draw an arc y → y' if y ≠ y' and u(y) ~ y' (no loops); outdegrees are at most r, as u(y) ∉ L. If there is no arc between y and y', then u(y) ≠ u(y'), since u(y) ~ y. By (Th2), (Th3) we get either M vertices y with u(y) distinct, pairwise not adjacent, and u(y) not adjacent to the other y' — then we are done — or a large set of y for which the same holds except that the u(y) are pairwise adjacent; then these lie in a line Ω ≠ L, and Ω ∉ S.

Start with S = ∅ and add Ω to S as long as the second case occurs. If it occurs M times (M <= h), we have distinct lines Ω_1,...,Ω_M ≠ L and for each j a large set of pairs (y,u), u ∈ Ω_j \ L. Leave out the pairs with y ∈ Ω_i for some i or u ∈ Ω_i for some i ≠ j; this is a bounded number (F2). Choose one pair (y_j,u_j) for j = 1,...,M in turn, such that u_j is not equal or adjacent to an earlier u_i (u_i ∉ Ω_j), u_j is not adjacent to an earlier y_i (y_i ∉ Ω_j), y_j is not equal to an earlier y_i and not adjacent to an earlier u_i (u_i ∉ L). Each condition excludes boundedly many pairs. ∎

Fix for each L ∈ 𝓛_E a set C_L of M such pairs, the **contacts** of L. As y_k is not of type I, *L is the only big line containing y_k.* For each v ∈ B fix a big line T(v) ∋ v.

**(Bl)** *Let R_1,...,R_q ∈ 𝓛_E be distinct, q bounded, and let C'_j ⊆ C_{R_j} be large sets of contacts (y_jk, v_jk).*
 *(i) Passing to large subsets we may assume: v_jk ∉ R_{j'} for all j'; v_jk ~ y_{j'k'} only for (j,k) = (j',k'); y_jk ~ y_{j'k'} only for j = j'; the v_jk are distinct; and for j ≠ j' the sets {v_jk}_k and {v_j'k}_k are completely adjacent or without edges between them.*
 *(ii) There are no n-1 indices j such that the first case holds between any two of them. So, passing also to a subset of the indices j, still large if q was, we may assume that all v_jk are pairwise not adjacent. If the indices j are arranged in groups, many groups with many indices each, we can do this so that many groups with many indices each remain.*

*Proof.* (i) y_jk ∉ R_{j'}, and at most one k has v_jk ∈ R_{j'}, as the v_jk (k varies) are pairwise not adjacent. So (Th1) gives the statements on y–y and v–y pairs. A v_jk equals at most one v_{j'k'}, so we can make them distinct. The last statement is (Th1). (ii) The first part is (F3), and Ramsey's theorem gives the second. For groups: by Ramsey's theorem in each group, no two indices of a group are in the first case; by (Th1) (for the graph of first cases on the indices) and Ramsey's theorem for the groups, any two groups are related in the same way: all pairs in the first case, or none. If all, one index from each of n-1 groups gives a contradiction. ∎

## 3. Hubs

Let R, i ∈ 𝓛_E, R ≠ i. A vertex a ∈ R ∩ X is a **hub via i** if a ∉ i and there are m0 contacts (b_s, ζ_s) ∈ C_i with ζ_s ~ a and ζ_s ∉ R. Call R ∈ 𝓛_E **bad** if there are distinct a_1,...,a_{m1} ∈ R and distinct i_1,...,i_{m1} such that a_p is a hub via i_p.

**Lemma 4.** *There are fewer than m2 bad lines.* (m2 is a constant depending on n, m.)

*Proof.* Let R_1,...,R_{m2} be distinct bad lines, with a^e_p, i^e_p for R_e, 1 <= p <= m1, and contacts (b^{ep}_s, ζ^{ep}_s), 1 <= s <= m0. An index α = (e,p) is a **leg** of e. We pass to large subsets of the legs of each e and of the indices s; first we may assume that all lines i_α are distinct and different from all R_f (choose legs in turn). By (F2) we may assume a^e_p ∉ R_f for f ≠ e. We may assume:
 - ζ^α_s ∉ R_f for all f (for f = e by definition; for f ≠ e at most one s is lost);
 - a_α is not adjacent to a_β if α, β are legs of different e (Th1);
 - a_β ∉ i_α for all α, β (the line i_α ≠ R_f contains at most r of the a^f_q; (Th2));
 - a_β is not adjacent to ζ^α_s for β ≠ α, all s (we may assume a_β is adjacent to all or none of the ζ^α_s; if to all, then to ζ^α_1, which has at most r neighbours in each R_f; (Th2));
 - a_β is not adjacent to b^α_s for all α, β, s (a_β ∉ i_α has at most r neighbours in i_α);
 - the statements of (Bl) for the lines i_α, grouped by e. So at least m of the e remain, each with at least two legs, and all ζ^α_s are pairwise not adjacent.

Rename the e as 1,...,m, take two legs α, α' of each e and one contact (b_α,ζ_α) for each leg. So the only adjacent pairs among all a_α, ζ_α, b_α are ζ_α b_α, a_α ζ_α and a_α a_α' (legs of the same e). Now go through the 2m legs and choose for each a free end b0_α ∈ i_α at b_α, not adjacent to any other of the vertices chosen so far. This is possible: the other vertices are outside i_α, namely the ζ's by (Bl)(i) (ζ_α ∉ i_α by definition of a contact), the a's by the above, the other b's as they are in only one big line, and an earlier free end as it is not adjacent to b_α and different from it. Then

 b0_α b_α ζ_α a_α a_α' ζ_α' b_α' b0_α'  (e = 1,...,m)

is an induced mP_8, a contradiction. ∎

Let 𝓛_G be the set of lines in 𝓛_E that are not bad. As |𝓛| > h >= 4·m2, |𝓛_G| >= |𝓛|/4. By König's theorem, for each R ∈ 𝓛_G there are H_R ⊆ R and Y_R ⊆ 𝓛_E \ {R} with |H_R| + |Y_R| < m1 such that every a ∈ (R ∩ X) \ H_R is a hub only via members of Y_R. The digraph on 𝓛_G with arcs R → i, i ∈ Y_R ∩ 𝓛_G, has outdegrees less than m1, so 𝓛_G is a union of at most 2m1 sets without arcs inside. Let 𝒮 be the largest of them; |𝒮| >= |𝓛|/(8m1). For R ∈ 𝒮 let C*_R be the set of contacts (y,v) ∈ C_R with y ∉ H_R; |C*_R| >= M - m1 >= M/2. A **contact point** of R is a y with (y,v) ∈ C*_R. So

 **(H')** *Let R ≠ i be in 𝒮 and y a contact point of R. Then y is adjacent to at most m0 of the vertices ζ with (b,ζ) ∈ C_i.*

(y ∉ i as R is the only big line containing y. At most one of these ζ is in R; if m0 others were adjacent to y, y would be a hub via i.)

## 4. Counting

Let E be the number of all pairs (R, (y,v)), R ∈ 𝒮, (y,v) ∈ C*_R. E >= (M/2)|𝒮| >= M|𝓛|/(16m1). Call v **popular** if it is in the contacts C*_R of at least d different R ∈ 𝒮. (A v is in at most one contact of R.)

### Case A: at least E/2 of the pairs have v not popular

Let Δ be the bipartite graph between 𝒮 and a copy of 𝓛, in which R is joined to T(v) for each contact (y,v) ∈ C*_R with v not popular. For given R different v give different T(v), since they are not adjacent. So each edge ε = RT belongs to one contact (y_ε,v_ε) of R, with v_ε ∈ T, and Δ has at least M|𝓛|/(32m1) edges.

A **fan** consists of T ∈ 𝓛 and q1 different lines R_j ∈ 𝒮 (1 <= j <= q1) joined to T in Δ, with their contacts (y_j,v_j), such that the v_j are distinct and the y_j are pairwise not adjacent (**open** fan) or pairwise adjacent (**closed** fan; then we fix a line Υ containing all y_j). The y_j are distinct, as y_j lies in no big line but R_j. If a fan is closed, Υ is none of the lines in 𝒮: else each y_j would be in the big line Υ, so R_j = Υ for all j.

*There are f0 fans with distinct T, and such that the lines Υ of the closed ones are distinct.* Suppose we have found fewer than f0 of them. Delete from Δ all edges at their T's, and all edges ε with y_ε in one of their Υ's. An R ∈ 𝒮 loses at most f0(1+r) edges: at most one for each T; and distinct edges at R have distinct y_ε ∈ R, of which at most r are in Υ ≠ R. As M >= 64·m1·f0(1+r) and |𝒮| <= |𝓛|, at least M|𝓛|/(64m1) edges remain, and some T has at least M/(64m1) of them. No v is in more than d of these, as the v's are not popular; so there are at least M/(64·m1·d) edges at T with distinct v's. M was chosen after d and q1, so by Ramsey's theorem we find q1 of them that form a fan. If it is closed, its Υ is none of the earlier ones, since it contains vertices y_ε outside these.

Write the data of the fans as T_a, R_aj, y_aj, v_aj, Υ_a (1 <= a <= f0, 1 <= j <= q1).

*Step 1: subsets of the j.* All f0 fans are kept; for each a we pass to a subset of the q1 indices j, which stays large as q1 was chosen after f0. We may assume:
 - *all lines R_aj (all a, j) are distinct, and none is a T_b.* (Go through the fans in turn. If we want q' lines from each, at most f0·q' lines of an earlier fan and f0 lines T_b have to be avoided, and the q1 lines of one fan are distinct. So q1 >= f0(q'+1) + q' suffices.) So y_aj ∉ T_b for all a, b, and all y_aj are distinct;
 - v_aj ∉ T_b for a ≠ b (T_a ∩ T_b contains at most r of the v_aj);
 - v_aj ∉ R_bj' for all (a,j), (b,j') (for (b,j') = (a,j) by definition of a contact; otherwise, T_a ≠ R_bj' contains at most r of the v_aj; (Th2));
 - v_aj is not adjacent to v_bj' for a ≠ b (v_aj ∉ T_b; (Th1));
 - v_aj is not adjacent to y_bj' for (b,j') ≠ (a,j) (y_bj' ∉ T_a has at most r neighbours among the v_aj; (Th2));
 - for a ≠ b the sets {y_aj}_j, {y_bj}_j are completely adjacent or there are no edges between them (Th1).

*Step 2: a subset of the a.* Suppose {y_aj}_j and {y_bj}_j are completely adjacent, a ≠ b. *Then a and b are both open.* Otherwise let a be closed, say. Each y_bj' has more than r neighbours in Υ_a, so is in Υ_a. So the y_bj' are pairwise adjacent, b is closed, and Υ_a, Υ_b share more than r vertices, so Υ_a = Υ_b, a contradiction. So by (F3) there are no n-1 fans any two of which are completely adjacent in this sense. As f0 = ρ(ρ(2m-1)), there are ρ(2m-1) fans such that y_aj is not adjacent to y_bj' for a ≠ b. We keep these fans.

*Step 3: further contacts.* For each (a,j) (now j runs through a set whose size is large in terms of f0, and at most q1) let (y_ajk, v_ajk), k = 1,...,k0, be contacts in C*_{R_aj} other than (y_aj,v_aj). k0 is large in terms of f0·q1, so (Bl)(i) applies to the at most f0·q1 lines R_aj, which are distinct. We may also assume, for all (a,j), (b,j') and all k, by passing to subsets of the k:
  - v_ajk is not adjacent to y_aj or v_aj, and y_ajk is not adjacent to v_aj (Lemma 3);
  - y_ajk is not adjacent to y_bj' or v_bj' if (b,j') ≠ (a,j) (these are outside R_aj, by Step 1 and as y_bj' is only in the big line R_bj');
  - v_ajk is not adjacent to y_bj' if (b,j') ≠ (a,j): y_bj' is a contact point of R_bj' ≠ R_aj, so by (H') at most m0 of the k are lost;
  - v_ajk ∉ T_b for all b (the v_ajk are pairwise not adjacent, so at most one k is lost for each b);
  - v_bj' is adjacent to all v_ajk (k varies) or to none.

 *Then we pass to subsets of the j.* If v_bj' is adjacent to all v_ajk, then to the first of them, which is outside T_b and so has at most r neighbours in T_b. So for given (a,j) this happens for at most r·f0 pairs (b,j') (not for (b,j') = (a,j)), and by (Th2) we may assume that it does not happen: **v_ajk is not adjacent to v_bj' for all (a,j), (b,j').** Finally we apply (Bl)(ii), with the fans as groups: first in each fan we get a large set of j, then we have for any two fans the same case for all pairs, and by (F3) there are no n-1 fans in the first case. We have ρ(2m-1) fans, so 2m-1 of them remain, and then all v_ajk are pairwise not adjacent. Of these, m are of the same kind, open or closed.

Take these m fans, renamed a = 1,...,m, two j in each, renamed 1, 2, and k = 1. For each a use the following path.

 *Open:* v_a11 y_a11 y_a1 v_a1 v_a2 y_a2 y_a21 v_a21.

 *Closed:* v'_a v_a11 y_a11 y_a1 y_a2 y_a21 v_a21 v''_a with free ends v'_a ∈ T(v_a11) and v''_a ∈ T(v_a21), chosen in turn, not adjacent to any other of the vertices chosen so far. This is possible: y_a11 ∉ T(v_a11), since y_a11 is only in the big line R_a1, which does not contain v_a11; the same for y_a21. All other vertices, also earlier free ends, are not adjacent to v_a11 (v_a21) and different from it.

 The only adjacent pairs among all these vertices are the consecutive ones: y_ajk, y_aj ∈ R_aj; v_a1, v_a2 ∈ T_a; y_a1 ~ y_a2 in the closed case only; contacts. So we have an induced mP_8, a contradiction.

### Case B: at least E/2 of the pairs have v popular

Let Γ be the bipartite graph between 𝒮 and the set V' of popular vertices, R ~ v if v is in a contact in C*_R. It has e >= E/2 edges; |𝒮| <= 2E/M <= 4e/M and |V'| <= e/d. With d = 2D0 and M >= 8D0, |𝒮| + |V'| <= e/D0. So Γ has a nonempty subgraph Γ' of minimum degree at least D0. 

A vertex of V' in Γ' has D0 neighbours; so we can take p0 distinct lines i_1,...,i_{p0} ∈ 𝒮 in Γ'. For each f let Y_f be a set of D0 vertices y with (y,z_y) ∈ C*_{i_f}, z_y ∈ Γ'. Let Y = ∪_f Y_f. By (Bl), grouped by f with one line in each group, we may assume (ρ(2ρ(2m-1)-1) of the f remain, and Y_f is still large in terms of p0 and p1): the y ∈ Y are distinct, adjacent only if they belong to the same f, and z_y ∉ i_f for all f, the z_y are distinct and pairwise not adjacent, z_y ~ y' only for y = y'.

For each y ∈ Y there are at least D0 - p0 lines R in Γ', different from all i_f, joined to z_y; let W_y be the set of the corresponding contact points: w ∈ R, (w, z_y) ∈ C*_R. So z_y ∉ R. As w lies in no other big line, different R give different w; we write R = R(w). So w ∉ i_f, and y ∉ R(w), for all w, f and y ∈ Y.

First we replace each Y_f by a subset of exactly p1 elements. p1 is large in terms of p0 and m0; and D0 was chosen after p0, p1, k0, so all |W_y| >= D0 - p0 are large in terms of |Y| <= p0·p1 and k0. We pass to large subsets of Y_f and of W_y such that:

 (1) *w is not adjacent to y' for w ∈ W_y, y' ∈ Y, y' ≠ y.* We may assume that y' is adjacent to all or to no w ∈ W_y; if to all, then to a fixed w, which is outside i_f and has at most r neighbours in each i_f; use (Th2).

 (2) *w is not adjacent to z_{y'} for w ∈ W_y, y' ∈ Y, y' ≠ y.* The same, as a fixed w is a contact point of R(w) ∈ 𝒮 and is adjacent to at most m0 of the z_{y'}, y' ∈ Y_f, by (H').

 (3) *No w ∈ W_y is adjacent to a w' ∈ W_{y'}, y ≠ y'.* We may assume that W_y and W_{y'} are completely adjacent or without edges between them, and that each W_y is stable or a clique. Suppose W_y, W_{y'} are completely adjacent and W_y is a clique. Let w' ∈ W_{y'}; W_y ∪ {w'} is in a line, z_y has more than r neighbours in it, so is in it by (F1), and z_y ~ w' or z_y = w'. The first is against (2); the second is impossible as w' ~ z_{y'}, but z_y is not adjacent to z_{y'}. So W_y and W_{y'} are stable. The sets W_y are nonempty and pairwise disjoint: a common element of W_y and W_{y'} would be adjacent to z_{y'}, against (2). By (F3) this does not happen for all pairs among n-1 of the y. By Ramsey's theorem in each Y_f, and then for the indices f as in (Bl)(ii), we can pass to 2ρ(2m-1)-1 of the f and large subsets of the Y_f such that it does not happen at all.

 (4) *For each f, either y is adjacent to no w ∈ W_y, for all y ∈ Y_f, or y is adjacent to all w ∈ W_y, for all y ∈ Y_f.* 

So ρ(2m-1) >= m of the f are all in the first case (B1) or all in the second (B2). We keep these f.

*B1.* For each of m of the f take two y, y' ∈ Y_f and w ∈ W_y, v ∈ W_{y'}, and the path

 w' w z_y y y' z_{y'} v v'

with free ends w' ∈ R(w), v' ∈ R(v), chosen in turn, not adjacent to any other of the vertices chosen so far. (z_y ∉ R(w), z_{y'} ∉ R(v); all other vertices, also earlier free ends, are different from and not adjacent to w, respectively v.) By (1)-(4) this is an induced mP_8, a contradiction.

*B2.* For each y ∈ Y fix one w_y ∈ W_y and R_y = R(w_y) ∈ 𝒮. The w_y are pairwise not adjacent, so the R_y are distinct. Let (w_yk, z_yk), k = 1,...,k0, be contacts in C*_{R_y} other than (w_y, z_y). There are at most p0·p1 lines R_y, and k0 was chosen after p0, p1; so we may assume the statements of (Bl) for them, grouped by f, and 2m-1 of the f remain. We may also assume, for all y, y' ∈ Y and all k:
  - z_yk is not adjacent to w_{y'}: for y' = y by Lemma 3, for y' ≠ y by (H'), as w_{y'} is a contact point of R_{y'}; boundedly many k are lost;
  - w_yk is not adjacent to w_{y'} for y' ≠ y, and not to any y' ∈ Y: these are outside R_y (w_{y'} is only in the big line R_{y'}, and y' ∈ Y_f only in i_f ≠ R_y);
  - z_yk is not adjacent to y' for y' ≠ y: z_yk ∉ i_f for all but at most one k, for each f; we may assume y' is adjacent to all z_yk (k varies) or none; if to all, then to z_y1, which has at most r neighbours in each i_f; (Th2);
  - for each f: no z_yk is adjacent to y, for all y ∈ Y_f and k, or all are.
 
Take m of the f, all of the same kind in the last point, two y, y' ∈ Y_f for each, and the path

 *none:* z_y1 w_y1 w_y y y' w_{y'} w_{y'1} z_{y'1};

 *all:* w_y2 w_y1 z_y1 y y' z_{y'1} w_{y'1} w_{y'2}.

The adjacent pairs among all these vertices are the consecutive ones: w_y, w_yk ∈ R_y; contacts; y ~ w_y (only used in the first path); y ~ z_y1 in the second case only. So we have an induced mP_8, a contradiction. This proves Lemma B. ∎

## 5. Peeling and colouring

Now G is {mP_8, K_n - e}-free and h, c0, C are the constants of Lemma B. Fix c >= C + c0 + (h+1)r + 1. For X ⊆ V let 𝓛(X) be the family of all lines L with |L ∩ X| >= c ("X-big") and B(X) = ∪_{L ∈ 𝓛(X)} (L ∩ X). If X' ⊆ X then B(X') ⊆ B(X). Let X_0 = V. While 𝓛(X_i) ≠ ∅ take a pick (L_i, S_i, F_i) and put X_{i+1} = X_i \ F_i; F_i ≠ ∅ as |L_i ∩ X_i| >= c > c0. At the end we have a set X* with omega(X*) < c.

 - (P0) *A vertex y ∈ F_i lies in no X_i-big line K ≠ L_i:* K ∩ X_i ⊆ N[y] ∩ B(X_i) ⊆ L_i ∪ ∪S_i; K ∉ S_i since y ∉ ∪S_i; so |K ∩ X_i| <= (h+1)r < c by (F2).
 - (P1) *L_i ⊆ X_i, and the L_i are distinct.* Let L be X_i-big, z ∈ L ∩ F_j, j < i. L is X_j-big, so L = L_j by (P0). But |L_j ∩ X_{j+1}| < c0 <= c, a contradiction. The same bound shows L_i ≠ L_j.
 - (P2) *Q_i := X_i \ B(X_i) ⊆ X*,* since F_j ⊆ B(X_j) ⊆ B(X_i) for j >= i.
 - (P3) N(y) ∩ X_i ⊆ L_i ∪ ∪S_i ∪ Q_i for y ∈ F_i.

By Gyárfás's theorem (P_t-free graphs satisfy chi <= (t-1)^(omega-1); CITED: Theorem 2.4 of A. Gyárfás, Problems from the world surrounding perfect graphs, Zastos. Mat. 19 (1987) 413-441) chi(X*) <= k1 := N^c.

Constants: g = (h+1)r; m1 large depending on n, m, then m0 large depending on n, m, m1; s = 16m²(2g+1) + 2(m+h)r; π = sr+1; Π = π^(2m1)·(r+1)^(m(2m1+1)); k = Π·k1; sigma = k+2hr+1. Let c(n,m) be large depending on all these, q = max{omega(G), c(n,m)}, and P ⊆ [q] with |P| = k. Call i **tight** if |L_i| >= q - k - hr. Then |F_i| > q - k - hr - c0 is as large as we want.

**Lemma ND.** *X* has a proper colouring with palette P such that for each tight i and p ∈ P at least sigma vertices of F_i have no neighbour of colour p in Q_i.*

**Proof of Theorem 6 from Lemma ND.** Colour X* so, and extend to F_i for decreasing i. When F_i is treated, exactly X_{i+1} is coloured. Let A ⊆ [q] be the set of colours not used on L_i \ F_i; |A| = q - |L_i| + |F_i|. We need an injective map F_i → A, giving each y a colour not used on its neighbours in ∪S_i ∪ Q_i. A colour of A occurs on at most one coloured vertex of a line of S_i; this vertex is outside L_i, so has at most r neighbours in F_i. Each y ∈ F_i is outside the lines of S_i and has at most r neighbours in each. So through S_i, each y forbids at most hr colours, and each colour in A is forbidden for at most hr vertices y. Q_i forbids only colours of P. Hall's condition for ∅ ≠ T ⊆ F_i, with A(T) the set of colours of A allowed for some y ∈ T: |A(T)| >= |A| - k - hr. If i is not tight, this is at least |F_i|. Let i be tight. If |T| <= |A| - k - hr we are done. Otherwise T misses fewer than k + hr vertices of F_i (|A| >= |F_i|), and |T| > hr. A colour of A \ P is in A(T), since it is forbidden for at most hr vertices. For p ∈ A ∩ P more than sigma - k - hr = hr + 1 vertices of T have no neighbour of colour p in Q_i, and at most hr of them have p forbidden through S_i. So A(T) = A and |A| >= |F_i| >= |T|. ∎

**Proof of Lemma ND.** Let I be one class of a proper k1-colouring of X*, and 𝒯 the set of tight indices. It is enough to split I into at most Π parts such that for each i ∈ 𝒯 and each part I', at least sigma vertices of F_i have no neighbour in I' ∩ Q_i. This property is kept when parts are made smaller, so we may treat boundedly many subsets of 𝒯 separately and take the common refinement.

z ∈ I **touches** i ∈ 𝒯 **at** y if y ∈ F_i, z ∈ Q_i, z ~ y. Then z ∉ L_i (as L_i ⊆ B(X_i)), so z touches i at no more than r vertices.

**(One)** *For a single i ∈ 𝒯, r+1 parts suffice:* take r+1 disjoint sets of sigma vertices of F_i, and put z into part p if z touches i at no vertex of the p-th set.

**(E)** *If i < j are in 𝒯, y ∈ F_i, w ∈ F_j, y ~ w, then w ∈ L_i ∪ ∪S_i,* as w ∈ B(X_j) ⊆ B(X_i).

*Hubs.* Let l ≠ i be in 𝒯. a ∈ F_l is a **hub via i** if a ∉ L_i and there are m0 distinct vertices ζ_1,...,ζ_{m0} ∈ I \ L_l adjacent to a, touching i at distinct vertices b_1,...,b_{m0} (ζ_s at b_s). l is **bad** if there are distinct a_1,...,a_{m1} ∈ F_l and distinct i_1,...,i_{m1} such that a_p is a hub via i_p.

**(H)** *At most m-1 indices l ∈ 𝒯 are bad.* Suppose l_1,...,l_m are. The proof of Lemma 4 applies with L_{l_e} in place of R_e, λ_α = L_{i_α} in place of the line i_α, and with only m values of e. In detail, passing to large sets of legs α = (e,p) and of indices s, we may assume: the λ_α are distinct and different from all L_{l_f}; a_α is outside L_{l_f} for f ≠ e, ζ^α_s ∉ L_{l_f} for all f (a line contains at most one vertex of I), and a_α is not adjacent to a_β for legs of different e; a_β ∉ λ_α for all α, β; a_β is not adjacent to ζ^α_s for β ≠ α; a_β is not adjacent to b^α_s. Now take two legs for each e. For each two of these 2m legs α ≠ β we may further assume: ζ^α_s ∉ λ_β (at most one is), b^α_s ∉ λ_β (F2). Then each b^β_t and each ζ^β_t lies outside λ_α, so has at most r neighbours among the b^α_s; hence, by (Th1), b^α_s is not adjacent to b^β_t or ζ^β_t. The ζ's are pairwise not adjacent, being in I; and ζ^α_s ∉ λ_α as it touches i_α. So for one s for each leg the only adjacent pairs are ζ_α b_α, a_α ζ_α and a_α a_α' as in Lemma 4, all vertices except b_α are outside λ_α, and with free ends b0_α ∈ λ_α we get the same induced mP_8, a contradiction. ∎(H)

Treat each bad index by (One). For each l ∈ 𝒯 that is not bad there are by König's theorem H_l ⊆ F_l and Y_l ⊆ 𝒯 \ {l} with |H_l| + |Y_l| < m1 such that each a ∈ F_l \ H_l is a hub only via indices in Y_l. As in Section 3, the set of these l is a union of at most 2m1 sets without arcs l → i, i ∈ Y_l, inside. We treat each of these sets, 𝒯', separately. In 𝒯':

 **(H')** *If l ≠ i are in 𝒯' and a ∈ F_l \ H_l, then a is not a hub via i.*

*Greedy choice.* **Go through 𝒯' in decreasing order.** Each i ∈ 𝒯' becomes *normal*, with a set A_i ⊆ F_i \ H_i, |A_i| = π·sigma, divided into π blocks of size sigma, or *exceptional*. When i is treated, call z ∈ I **saturated** if it touches at least s normal indices l ∈ 𝒯', l > i, at vertices of A_l. If there are π·sigma vertices of F_i \ H_i at which no saturated z touches i, let A_i consist of such vertices; otherwise i is exceptional.

*Normal indices.* Each z touches at most s normal indices i at vertices of A_i (consider the smallest of them: if there were s+1, z would be saturated when it was treated), at most r vertices each. So it touches at vertices of at most sr < π blocks, and there is p such that z touches no normal i at a vertex of the p-th block of A_i. Put z into part p. So π parts suffice for all normal indices of 𝒯'.

*Exceptional indices: there are at most m-1 in 𝒯';* treat each by (One). Together this gives at most Π parts. 

Suppose i_1,...,i_m ∈ 𝒯' are exceptional. For each f there is Y_f ⊆ F_{i_f}, |Y_f| > |F_{i_f}| - m1 - π·sigma, so as large as we want, and for y ∈ Y_f a z_y ∈ I touching i_f at y and a set C_y of s vertices w ∈ A_l, one for each of s normal indices l = l(w) > i_f in 𝒯', at which z_y touches l(w). So z_y ∉ L_{l(w)}, w ∈ F_{l(w)} \ H_{l(w)}, and l(w) is none of i_1,...,i_m. A vertex z is z_y for at most r vertices y ∈ Y_f, for each f. Leave out the y ∈ Y_f that lie in another L_{i_{f'}} and those for which z_y is in some L_{i_{f'}}; these are at most mr + m·r vertices. Let Y = ∪_f Y_f.

 (1) Let C'_y be the set of w ∈ C_y that are in no L_{i_f} and not adjacent to y. *Then |C'_y| >= s - (m+h)r >= s/2.* For each f at most r are in L_{i_f}, as z_y ∉ L_{i_f}. Those adjacent to y ∈ F_{i_f} and not in L_{i_f} are in ∪S_{i_f} by (E), and y ∉ ∪S_{i_f} has at most hr neighbours there.

 (2) *We can take two elements of each Y_f, forming a set Z of 2m vertices, such that for distinct y, y' ∈ Z and all w ∈ C'_y:*
  - *y is not adjacent to y' if they belong to different f; z_y is not adjacent to y'; w is not adjacent to y';* (y, z_y, w are outside the line L_{i_f} of y')
  - *z_{y'} is not in L_{l(w)} or a line of S_{l(w)};* (each line contains at most one vertex of I)
  - *w is not adjacent to z_{y'}.* (Let w be adjacent to z_{y'} for more than r(m0+1) vertices y' ∈ Y_f. Then there are m0+1 distinct ones among these z_{y'}, at least m0 of them outside L_{l(w)}, touching i_f at distinct vertices y'. And w ∉ L_{i_f} by (1). So w is a hub via i_f, against (H').)
  
  Each condition fails for boundedly many y' for given y, so (Th2) applies.

 (3) *There are w_y ∈ C'_y (y ∈ Z), pairwise not adjacent and distinct.* Let y ≠ y' be in Z. C'_y ∩ C'_{y'} = ∅ by (2). Count adjacent pairs (w,v) ∈ C'_y × C'_{y'}: at most s with l(w) = l(v). If l(w) < l(v), then v ∈ L_l ∪ ∪S_l, l = l(w), by (E); all these v are adjacent to z_{y'}, which is in none of these h+1 lines by (2); so there are at most g such v for each w. The same for l(v) < l(w). So at most (2g+1)s pairs, a fraction of at most 4(2g+1)/s. For random independent w_y the expected number of adjacent pairs is less than (2m)²/2 · 4(2g+1)/s = 8m²(2g+1)/s < 1.

 (4) For each f let y, y' be the two elements of Z in Y_f, w = w_y, v = w_{y'}. We take free ends w' ∈ L_{l(w)} at w and v' ∈ L_{l(v)} at v, in turn, not adjacent to any other of the vertices chosen so far. (z_y ∉ L_{l(w)}; all other vertices, also earlier free ends, are different from and not adjacent to w; the same for v.) Then the paths

 w' w z_y y y' z_{y'} v v'  (f = 1,...,m)

 form an induced mP_8, a contradiction: w is not adjacent to y by (1), to y' and z_{y'} by (2), to other w's by (3); z_y is adjacent to y and to no other element of Z by (2); the z's are in I. ∎

## 6. Remarks

- Finiteness of G is used in the counting (Lemma 2, Section 4).
- The constants are not computed; they are enormous (iterated Ramsey numbers), and N^c enters.
