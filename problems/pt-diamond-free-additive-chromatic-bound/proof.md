# An additive chromatic bound for {P_t, diamond}-free graphs, every t

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The theorem is [Lean-verified](lean/README.md). Not peer reviewed. Novelty and priority are not established. One theorem is cited (Gyárfás).

**Theorem.** For every integer t >= 4 there is a constant c_t such that every finite {P_t, diamond}-free graph G satisfies chi(G) <= omega(G) + c_t.

This answers yes to Problem 1.4 of arXiv:2611.03083v1 (end of the Introduction) (asked there for t >= 8).

**Corollary.** If F is a linear forest (a disjoint union of paths), there is a constant c_F with chi(G) <= omega(G) + c_F for every {F, diamond}-free graph G. (F is an induced subgraph of some P_t, so F-free implies P_t-free.)

## 0. Conventions

Graphs are finite and simple. P_t is the path on t vertices; the diamond is K_4 minus an edge; "free" refers to induced subgraphs. Fix t >= 4 and a {P_t, diamond}-free graph G with vertex set V. For X ⊆ V, omega(X), chi(X), components of X etc. refer to G[X]. N(v) is the neighbourhood in G.

A **line** is a maximal clique of G. Every vertex, and every edge, lies in a line.

**(F1)** *If L is a line and x ∉ L, then x has at most one neighbour in L.* If a, b ∈ L are distinct neighbours of x, maximality of L gives c ∈ L not adjacent to x; c ≠ a, b, and {x,a,b,c} induces a diamond.

**(F2)** *Two distinct lines share at most one vertex; so every edge lies in exactly one line.* If L ≠ L' share a, b, pick x ∈ L' \ L (exists since L' is maximal and L' ≠ L); x is adjacent to a, b ∈ L, against (F1).

**(F3)** *Let p ≠ q be vertices. If p, q are not adjacent, N(p) ∩ N(q) is independent. If they are adjacent, N(p) ∩ N(q) is contained in the line through pq.* First part: two adjacent common neighbours together with p, q would induce a diamond. Second part: if x is adjacent to both, x has two neighbours in the line through pq, so it lies in it by (F1).

Put **N = t·2^t**. For X ⊆ V a line L is **X-big** if |L ∩ X| >= N, otherwise **X-small**. An edge with both ends in X is X-big or X-small according to its line. A set Z ⊆ V is **sparse** if omega(Z) < N. Independent sets and single vertices are sparse.

## 1. Peelable and low sets

For an integer m >= 0, a set Y ⊆ V is **m-peelable** if every nonempty Y' ⊆ Y contains a vertex v lying in some line L with |(N(v) ∩ Y') \ L| <= m. Subsets of m-peelable sets are m-peelable.

A set X ⊆ V is **(m,k)-low** if X = Y ∪ Z_1 ∪ ... ∪ Z_k with Y m-peelable and each Z_i sparse (sets may be empty and, by shrinking, may be taken disjoint). Otherwise X is **(m,k)-high**. High sets are nonempty. Lowness passes to subsets, and is monotone in m and in k.

**(L1)** *If every component of X is (m,k)-low, so is X.* Take unions of the corresponding parts. A union of sparse sets from different components is sparse. A union of m-peelable sets from different components is m-peelable: given Y', apply the definition to the intersection of Y' with one component it meets; neighbours in Y' stay in that component.

**(L2)** *If X \ Z is (m,k)-low and Z is sparse then X is (m,k+1)-low.* Clear.

**(L3)** *If W is contained in a line L and X \ W is (m,k)-low, then X is (m+1,k)-low.* Write X \ W = Y ∪ Z_1 ∪ ... ∪ Z_k. Put Y* = (Y \ L) ∪ (L ∩ X). Then X = Y* ∪ Z_1 ∪ ... ∪ Z_k. We check that Y* is (m+1)-peelable. Let Y' ⊆ Y* be nonempty. If Y' ⊆ L, any v ∈ Y' with the line L has no neighbour in Y' \ L. Otherwise Y'' = Y' \ L is a nonempty subset of Y, so there are v ∈ Y'' and a line M ∋ v with |(N(v) ∩ Y'') \ M| <= m; as v ∉ L, v has at most one neighbour in L by (F1), so |(N(v) ∩ Y') \ M| <= m+1.

**(L4)** *If X is (m,k)-low then chi(X) <= omega(G) + m + k·s, where s = (t-1)^(N-2).* An m-peelable set induces a graph in which every nonempty subgraph has a vertex of degree at most (omega(G) - 1) + m, so it is (omega(G)+m)-colourable. A sparse set induces a P_t-free graph with clique number at most N-1, so it has chromatic number at most s by Gyárfás's theorem: P_t-free graphs satisfy chi <= (t-1)^(omega-1) [CITED: Theorem 2.4 of A. Gyárfás, Problems from the world surrounding perfect graphs, Zastos. Mat. 19 (1987) 413-441]. Any finite bound depending only on t and omega would do.

**(L5) Core.** *If X is (m,1)-high, there is a nonempty K ⊆ X such that every v ∈ K lies in a K-big line, and |(N(v) ∩ K) \ L| > m for every v ∈ K and every line L ∋ v.*
Start with X' = X, Y = Z = ∅. While possible, take v ∈ X' such that either (i) v lies in no X'-big line; then move v from X' to Z; or (ii) v lies in a line L with |(N(v) ∩ X') \ L| <= m; then move v from X' to Y. Let K be the final X'.
 - Z is sparse: if Q ⊆ Z were a clique with |Q| >= N, let q be the first vertex of Q that was moved. At that moment Q ⊆ X', and the line containing Q is X'-big and contains q, a contradiction.
 - Y is m-peelable: given nonempty Y' ⊆ Y, let v be its first moved vertex. At that moment Y' ⊆ X', so v and its line L satisfy the condition in Y'.
 So if K were empty, X = Y ∪ Z would be (m,1)-low.

## 2. Few vertices lie in two big lines

**Lemma 1.** *Let K ⊆ V be nonempty and let A_0 be the set of v ∈ K lying in at most one K-big line. Then |A_0| >= |K|/(t-1).*

*Proof.* For 0 <= i <= t-2 put n_i = N/2^i = t·2^(t-i), so n_i >= 4t. Put D_0 = K. Given D_i, let B_i be the set of lines L with |L ∩ D_i| >= n_i, let D_{i+1} be the set of v ∈ D_i lying in at least two members of B_i, and A_i = D_i \ D_{i+1}. This defines D_0 ⊇ D_1 ⊇ ... ⊇ D_{t-1}, and A_0 agrees with the statement.

*Claim 1: D_{t-1} = ∅.* Suppose v_1 ∈ D_{t-1}. Choose L_1 ∈ B_{t-2} containing v_1. We construct vertices v_1,...,v_t and distinct consecutive lines L_1,...,L_{t-1} with v_j ∈ D_{t-j}, with v_j, v_{j+1} ∈ L_j, L_j ∈ B_{t-1-j}, and v_1...v_j an induced path. Suppose v_1,...,v_j (j <= t-1) and L_1,...,L_{j-1} are chosen. (For j = 1, L_1 is chosen above.) For j >= 2, v_j ∈ D_{t-j} lies in at least two members of B_{t-j-1}; let L_j be one of them different from L_{j-1}. No v_i with i < j is in L_j: v_{j-1} is not, since v_{j-1}, v_j ∈ L_{j-1} ≠ L_j and (F2); and v_i with i <= j-2 is not adjacent to v_j. So by (F1) each v_i (i<j) has at most one neighbour in L_j, and that neighbour is v_j when i = j-1. As |L_j ∩ D_{t-j-1}| >= n_{t-j-1} > t, there is v_{j+1} ∈ L_j ∩ D_{t-j-1} different from v_j and not adjacent to any v_i, i < j. Then v_1...v_{j+1} is an induced path. For j = t-1 this gives an induced P_t, a contradiction.

*Claim 2: |A_{i+1}| <= |A_i| for 0 <= i <= t-3.* Let v ∈ A_{i+1}. Then v ∈ D_{i+1} lies in at least two lines of B_i and in at most one line of B_{i+1}. So v lies in some L ∈ B_i \ B_{i+1}. For such a line, |L ∩ D_i| >= n_i and |L ∩ D_{i+1}| < n_{i+1} = n_i/2, so |L ∩ A_i| > n_i/2 > |L ∩ D_{i+1}| >= |L ∩ A_{i+1}|. Each vertex of A_i lies in at most one line of B_i. Summing over L ∈ B_i \ B_{i+1}: |A_{i+1}| <= Σ|L ∩ A_{i+1}| <= Σ|L ∩ A_i| <= |A_i|.

By Claim 1, K = A_0 ∪ ... ∪ A_{t-2}, and by Claim 2 each of these t-1 sets has size at most |A_0|. ∎

## 3. Deleting three neighbourhoods

**Lemma 2.** *Let m, k >= 0, let C ⊆ V, and let p_1, p_2, p_3 be distinct vertices of V \ C such that C \ N(p_j) is (m,k)-low for j = 1, 2, 3. Then C is (m'+3, 3k+4)-low, where m' = 6(t-1)(m+N).*

*Proof.* Write C \ N(p_j) = Y_j ∪ Z_{j1} ∪ ... ∪ Z_{jk} with Y_j m-peelable and the Z_{jl} sparse. For i < j put W_ij = C ∩ N(p_i) ∩ N(p_j); by (F3) W_ij is independent, hence sparse, or contained in a line. Let C' be C minus all Z_{jl} and all W_ij.

Suppose C is not (m'+3, 3k+4)-low. By (L2) applied at most 3k+3 times and (L3) applied at most 3 times, C' is (m',1)-high. Let K ⊆ C' be the core from (L5), with m' in place of m. Then:

 (a) each vertex of K is in at most one of N(p_1), N(p_2), N(p_3), since K avoids all W_ij;
 (b) K \ N(p_j) ⊆ Y_j, so K \ N(p_j) is m-peelable, for j = 1, 2, 3, since K avoids all Z_{jl}.

Let e be the number of K-small edges in G[K].

*Upper bound.* Let xy be an edge of G[K]. By (a), x and y together lie in at most two of the three sets N(p_j), so for some j both x, y ∈ K \ N(p_j). So e <= e_1+e_2+e_3, where e_j is the number of K-small edges inside K \ N(p_j). By (b) we can delete the vertices of K \ N(p_j) one at a time, each deleted vertex v having at most m neighbours outside some line L ∋ v among the vertices still present. The K-small edges from v to vertices still present number at most m if L is K-big, and at most m + (N-2) if L is K-small. So e_j <= (m+N)|K|, and e <= 3(m+N)|K|.

*Lower bound.* Let A_0 be as in Lemma 1 and v ∈ A_0. By (L5) v lies in exactly one K-big line L, and has more than m' neighbours in K \ L. The edge from v to such a neighbour lies in a line through v other than L, which is K-small. So v is in more than m' K-small edges, and e > m'|A_0|/2 >= m'|K|/(2(t-1)) = 3(m+N)|K|.

The bounds contradict each other. ∎

## 4. Finding the three vertices

**Lemma 3.** *Let b_0, b_1, ..., b_t be pairs b_i = (m_i,k_i) with m_i <= m_{i+1} and k_i + 1 <= k_{i+1}. If X ⊆ V is b_t-high, there are j ∈ {1,...,t}, C ⊆ X and p ∈ X \ C such that C is b_j-high and C \ N(p) is b_{j-1}-low.*

*Proof.* Suppose not. Then

 (*) for all C ⊆ X, p ∈ X \ C and 1 <= j <= t: if C is b_j-high then C \ N(p) is b_{j-1}-high.

By (L1) X has a b_t-high component C_0. Let p_1 ∈ C_0. By (L2), C_0 \ {p_1} is b_{t-1}-high. We construct, for i = 1,...,t-1, vertices p_1,...,p_{i+1} ∈ X and sets C_i such that

 - p_1...p_{i+1} is an induced path;
 - C_i is connected and b_{t-1-i}-high, and contains none of p_1,...,p_{i+1};
 - p_{i+1} has a neighbour in C_i, and p_1,...,p_i have none.

*i = 1.* By (*) with j = t-1, (C_0 \ {p_1}) \ N(p_1) is b_{t-2}-high; by (L1) it has a b_{t-2}-high component C_1. C_0 is connected and p_1 has no neighbour in C_1, so some vertex p_2 ∈ C_0 \ C_1, p_2 ≠ p_1, has a neighbour in C_1. It must be in N(p_1), since otherwise it would belong to the component C_1.

*i-1 → i (2 <= i <= t-1).* C_{i-1} is b_{t-i}-high with t-i >= 1 and p_i ∈ X \ C_{i-1}, so by (*) and (L1) C_{i-1} \ N(p_i) has a b_{t-1-i}-high component C_i. As p_i has a neighbour in C_{i-1}, C_i ≠ C_{i-1}; since C_{i-1} is connected, some p_{i+1} ∈ C_{i-1} \ C_i has a neighbour in C_i, and p_{i+1} ∈ N(p_i) because C_i is a component of C_{i-1} \ N(p_i). As p_{i+1} ∈ C_{i-1}, it is different from and not adjacent to p_1,...,p_{i-1}. So p_1...p_{i+1} is an induced path. The vertices p_1,...,p_{i-1} have no neighbour in C_{i-1} ⊇ C_i, and p_i has none in C_i. 

For i = t-1 we obtain an induced path p_1...p_t, a contradiction. ∎

## 5. Proof of the Theorem

Define a_0 = (0,0) and, if a_i = (m_i,k_i), a_{i+1} = (6(t-1)(m_i+N)+3, 3k_i+4). Both coordinates are strictly increasing. Lemma 2 says:

 (**) *if p_1, p_2, p_3 are distinct vertices outside C and each C \ N(p_j) is a_i-low, then C is a_{i+1}-low.*

**Claim.** V is a_{t^3}-low.

Suppose V is a_{t^3}-high. Apply Lemma 3 to X = V and the sequence b_i = a_{i t^2}, 0 <= i <= t. This gives j_1 ∈ {1,...,t}, C_1 ⊆ V, p_1 ∈ V \ C_1 with, putting u = (j_1-1)t^2,

  C_1 is a_{u+t^2}-high, and C_1 \ N(p_1) is a_u-low.

Apply Lemma 3 to X = C_1 and b_i = a_{u+it}. This gives j_2, C_2 ⊆ C_1, p_2 ∈ C_1 \ C_2 with, putting w = u+(j_2-1)t >= u,

  C_2 is a_{w+t}-high, and C_2 \ N(p_2) is a_w-low.

Apply Lemma 3 to X = C_2 and b_i = a_{w+i}. This gives j_3, C_3 ⊆ C_2, p_3 ∈ C_2 \ C_3 with, putting q = w+j_3-1 >= w,

  C_3 is a_{q+1}-high, and C_3 \ N(p_3) is a_q-low.

Since p_1 ∉ C_1, p_2 ∈ C_1 \ C_2 and p_3 ∈ C_2 \ C_3, the three vertices are distinct and outside C_3. Since C_3 ⊆ C_2 ⊆ C_1 and u <= w <= q, monotonicity shows that C_3 \ N(p_j) is a_q-low for j = 1, 2, 3. By (**) C_3 is a_{q+1}-low, a contradiction. This proves the Claim.

With a_{t^3} = (m*,k*), (L4) gives chi(G) <= omega(G) + m* + k*·(t-1)^(N-2), N = t·2^t. The added term depends only on t. ∎

## 6. Remarks

- The constant is enormous: k* = 2(3^(t^3) - 1), m* is at least (6(t-1))^(t^3), and s = (t-1)^(t·2^t - 2). No attempt to optimise.
- P_t-freeness is used in exactly three places: Lemma 1, Lemma 3 and the bounded-clique case in (L4). Diamond-freeness is used through (F1)-(F3).
- NOT proved here: the stronger "near optimal" form chi(G) <= max{c, omega(G)}. That is a separate question of Ju and Huang (cases H = P_t, n = 4). It is not claimed here.
