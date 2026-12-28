# {P_t, diamond}-free graphs are not near optimal colourable for t >= 9

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Theorem 1 and Corollary 2 are [Lean-verified](lean/README.md); the remarks are not. Not peer reviewed. Novelty and priority are not established.

A class of graphs is *near optimal colourable* (Ju, Huang) if there is a constant c with chi(G) <= max{c, omega(G)} for all G in the class.

**Theorem 1.** For every integer q >= 2 there is a finite {P_9, diamond}-free graph G_q with omega(G_q) = q and chi(G_q) = q+1.

**Corollary 2.** For every t >= 9 the class of {P_t, diamond}-free graphs is not near optimal colourable. More generally, if n >= 4 and H is any graph containing an induced P_9 (in particular a linear forest with a component on at least 9 vertices), then the class of (H, K_n - e)-free graphs is not near optimal colourable.

*Proof of Corollary 2.* Given c, take q >= max{c,2}. Then chi(G_q) = q+1 > max{c, omega(G_q)}. G_q is P_9-free, hence P_t-free for t >= 9, and H-free for every H containing an induced P_9. The diamond is K_4 - e, an induced subgraph of K_n - e for n >= 4, so G_q is (K_n - e)-free. ∎

## Construction

Fix q >= 2. Let T be the rooted tree in which every non-leaf node has exactly q children and every leaf is at distance q from the root. For nodes, "c is above d" means c is an ancestor of d or c = d.

The graph G = G_q has two kinds of vertices:
 - a vertex x for each leaf x of T (call these *leaf vertices*; X is their set);
 - a vertex y_c for each non-root node c of T (call these *y-vertices*; the leaf nodes c also have a y_c, different from the leaf vertex).

Edges:
 - y_c y_d whenever c ≠ d are siblings (children of the same node);
 - x y_c whenever x ∈ X and c is above x.

There are no other edges. So X is independent, and for each non-leaf node v the set L_v = {y_c : c a child of v} is a clique of size q. Two y-vertices are adjacent iff they lie in the same L_v.

## Diamond-free, omega = q

A graph is diamond-free iff every neighbourhood induces a disjoint union of cliques.

 - N(x) for x ∈ X is {y_c : c above x, c not the root}. These c are at different depths, so no two are siblings: N(x) is independent.
 - N(y_c) consists of the q-1 siblings' vertices, a clique, and the leaf vertices below c, an independent set. A leaf below c is not below a sibling of c, so there are no edges between the two parts.

So G is diamond-free. Every clique containing some x ∈ X has at most 2 vertices, and a clique of y-vertices lies in one L_v. As q >= 2, omega(G) = q.

## chi = q+1

*Upper bound.* Colour each L_v with colours 1..q and all of X with colour q+1.

*Lower bound.* Suppose f is a proper colouring of G with q colours. For a node v let B_v be the set of colours used on the leaf vertices below v. The *height* of v is its distance to the leaves below it. We show by induction on h that |B_v| >= h+1 for every node v of height h. At the root (h = q) this gives q+1 colours, a contradiction.

For h = 0, v is a leaf node and |B_v| = 1. Let h >= 1 and let v have children c_1,...,c_q, of height h-1. By induction |B_{c_i}| >= h, and B_v is the union of the B_{c_i}. Suppose |B_v| <= h. Then B_{c_i} = B_v for every i. Take a colour b ∈ B_v (nonempty as h >= 1). L_v is a clique of size q, so f uses all q colours on it, and f(y_{c_i}) = b for some i. But b ∈ B_{c_i}: some leaf vertex x below c_i has f(x) = b, and x is adjacent to y_{c_i}. This contradicts f being proper. So |B_v| >= h+1. ∎

## P_9-free

Let Q = v_1 v_2 ... v_n be an induced path in G.

**(A)** *If v_i ∈ X and 1 < i < n, then i <= 3 or i >= n-2.* The vertices v_{i-1}, v_{i+1} are y_c and y_d for two different non-root nodes c, d above the leaf v_i. One of c, d is strictly below the other; reversing Q if necessary, let d (with v_{i+1} = y_d) be strictly below c. We show n <= i+2. Suppose v_{i+2} and v_{i+3} exist.
 - If v_{i+2} ∈ X, it is a leaf below d, hence below c, hence adjacent to y_c = v_{i-1}: a contradiction, since Q is induced.
 - So v_{i+2} = y_e with e a sibling of d. The parent of d is below or equal to c, so e is strictly below c. If v_{i+3} ∈ X, it is a leaf below e, hence below c, hence adjacent to v_{i-1}: a contradiction. If v_{i+3} is a y-vertex, it is y_g with g a sibling of e, so v_{i+1}, v_{i+2}, v_{i+3} are in one clique: a contradiction.
 So n <= i+2, i.e. i >= n-2 (or, for the reversed path, i <= 3).

**(B)** *No three consecutive vertices of Q are y-vertices*, since adjacent y-vertices lie in the same clique L_v, so the three would form a triangle.

If n >= 9, then the positions 4, ..., n-3 are interior, number n-6 >= 3, and contain no vertex of X by (A). This contradicts (B). So n <= 8. ∎

This proves Theorem 1. (P_8 does occur in G_q, so this family says nothing about t = 7 or 8.)

## Remarks

- The additive form chi <= omega + c_t is a different question (Problem 1.4 of arXiv:2611.03083) and is not treated here.
- For t <= 6 the class is near optimal colourable (Geißer for t = 5, Goedgebeur-Huang-Ju-Merkel for t = 6, both CITED). The cases t = 7 and t = 8 are near optimal colourable too, by Theorem 6 of [linear-forests.md](linear-forests.md).
- Every linear forest all of whose components have at most 8 vertices is an induced subgraph of G_q for large q: choose suitably many pairwise incomparable nodes of height 2; the parts of G_q strictly below them (y-vertices and leaf vertices) are pairwise non-adjacent and each contains an induced P_8. So, among linear forests, this family settles exactly those with a component on at least 9 vertices.
