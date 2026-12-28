# tw(G ⊠ H) = O(tw(G □ H))

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Not peer reviewed. Theorems 1 and 2 are also proved in Lean, partly by other routes (see lean/README.md). Novelty and priority are not established.

**Theorem.** For all finite graphs G and H with nonempty vertex sets, tw(G ⊠ H) ≤ 16 tw(G □ H) (Theorem 1), and pw(G ⊠ H) ≤ 4 pw(G □ H) (Theorem 2).

This answers yes to the question of Hickingbotham and Wood (arXiv 2110.00721v1) repeated as Question 23 of Kaul (arXiv 2607.16778v1).

The proofs use standard facts, including entropy submodularity and König's theorem, and identify the external results used for the pathwidth bounds. Here tw is treewidth, pw is pathwidth, □ is the Cartesian product and ⊠ is the strong product.

Graphs are finite and simple, with nonempty vertex sets (with tw of the empty graph = −1 the multiplicative bounds are false for an empty factor). Write C = G □ H and D = G ⊠ H, on V = V(G)×V(H). C ⊆ D.
The edges of D not in C are the *diagonals* (g,h)(g',h') with gg' ∈ E(G), hh' ∈ E(H).
A *separation* of a graph on V is a partition V = A ∪ S ∪ B with no edge between A and B; its order is |S|.

## Lemma 1 (entropy on a 4-cycle)
Let x, y, x', y' be random variables with finite range such that
(i) y and x' are independent given (x,y'), and (ii) x and y' are independent given (x',y).
Then H(x,y') + H(x',y) ≥ H(x,y) + H(x',y').

Proof. Let T = H(x,y,x',y'). By (i), T = H(x,y,y') + H(x,x',y') − H(x,y').
By (ii), T = H(x,x',y) + H(x',y,y') − H(x',y). Adding,

  H(x,y') + H(x',y) = [H(x,y,y') + H(x,x',y)] + [H(x,x',y') + H(x',y,y')] − 2T.

By submodularity the first bracket is ≥ H(x,y) + T and the second is ≥ H(x',y') + T. ∎

## Lemma 2 (few disjoint diagonals)
Let (A,S,B) be a separation of C. Every matching of diagonals between A and B has at most |S| edges.

Proof. Let the matching be (x_i,y_i)(x'_i,y'_i), i = 1..m, m ≥ 1, with (x_i,y_i) ∈ A, (x'_i,y'_i) ∈ B,
x_i x'_i ∈ E(G), y_i y'_i ∈ E(H). The pairs (x_i,y_i) are distinct and so are the pairs (x'_i,y'_i).
Let P0 be the law of (x_i,y_i,x'_i,y'_i) for uniform i. Let 𝒫 be the set of laws on V(G)×V(H)×V(G)×V(H)
with the same marginals as P0 on the four pairs (x,y), (y,y'), (x',y'), (x,x').
𝒫 is non-empty and compact, and entropy is continuous, so some P ∈ 𝒫 has maximum entropy.

P satisfies (i): let P* draw (x,y') as in P and then y and x' conditionally independently, each with its conditional
law under P. The marginals of P* on (x,y,y') and on (x,x',y') equal those of P. Each of the four prescribed pairs
lies in one of these triples, so P* ∈ 𝒫. Its entropy is H(x,y,y') + H(x,x',y') − H(x,y') ≥ H(P), with equality
only if (i) holds for P. By maximality (i) holds. In the same way (resampling x and y' given (x',y)) (ii) holds,
since each prescribed pair lies in (x,x',y) or (x',y,y').

Almost surely under P: (x,y) ∈ A, (x',y') ∈ B, xx' ∈ E(G), yy' ∈ E(H), because these are conditions on
prescribed pairs. Then (x,y') is C-adjacent to (x,y) ∈ A and to (x',y') ∈ B, so it is in neither B nor A: (x,y') ∈ S.
Likewise (x',y) ∈ S. Hence H(x,y') and H(x',y) are at most log|S|. Also H(x,y) = H(x',y') = log m
as these marginals are uniform on m points. Lemma 1 gives 2 log m ≤ 2 log|S|. (S ≠ ∅ since (x,y') ∈ S.) ∎

## Lemma 3 (separations transfer)
If (A,S,B) is a separation of C, there is a separation (A*,S*,B*) of D with A* ⊆ A, B* ⊆ B, S ⊆ S*, |S*| ≤ 2|S|.

Proof. The diagonals between A and B form a bipartite graph. By Lemma 2 and König's theorem it has a vertex cover Z,
|Z| ≤ |S|. Take S* = S ∪ Z, A* = A∖Z, B* = B∖Z. ∎

## Lemma 4 (standard; proved here to fix constants)
Let Γ be a graph and k ≥ 1 an integer (otherwise replace k by ⌊k⌋ first) such that every W ⊆ V(Γ) has a separation (A,S,B) of Γ with |S| ≤ k and
|W∩A|, |W∩B| ≤ 2|W|/3. Then tw(Γ) ≤ 4k.

Proof. The hypothesis passes to induced subgraphs. We show by induction on |V(Γ)| that for every W with |W| ≤ 3k+1
there is a tree-decomposition of width ≤ 4k with W inside some bag. If |V(Γ)| ≤ 4k+1 use one bag. Otherwise
enlarge W to have exactly 3k+1 elements and take (A,S,B) for W. Then |W∩A| ≤ ⌊2k+2/3⌋ = 2k, and the same for B, so
|W∩A| ≥ 3k+1−k−2k = 1 and |W∩B| ≥ 1. So Γ[A∪S] and Γ[B∪S] are smaller than Γ. Apply induction to them with
(W∩A)∪S and (W∩B)∪S, which have size ≤ 3k. Join the two resulting trees, at bags containing these sets, to a new
node with bag W∪S, of size ≤ 4k+1. A vertex in both sides is in S, hence in both joining bags and the new bag;
a vertex of W∩A in the new bag is also in the joining bag on its side. Every edge of Γ lies in A∪S or B∪S. ∎

## Theorem 1
For all graphs G and H, tw(G ⊠ H) ≤ 8 tw(G □ H) + 8. If G □ H has an edge this is ≤ 16 tw(G □ H);
if it has none, G ⊠ H has none and both sides are 0. So tw(G ⊠ H) ≤ 16 tw(G □ H) always.

Proof. Let t = tw(C) and W ⊆ V. A tree-decomposition of C of width t has a bag S, |S| ≤ t+1, such that each component
of C−S contains at most |W|/2 vertices of W (standard: assign each vertex of W to one bag containing it and take a weighted centroid of the tree; each component of C−S lies on one side of it; alternatively, if no such bag existed, orient each tree edge/node towards the heavy
component and get a contradiction). Group the components into A and B with |W∩A|, |W∩B| ≤ 2|W|/3: if some
component has at least |W|/3 of W, let it be A; otherwise add components to A until |W∩A| ≥ |W|/3 first holds (then
|W∩A| < 2|W|/3), or, if this never happens, put everything in A. By Lemma 3 there is a separation of D of order
≤ 2(t+1) with sides inside A and B. Lemma 4 with k = 2(t+1) gives tw(D) ≤ 8(t+1). ∎

## Theorem 2 (pathwidth)
For all graphs G and H, pw(G ⊠ H) ≤ 4 pw(G □ H).

Proof. Let t = pw(C). By Kinnersley (Inform. Process. Lett. 42 (1992) 345–350; CITED) pathwidth equals vertex
separation number: V has an ordering v_1..v_n such that, with P_i = {v_1..v_i}, the set S_i of vertices of P_i with a
C-neighbour outside P_i has size ≤ t. Let A_i = P_i∖S_i, B_i = V∖P_i, for 0 ≤ i ≤ n. Then (A_i,S_i,B_i) is a separation
of C, A_i is increasing and B_i is decreasing.
For X ⊆ A_i let N_i(X) be the set of D-neighbours of X in B_i, and g_i(X) = |N_i(X)| − |X|. g_i is submodular, so its
minimisers are closed under union; let X_i be the largest minimiser, and Y_i = B_i ∖ N_i(X_i). There are no D-edges
between X_i and Y_i. By König's theorem in deficiency form, |A_i| + min g_i is the maximum matching size, so by Lemma 2
|A_i∖X_i| + |N_i(X_i)| ≤ |S_i| ≤ t, and S*_i := V∖(X_i∪Y_i) has size ≤ 2t.

X_i ⊆ X_{i+1}: put X = X_i, Y = X_{i+1}, both subsets of A_{i+1}. As B_{i+1} ⊆ B_i,
g_{i+1}(X∪Y) − g_{i+1}(Y) = |N_{i+1}(X)∖N_{i+1}(Y)| − |X∖Y| ≤ |N_i(X)∖N_i(X∩Y)| − |X∖Y| = g_i(X) − g_i(X∩Y) ≤ 0.
So X∪Y minimises g_{i+1}, and X ⊆ Y by maximality of Y. Hence also Y_{i+1} ⊆ Y_i: a vertex in B_{i+1} with no D-neighbour
in X_{i+1} is in B_i and has none in X_i.

Let W_i = V ∖ (X_{i−1} ∪ Y_i), i = 1..n. (Here X_0 = ∅ and Y_n = ∅ since A_0 = B_n = ∅.) The indices i with v ∉ X_{i−1} form
an initial segment and those with v ∉ Y_i a final segment, so {i : v ∈ W_i} is an interval. It is non-empty: let i be
least with v ∉ Y_i; if i = 1 then v ∉ X_0; if i > 1 then v ∈ Y_{i−1}, so v ∉ X_{i−1}. If uv is a D-edge whose intervals
are disjoint, say u's ends at b before v's begins, then b < n, u ∈ X_b and v ∈ Y_b, contradiction. So (W_i) is a
path-decomposition of D. If v ∈ W_i∖S*_{i−1} then v ∈ Y_{i−1}∖Y_i ⊆ B_{i−1}; either v = v_i, or v ∈ B_i∖Y_i ⊆ S*_i.
So |W_i| ≤ 2t + 2t + 1 and pw(D) ≤ 4t. ∎

## Corollary 3. Given arXiv 2607.16778v1 Theorem 2 (CITED, preprint)
pw(G □ H) ≥ ((pw G + 1)(pw H + 1) − 1)/4, since pw(G ⊠ H) ≥ (pw G + 1)(pw H + 1) − 1 there. This gives the order of
magnitude, not the constant 1/2, asked for in the first closing question of that paper (its question stays open).

## Remarks
- Lemma 2 really proves m² ≤ |S₁||S₂|, with S₁ and S₂ the sets of "other corners" (x,y'), (x',y) of all diagonals between A and B. For the corners of the chosen matching alone this fails: take G = H = K_{2,2} with parts {0,1} and {2,3}, A = {0,1}², B = {2,3}² and the matching (i,j) → (j+2,i+2); then m = 4 but there are only 2 corners of each type. Lemma 2 itself uses |S| and is unaffected.
- The proof uses that both other corners of a diagonal lie in S. In the lexicographic product this fails, consistent with
  arXiv 2607.16778, where tw of the lexicographic product is not bounded by a function of tw(G ⊠ H).
- For connected trees with at least two vertices each the claim was already easy: tw(T₁⊠T₂) ≤ 2min(n₁,n₂)−1 and tw(T₁□T₂) ≥ min(n₁,n₂). More
  generally bounded-treewidth connected factors were already covered by known bounds.
- Constants 16 and 4 are not optimised.
