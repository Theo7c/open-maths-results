# Forbidding one backedge graph always gives infinitely many minimal tournaments

Scope: full resolution (affirmative) of the closing conjecture of arXiv:2611.36340v1. Complete/empty B rely on a CITED theorem; every other B is PROVED here. 

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Lean-verified for every B ([details](lean/README.md)), including the two cases that are only cited in this text. Not peer reviewed. Novelty and priority are not established.

## Conventions
For a tournament T and a linear order σ of V(T), the backedge graph T^σ has an edge uv (u before v) iff v→u. "Contains B" means as an induced ordered subgraph. T is *B-orderable* if some T^σ does not contain B. This is inherited by subtournaments. A *minimal B-obstruction* is a non-B-orderable T all of whose proper subtournaments are B-orderable; these are the tournaments in the conjecture. χ⃗(T) is the least number of transitive sets partitioning V(T). A stable set of T^σ is a transitive set of T.

**Theorem.** For every ordered graph B on k ≥ 3 vertices there are infinitely many minimal B-obstructions.

## 1. B complete or empty (CITED)
If B = K_k, minimal obstructions are the minimal T with clique number ≥ k (the k-ω-critical tournaments), where the clique number of a tournament T is the minimum over all vertex orders σ of the clique number of the graph T^σ. There are infinitely many for each k ≥ 3: arXiv:2609.08658v4, first theorem (label thm:critical). For k = 3 and 4 also arXiv:2609.07481, Section "ω-critical tournaments". If B is empty, reversing σ replaces T^σ by its complement in reversed order, so T has an order without k pairwise nonadjacent vertices iff it has one without K_k: the class is the same.

From now on B has vertex set [k] in its order and is neither complete nor empty.

## 2. An avoiding word
**Lemma 1.** Define w ∈ {S,K}^{k-1} by w_i = S if {i,i+1} ∈ E(B) and w_i = K otherwise. Then [k] is not a union of consecutive, possibly empty, intervals I_1 < … < I_{k-1} with I_i stable in B when w_i = S and a clique in B when w_i = K.

*Proof.* Suppose it is. By induction I_1 ∪ … ∪ I_i ⊆ [i]. If this holds for i−1 but not for i, the initial segment I_1 ∪ … ∪ I_i contains i and i+1, and neither is in I_1 ∪ … ∪ I_{i-1} ⊆ [i−1]. So both are in I_i, against the choice of w_i. For i = k−1 the union misses k, a contradiction. ∎

**Lemma 2.** If χ⃗(T) ≤ k−1, then T is B-orderable.

*Proof.* Let V(T) = X_1 ∪ … ∪ X_{k-1} with each X_i transitive (or empty). Put X_1 first, then X_2, and so on. Order X_i so that all its arcs go forward if w_i = S, and backward if w_i = K. Then X_i is stable, respectively a clique, in the backedge graph. A copy of B would be cut by the X_i into intervals forbidden by Lemma 1. ∎

## 3. Globally bad, locally (k−1)-colourable tournaments
**Lemma 3.** For every g ≥ 2 there are N and a set 𝓕 of pairs (H,s), H a k-subset of [N], s ∈ {+,−}, such that
(a) there is no Berge cycle of length between 2 and g: no distinct vertices v_1..v_j and distinct pairs (H_1,s_1)..(H_j,s_j) in 𝓕, 2 ≤ j ≤ g, with v_i, v_{i+1} ∈ H_i cyclically. In particular (j = 2) two distinct pairs in 𝓕 have |H ∩ H'| ≤ 1;
(b) for every linear order τ of [N] there is (H,s) ∈ 𝓕 with τ increasing on H and s = +, or τ decreasing on H and s = −.

*Proof.* Let M = (k−1)²+1. By Erdős–Szekeres every M-subset of [N] contains a k-subset on which τ is monotone. Each k-set lies in C(N−k, M−k) of the M-sets, so τ is monotone on at least δ·C(N,k) of the k-sets, δ = 1/C(M,k). Each such H has a sign s that makes (H,s) *good for τ*.

Fix 0 < η < 1/g. Choose each pair (H,s) independently with probability p = N^{1−k+η}. The number X_τ of chosen pairs good for τ is a sum of independent indicators with mean μ_τ ≥ δpC(N,k) ≥ cN^{1+η}, c = c(k) > 0. By Chernoff, P(X_τ ≤ μ_τ/2) ≤ exp(−cN^{1+η}/8). There are N! ≤ exp(N log N) orders, so with probability 1 − o(1) every τ has X_τ > cN^{1+η}/2.

The expected number of chosen Berge cycles of length j is at most N^j (2N^{k−2})^j p^j = 2^j N^{ηj}, so for 2 ≤ j ≤ g the total is O(N^{ηg}) = o(N). By Markov, with probability at least 1/2 it is at most twice its mean, again o(N). For large N both events happen together. Delete one pair from each such cycle: o(N) deletions, fewer than cN^{1+η}/2. So (a) holds and every τ keeps a good pair. ∎

**Construction.** Let A be the tournament on [k] whose backedge graph in the natural order is B. Given 𝓕, define T on [N]:
- for (H,+) ∈ 𝓕 with H = {h_1 < … < h_k}, make i ↦ h_i an isomorphism A → T[H];
- for (H,−) ∈ 𝓕, make i ↦ h_{k+1−i} an isomorphism A → T[H];
- every other pair u < v gets u→v.

This is consistent because each pair of vertices is in at most one H, by (a).

**Lemma 4.** T is not B-orderable.

*Proof.* Let τ be an order and (H,s) the pair from (b). In either case τ lists H as the images of 1, 2, …, k. So T^τ restricted to H is B. ∎

**Lemma 5.** If W ⊆ [N] and |W| ≤ g, then χ⃗(T[W]) ≤ k−1. So T[W] is B-orderable, by Lemma 2.

*Proof.* Let G be the backedge graph of T in the natural order of [N]. Every edge of G is inside a unique H. If s = +, G[H] ≅ B. If s = −, the natural order lists A backwards, so G[H] is isomorphic to the complement of B. Neither is complete, as B is neither complete nor empty. So G[H] has k vertices and two nonadjacent ones, and χ(G[H]) ≤ k−1.

Every cycle of G[W] lies inside one H. Otherwise label its edges by their pairs in 𝓕 and merge maximal runs of equal labels. This gives distinct vertices w_1..w_m of W and labels L_1..L_m, m ≥ 2, with w_i, w_{i+1} ∈ L_i and L_i ≠ L_{i+1} cyclically. In the vertex–hyperedge incidence graph this is a closed walk that never backtracks. So that graph has a cycle whose vertex nodes are among the w_i, which is a Berge cycle of length between 2 and |W| ≤ g, contradicting (a).

So each block of G[W] with at least one edge is inside one H (a single edge trivially; in a 2-connected block any two edges lie on a common cycle). It is therefore (k−1)-colourable. A graph is (k−1)-colourable if all its blocks are. Each colour class is stable in G, hence transitive in T. ∎

## 4. Conclusion
Suppose there were only finitely many minimal B-obstructions, all with at most g vertices, g ≥ 2. Take T from Section 3 for this g. By Lemma 4 it is not B-orderable, so it contains a minimal B-obstruction T[W] with |W| ≤ g. By Lemma 5 T[W] is B-orderable, a contradiction. ∎

## Remarks
- The proof gives more: for B neither complete nor empty and any g there is a non-B-orderable tournament whose subtournaments on at most g vertices all have χ⃗ ≤ k−1.
- This argument fails for complete and for empty B only because Lemma 5 would then need χ(K_k) ≤ k − 1. (Lean proves the same gap for complete B by [another construction](lean/README.md).)
- Not claimed: the source's remark that the same should hold for *unordered* B. Lemma 1 uses the fixed order of B.
