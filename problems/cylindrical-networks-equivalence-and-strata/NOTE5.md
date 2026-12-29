# The closure order of the strata is graded by dimension, but not Eulerian

Target: Lam-Pylyavskyy, arXiv:1104.4998v1, Conjecture 6.3(5'), follow-up question left open in NOTE4 Section 2. Candidate, paper only, same-family review, fixes applied (2026-12-28, rechecked by Claude). Different-family review by GPT Sol of the text before the repair (see PROVENANCE.md): holds with fixes; the fixes are added below as [R2], [R5]. Later checks, and what was not checked: see [PROVENANCE.md](PROVENANCE.md). Results stated under reading (A) or (B) remain conditional on that reading. No Lean, nothing computed.
"NOTE1" = the companion note on Conjecture 6.3(3') ([published separately](../cylindrical-networks-conductance-recovery/proof.md)); "NOTE", "NOTE2"-"NOTE4" = files in this folder. Lensless = critical in reading (A). (H), every component meets the boundary, holds for all networks. Conductances are positive. X and the classes are as in NOTE4 Theorem 17: X is the set of universal response matrices of networks satisfying (H), with the boundary vertices fixed and at least one present [R5].

## 0. Choice and results

Open were (a) absorption for n > 1 and (b) the closure order. I took (b): it is about the space X itself, and its disc counterpart (the uncrossing poset) is a central object. (a) concerns only how long a list of moves must be.

Disc counterparts (added after review): Alman-Lian-Tran, arXiv:1309.2697, prove for circular planar response matrices that closures are given by deletion/contraction, covers are single-edge operations, and the order is graded by edges and thin (Thm 3.1.3, Prop. 3.2.1, Thm 3.2.4, Lemma 3.3.2). Theorem 22 and Corollary 23 are the annular analogues; Proposition 24 is the contrast (thinness fails on the cylinder).

| Statement | Label | Rests on |
|---|---|---|
| Lemma 21: every network H satisfying (H) has a lensless minor with the same class. So H is lensless iff every proper minor has a smaller class | PROVED | NOTE4 Lemma B, (2); NOTE2 Theorem 6, Lemma 5 |
| Theorem 22: under (H) [R5], the closure order on classes is graded by c(tau) = dim C_tau = number of edges: if sigma < tau there is a chain from sigma to tau in which c goes up by exactly 1 | PROVED | Lemma 21; NOTE4 Theorem 17, Cor. 18; NOTE1 Section 4, Lemma 3 |
| Cor. 23: under (H) [R5], sigma is covered by tau iff sigma is the class of a lensless minor of G_tau with exactly one edge fewer | PROVED | same |
| Prop. 24: under (H) [R5], the order is not thin, so not Eulerian: with one boundary vertex an interval of length 2 has only one middle element. In the disc, intervals between response-matrix classes are Eulerian (CITED Lam, arXiv:1406.5671, Theorem 1, about the uncrossing order P̂_n including cactus networks, plus a one-line inference; see §6) | PROVED | by hand |
| Closure order = rank order f_sigma <= f_tau | GAP | Section 4: what is missing |
| (a), Theorem 20 for n > 1 | GAP, not attempted | |

Write sigma(H) for the class of H (NOTE4 Theorem 17), so Resp(H) lies in C_sigma(H) and is dense in it. Used often: strata are disjoint, so if one response of H lies in C_pi then sigma(H) = pi; if H' is a minor of H then sigma(H') <= sigma(H) (NOTE4 Lemma A and (2)); c(sigma(H)) <= |E(H)|, with equality if H is lensless; and pi < pi' implies c(pi) < c(pi').

## 1. Lemma 21

**Lemma 21.** Let H satisfy (H) and not be lensless. Then H has a minor H' with fewer edges and sigma(H') = sigma(H). Repeating this, H has a lensless minor of class sigma(H).

Proof. *Claim: some response M of H has a set of conductances on H, all with response M, that leaves every compact subset of R_{>0}^E.*
 A flip is a homeomorphism between the conductance spaces of the two graphs that keeps the response. So the claim may be checked on any graph H* connected to H by flips.
 - H not stuck (NOTE2 Section 2): choose H* with a monogon face or a bigon face with two distinct corners. For a contractible loop edge or a pendant interior vertex the conductance of that edge is irrelevant; let it tend to 0. For parallel edges keep c_1 + c_2 fixed and let c_1 -> 0; for edges in series do the same with resistances.
 - H stuck: bring it by flips to the form of NOTE2 Theorem 6, a band of k closed strands with a word g in one sector. If g were empty this diagram would be lensless, and so would H, since flips keep lenslessness. So g is not empty, k >= 2, and there are at least two I wires. Push the whole word round, turn after turn. After each turn we are back on the same graph H*, with other conductances and the same response, and by NOTE2 Lemma 5 the coordinates t of the word tend to 0. This sequence leaves every compact set.
 Take such a sequence c^(nu) on H, with constant response M in X. After passing to a subsequence some conductance tends to 0 or to infinity. By the proof of NOTE4 Lemma B, M is in Resp(H') for a minor H' of H in which that edge has been deleted or contracted, so |E(H')| < |E(H)|. M lies in both strata, so sigma(H') = sigma(H). QED
 *Second statement of the table:* if H is lensless and H' is a proper minor, then c(sigma(H')) <= |E(H')| < |E(H)| = c(sigma(H)).

This replaces a combinatorial search for the right edge. For H = G5 it gives: contract x, and N(2) remains.

## 2. Two operations

Let i be a boundary interval of the strip. All operations are made on whole orbits.

*White i*, between neighbouring boundary vertices p, q (q may be a translate of p). For a class pi let T_i pi be the class of G_pi + e, where e is a new edge pq drawn along i. On responses: L -> L + cE_pq.
*Black i*, with vertex v. Let T_i pi be the class of G_pi with a spike: the old v becomes an interior vertex w, joined to a new boundary vertex v by an edge e. On symbols this is elimination of w from a block L_ww(z) - c, which is invertible uniformly in z since -L_ww(z) >= 0. So it is continuous in the entrywise topology on X (NOTE3 Section 0) and in c > 0.

 **(T1)** If sigma(H) = pi, then adding e to H gives a network of class T_i pi. (A response of H is in C_pi = Resp(G_pi); apply the operation to it.)
 **(T2)** pi <= pi' implies T_i pi <= T_i pi'. (If M_k -> M with M_k in C_pi', M in C_pi, apply the operation with a fixed c; then use NOTE4 Cor. 18(i).)
 **(T3)** pi <= T_i pi, and c(T_i pi) <= c(pi) + 1. So T_i pi = pi or c(T_i pi) = c(pi) + 1. (Delete, resp. contract, e.)

*Pendant operation.* Suppose G_tau has a boundary vertex v of degree 1 whose edge e goes to a boundary vertex u, and let rho = sigma(G_tau - e). For pi <= rho put P pi = sigma(K + e), where K is a lensless minor of G_tau - e of class pi. K exists: pi is the class of some minor (NOTE4 Theorem 17), and Lemma 21 applies to it. K + e is a minor of G_tau. As Resp(K) = C_pi, Resp(K + e) = {M + cE_vu : M in C_pi, c > 0}, which does not depend on K. (T1) (for minors H of G_tau - e), (T2) and (T3) hold for P with the same proofs.

## 3. Theorem 22

**Theorem 22.** (Under (H) [R5].) If sigma < tau, there are classes sigma = pi_0 < pi_1 < ... < pi_r = tau with c(pi_{j+1}) = c(pi_j) + 1.

Proof. Induction on c(tau), and for fixed tau on c(tau) - c(sigma). We may assume c(tau) - c(sigma) >= 2. It is enough to find nu with sigma <= nu < tau, c(nu) = c(tau) - 1 (*coatom*; then use induction on c(tau)), or nu with sigma < nu <= tau, c(nu) = c(sigma) + 1 (*atom*; then use the second induction).
 By NOTE4 Theorem 17 and Lemma 21 there is a **lensless minor H of G_tau with sigma(H) = sigma**. So |E(H)| = c(sigma). Let F_0 be the contracted forest.

 *Step 0: a boundary vertex v is isolated in sigma but not in tau.* An atom exists. In H the vertex v has no edges: its component contains no other boundary vertex and no essential cycle, so its edges do not affect the response, and a lensless graph has the fewest edges among networks of its class. Let A be the tree of F_0 containing v (perhaps just v). As v is not isolated in tau, in the cover some path of G_tau leads from v to another boundary point (another vertex or a translate of v). Follow it from its last visit to A until it first meets a vertex y that lies in another tree of F_0 which is not dropped in forming H, or returns to a translate of A. In between it passes only through dropped, hence interior, vertices.
  [R2] *Precisely.* A is a tree, so its lifts are disjoint copies of it. Let A~ be the lift that contains the starting point of the path. Trim the path at its last visit to A~, so that it starts in A~ and never comes back to A~. Stop it at the first vertex after that which lies in a different lift of A or in a lift of another retained tree, that is, a tree of F_0 that is not A and is not dropped in forming H. There is such a vertex: the far end of the path is a boundary point other than the starting one, so it is a translate of v, in a different lift of A, or another boundary vertex, whose tree is retained and is not A. So exactly one of the two cases below occurs. Each vertex of G_tau lies in one tree of F_0, so the vertices strictly in between lie in dropped trees.
  - If it meets y (fixed after review: the path is simple in the cover, but its image on the cylinder may visit two translates of one dropped vertex): let S be the image on the cylinder of A and of the path without its last edge; S is connected. If S contains an essential cycle, contract a spanning tree of S containing A, keep one edge closing an essential cycle and delete the rest: this is H plus an essential loop at v, so v is not isolated. Otherwise contract a spanning tree of S containing A, keep the last edge of the path, delete all other edges at the dropped vertices and A. The result is H plus one edge from v to y. As y is joined to the boundary, v is not isolated.
  - If it returns to a translate of A: A and the dropped vertices on the path span a connected graph with an essential cycle. Contract a spanning tree of it containing A, keep one further edge that closes an essential cycle, delete the rest. The result is H plus an essential loop edge at v, and again L_vv is not 0.
  Either way we get a minor H+ of G_tau with one edge more than H, of which H is a minor. So sigma <= nu := sigma(H+) <= tau, nu != sigma, and c(nu) <= c(sigma) + 1. This is an atom.
 If v is isolated in tau, it is isolated in sigma (limits of zero rows); drop it. So assume from now on that G_tau has no isolated vertices.

 *Step 1: G_tau has no II wire and no I-I crossing.* It has an edge, so it is the grid N(m), m >= 1, with 2n >= 2 I wires (end of the proof of NOTE1 Theorem 1). H differs from it in some edge, so H is a minor of a graph K obtained by removing one edge. (No component floats off when one edge is removed, and for m = 1 contraction is not allowed, all edges joining two boundary vertices.) Removing an edge smooths the crossing of a I wire l with a loop. Afterwards l runs once round the cylinder in place of that loop, in one of the two directions. In the cover it crosses each of the other m-1 loops once, each lift of another I wire at most once, and no translate of itself. So K is lensless with 2nm - 1 edges, and nu = sigma(K) is a coatom.

 *Step 2: otherwise* take G_tau canonical. By NOTE1 Lemma 3 there is a triangular face at some boundary interval i.

 (W) *i white.* The triangle belongs to an edge e = pq between boundary vertices, and rho := sigma(G_tau - e) has c(rho) = c(tau) - 1, as G_tau - e is lensless (NOTE1 Section 4). In H the edge e is not contracted.
  - e deleted: H is a minor of G_tau - e, so sigma <= rho, a coatom.
  - e kept: H = H_1 + e with H_1 a minor of G_tau - e. Put sigma_1 = sigma(H_1) <= rho. By (T1) sigma = T_i sigma_1 and tau = T_i rho, so sigma_1 != rho. By induction on c(tau) there is nu' with sigma_1 <= nu' < rho, c(nu') = c(rho) - 1. By (T2) sigma <= T_i nu' <= tau. By (T3) either c(T_i nu') = c(tau) - 1, and T_i nu' is a coatom; or T_i nu' = nu', and then sigma <= nu' <= rho, and rho is a coatom. **(+)**
 (B1) *i black, e = vu with u a boundary vertex.* v has degree 1 and rho := sigma(G_tau - e) has c(rho) = c(tau) - 1 (NOTE1 Section 4). Contraction of e is not allowed. Deleted: sigma <= rho. Kept: argue as in (+), with P in place of T_i.
 (B2) *i black, e = vw with w interior.* v has degree 1. rho := sigma(G_tau / e) has c(rho) = c(tau) - 1 (NOTE1 Section 4) and tau = T_i rho.
  - e contracted: H is a minor of G_tau / e, so sigma <= rho.
  - e deleted: then v is isolated in H, so in sigma. As v is not isolated in tau, Step 0 gives an atom.
  - e kept, and the tree of F_0 containing w has no boundary vertex: H/e is a minor of G_tau / e, and H is H/e with a spike at v. Argue as in (+).
  - e kept, and the tree of F_0 containing w contains a boundary vertex u. (Here H/e would identify v and u, and (+) is not available.) In H the vertex v has one edge, to u. Let f be an edge of the path from w to u in this tree. Let K be the minor formed like H, but with f kept instead of contracted. The tree falls into two, one containing w and no boundary vertex, now an interior vertex w*, the other containing u. H = K/f, so sigma <= sigma(K) <= tau and c(sigma(K)) <= |E(H)| + 1 = c(sigma) + 1. If sigma(K) != sigma, it is an atom.
    Suppose sigma(K) = sigma. Whether L_vj is 0 depends only on the class (NOTE1 Lemma 1), so in K, as in H, v is joined by paths with interior intermediate vertices to one lift of u only, and not to translates of v. So the part J of K consisting of e, f, w* and all interior vertices joined to w* by interior paths, with their edges, touches the boundary only at v and at one lift of u, and contains no essential cycle. Hence Resp(K) = {L_R + cE_vu}, with R the rest of K and c > 0 the conductance of J between v and u. Contracting e keeps this shape: Resp(K/e) consists of the L_R + c'E_vu, with c' > 0 because of f, and scaling the conductances of J gives every c' > 0. So K and K/e have a common response, and sigma(K/e) = sigma. The contraction of e in K joins v to a tree without boundary vertex, so K/e is a minor of G_tau / e. So sigma <= rho, a coatom. QED

**Corollary 23.** (Under (H) [R5].) tau covers sigma iff sigma = sigma(K) for a lensless minor K of G_tau with |E(K)| = |E(G_tau)| - 1. In particular tau covers at most 2c(tau) classes. For sigma < tau all maximal chains between them have length c(tau) - c(sigma).
Proof. If tau covers sigma, then c(sigma) = c(tau) - 1 by Theorem 22, and the lensless minor of class sigma has that many edges. The converse is clear. Each edge can be deleted or contracted. QED

**Proposition 24 (not Eulerian).** (Under (H) [R5].) Take one boundary vertex a in all, and H_1: a - w with an essential loop edge l at w. Its class tau has c = 2. Its proper minors are: a isolated (delete a-w; or delete l, since a pendant edge carries nothing), and an essential loop edge at a (contract a-w). Contracting l is not allowed. So [isolated, tau] has exactly three elements, one of them in the middle. An Eulerian poset has exactly two in the middle of an interval of length 2.
 (H_1 is lensless: from L_aa(z) = -c l|1-z|^2/(c + l|1-z|^2), a non-constant rational function of |1-z|^2, it is not the class of a single loop edge or of an isolated vertex, which are the only smaller ones.)
 *Reason.* The missing middle element is a joined to a grounded ring (l -> infinity). It exists among all matrices, not in X (NOTE4 Cor. 18(iii)). HEURISTIC: adding such grounded networks might restore thinness. Not studied.

*Hand checks.* (1) H_1: deleting l lowers c by 2, and Step 0 inserts the loop at a. (2) A star with centre w and four boundary leaves v, u1, u2, u3 in the disc: deleting v-w gives c = 3, but in a star with three leaves it lowers c by 2; the atom is a triangle with one edge removed. (3) N(2), n = 1: every single removal gives c = 3.

## 4. The rank order: what is missing

The question is whether f_sigma <= f_tau for all cuts implies sigma <= tau (the converse is NOTE3 Cor. 14(ii)). Not decided. HEURISTIC plan, following the lifting property of Bruhat order, with W = 2f + eps:
 - At an interval i with neighbours s-, s+ the value W(i,t) is min(W(s-,t), W(s+,t)) + 1 if the two wires at i cross or are the same wire, and max(...) - 1 otherwise. Both rules are monotone, so one can compare s_i sigma or sigma with rho.
 - If v is isolated in sigma but not in tau, W of "tau with v isolated" is the least sum over chains with free jumps s- to s+, which is monotone as well.
 *Obstacle 1:* a black triangle of tau with w interior, while in sigma v hangs on a boundary vertex u. Then s_i sigma would identify two boundary vertices, and leaves X. In the disc cactus networks (Lam) take care of this; in the annulus there is no such theory here (a vertex could also be identified with its own translate, i.e. grounded).
 *Obstacle 2:* the base case tau = N(m): that every sigma with f_sigma <= f_N(m) is the class of a minor of N(m).
 No counterexample was found in the few cases with n = 1 tried by hand.

## 5. Failed or dropped
- Lemma 21 by opening a lens at a corner: for a lens R whose corner z has translates T^jz and T^-jz both in R, the rerouting argument for curves fails. Replaced by the escape argument (fibres that are not compact).
- Theorem 22 by smoothing the crossing of g with the nearest wire that crosses both g and h (wires at i): if that wire is a translate of g, the smoothing can create a grounded ring, or fail to be lensless. Replaced by atoms (Step 0).
- Suspected counterexample: X leaves out the grounded networks, as type D sits in type B, where the induced order is not graded by the type B length. It does not occur here: Step 0 always gives an ungrounded atom.

## 6. Prior art on closures and cells (2026-12-28; 8 standard web searches, one paper opened as PDF, one as HTML)
- **Disc.** Lam, arXiv:1402.6261: compactification by cactus networks, cells indexed by matchings, closures given by the uncrossing order, dual to a subposet of affine Bruhat order (abstract and search text). Lam, arXiv:1406.5671 (read as HTML): "The poset P_n is graded with rank function given by c(tau)"; Theorem 1: Eulerian; this is about P̂_n (uncrossing order with a minimum added, including cactus networks), not only response matrices. Inference (reviewer's, unchecked): gluing of boundary points persists under further degeneration, so every interval between response-matrix classes is an interval of P_n and hence Eulerian; this also settles Alman-Lian-Tran Conj. 3.3.1 (see the added line below). **Alman-Lian-Tran, arXiv:1309.2697** (statements only, added after review): for circular planar response matrices, closures are unions of cells by deletion/contraction (Prop. 3.1.2, Thm 3.1.3), covers are single-edge operations (Prop. 3.2.1), the order is graded by number of edges (Thm 3.2.4) and thin (Lemma 3.3.2). These are the disc versions of NOTE4 Thm 17, Cor. 23 and Thm 22, and the contrast to Prop. 24; Theorem 22 is their annular analogue. Hersh-Kenyon, arXiv:1803.06217: shellable, CW poset (search text only). Theorem 22 is the annular analogue of the graded statement and must credit these. In the disc "affine" refers to the period 2n of the circle, not to an annulus.
- Added 2026-12-28 (see NOTE7 Section 7): Alman-Lian-Tran Conj. 3.3.1 (EP_n is Eulerian) is settled by Lam, arXiv:1406.5671, Theorem 1, because EP_n is an interval of the uncrossing order (Alman-Lian-Tran, p. 16). So the inference above holds.
- **Annulus, oriented networks (closest).** Lam-Pylyavskyy, arXiv:1008.1949, Theorems 8.4, 8.5 and 8.12 (read; Thm 8.12: the wiring of a positive network determines its cell, the closest model for the class of a network; Thm 8.10 is about which matrices networks represent, not cells): the totally nonnegative rational unipotent loop group is a disjoint union of "whirl-curl-Bruhat cells", indexed by a, b >= 0 and an affine permutation, each in bijection with an "open-closed cell" by ordering radii. Same shape as (5') and older; cite it as a model. A text search of the paper finds no statement on closures or grading of these cells. Response matrices are not treated there.
- Gekhtman-Shapiro-Vainshtein, arXiv:0901.0020: Poisson structures for directed networks in an annulus; search text quotes "we do not address this issue for networks in an annulus" about total positivity. No cells or closures found. Paper not opened.
- Kenyon, arXiv:1203.1256 p. 39 (NOTE3 Section 5): structure of the space of response matrices unknown "even for the annulus". Kenyon-Wilson, arXiv:1411.7425: circular planar only (search text).
- No source found with closures of strata, a closure order or a grading for response matrices of annular networks. LIMITS: short search; 1402.6261, 1803.06217, 1411.7425, 0901.0020 not opened; LP "Total positivity in loop groups I" (arXiv:0812.0840, section 8, source of the cells) not opened; citing papers, theses, MathSciNet not searched.

## 7. Where an error is most likely
- Lemma 21: that Lemma B may be used with a constant sequence of responses, and that the turns of NOTE2 Lemma 5 return to the same graph.
- Step 0: the choice of the new forest, when the path runs through dropped components.
- (B2), last case: the shape L_R + cE_vu for K and K/e.
- (T1) and (T2) for black i (continuity of the spike), and P being independent of K.
- Inherited: NOTE4 Theorem 17 and all it uses; GPT Sol (a different model family) reviewed NOTE2-NOTE4 before the repair (NOTE2 holds with fixes, NOTE3 and NOTE4 hold). NOTE1 Section 4 for lenslessness of G_tau - e and G_tau / e.
- No error was found in NOTE.md-NOTE4.md in this round; they were used, not re-reviewed.
- Owed, not written or run: a computer check of Theorem 22 on small classes (n <= 2).
