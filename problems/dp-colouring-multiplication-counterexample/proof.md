# (a,1)-DP-colourable does not imply (2a,2)-DP-colourable, for every a >= 3

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Not peer reviewed. The Theorem is also proved in Lean, with the case a = 2 done differently (see lean/README.md). Novelty and priority are not established. For large a the answer also follows from Hu–Li's method (PRIOR-ART.md).

**Definitions** (as in arXiv 1910.03416v4). All graphs are finite and simple. A cover (L,H) of a graph G consists of disjoint sets L(v), the fibres, one for each vertex v, which partition V(H) and are independent in H. Between L(u) and L(v) the graph H has no edges if uv is not an edge of G, and a matching (possibly partial or empty) if it is. The cover is a-fold if every fibre has a elements. A b-fold colouring is an independent set of H with b elements in every fibre, and G is (a,b)-DP-colourable if every a-fold cover of G has a b-fold colouring. Elements of fibres are called colours. A path or a vertex y "kills" a choice of colours at x and w if that choice does not extend to it.

**Theorem.** For every a >= 3 there is a finite simple graph G_a that is (a,1)-DP-colourable but not (2a,2)-DP-colourable. For a <= 2, (a,1)-DP-colourable implies (at,t)-DP-colourable for all t. So the answer to Question 4 of arXiv 1910.03416v4 is NO, already for (3,1) and t = 2, with a graph on 121 vertices.

## The gadget H
H = generalised theta graph theta(2,2,3,3): branch vertices x, w; vertices y1, y2 each adjacent to x and w; paths x-u1-v1-w and x-u2-v2-w. So 8 vertices, 10 edges. Put f(x)=f(w)=3 and f=2 on the six degree-2 vertices.

**Lemma 1.** For every cover of H with |L(v)| >= f(v) there is a 1-fold colouring.
Proof. Shrink fibres to size f(v). There are 9 pairs (c,d) in L(x) x L(w).
- y with list {1,2} cannot be coloured only if c and d are matched to different elements of {1,2}. The matched partner of 1 and of 2 on each side is unique, so this is at most 2 pairs.
- Path x-u-v-w cannot be coloured only if c removes one colour of u, d removes one colour of v, and the two colours left are matched to each other. (If u or v keeps both colours, or the left colours are unmatched, colouring is possible.) The colour i left on u determines c (partner of the other colour of u), then the colour left on v (partner of i), then d. So at most 2 pairs.
Four paths kill at most 8 < 9 pairs; a surviving pair extends. QED

**Lemma 2.** H has a cover with |L(v)| = 2f(v) and no 2-fold colouring.
Proof. L(x)={1,...,6}, L(w)={A,...,F}, lists {i1,..,i4} elsewhere. Four partial bijections L(x)->L(w):
- alpha: 1C 2A 3B 4D   (path x-u1-v1-w)
- beta:  2D 3A 4B 6E   (path x-u2-v2-w)
- s3:    3A 4B 5F 6E   (y1)
- s4:    1C 2D 5E 6F   (y2)

For y1, y2: the i-th colour of y is matched to the i-th pair (c, s(c)) at both ends. For the paths: i-th colour of u matched to c, i-th of u to i-th of v (so the u_i-v_i matching is perfect), i-th of v to alpha(c) (beta(c)).
Let S in L(x), T in L(w) be the chosen 2-sets.
- y fails iff |s(S) u (T n im s)| >= 3 (fewer than 2 of 4 colours are left).
- A path fails iff alpha(S) n T is nonempty: u needs a 2-set U avoiding S, v needs a 2-set disjoint from U, hence exactly the complement of U, avoiding T; possible iff the traces of S and T on the 4 indices are disjoint.

So let N(S)=alpha(S) u beta(S). T survives both paths iff T is inside R(S) = {A..F} minus N(S). It remains that every such T is killed by y1 or y2. Exact test: y with bijection s kills T iff |s(S) u (T n im s)| >= 3; this also covers S n dom s = empty (then s(S) is empty and T would need 3 elements, so y never kills). Equivalent prose: with e3={1,2}, e4={3,4} the sets missed by s3, s4: s kills T if T is a 2-subset of im s other than s(S), or T has one element in im s outside s(S), when |S n dom s|=2 (equivalently: T meets im s minus s(S)); if S n dom s={c}, s kills exactly the 2-subsets of im s minus s(c).

| S | R(S) | killed because |
|---|---|---|
| 12 | BEF | y2: all T meeting {E,F} |
| 13 | DEF | y2: 2-subsets of {D,E,F} |
| 14 | AEF | y1: 2-subsets of {A,E,F} |
| 15 | ABDEF | y2: T meeting {D,F}; y1: 2-subsets of {A,B,E} |
| 16 | ABDF | y2: T meeting {D,E}; y1: 2-subsets of {A,B,F} |
| 23 | CEF | y2: 2-subsets of {C,E,F} |
| 24 | CEF | y2: 2-subsets of {C,E,F} |
| 25 | BCEF | y2: T meeting {C,F}; y1: 2-subsets of {A,B,E} |
| 26 | BCF | y2: T meeting {C,E}; y1: 2-subsets of {A,B,F} |
| 34 | CEF | y1: T meeting {E,F} |
| 35 | CDEF | y1: T meeting {B,E}; y2: 2-subsets of {C,D,F} |
| 36 | CDF | y1: T meeting {B,F}; y2: 2-subsets of {C,D,E} |
| 45 | ACEF | y1: T meeting {A,E}; y2: 2-subsets of {C,D,F} |
| 46 | ACF | y1: T meeting {A,F}; y2: 2-subsets of {C,D,E} |
| 56 | ABCDF | y1: T meeting {A,B}; y2: T meeting {C,D} |

(In row 56 only F is left, so no 2-set T survives.) QED. `checks/check.py` confirms all 225 pairs (S,T) by brute force on the explicit cover.

## From H to G_a
Let n = a-2 >= 1 and Z={z_1,...,z_n} independent. For each function P assigning to each z_i a 2-subset P_i of {1,...,2a}, take a disjoint copy H_P of H; join each of its six degree-2 vertices to all of z_1,...,z_{a-2} and x, w to z_1,...,z_{a-3} (none if a=3). G_a has (a-2)+8*C(2a,2)^(a-2) vertices; G_3 has 1+8*15=121.

**(a,1)-DP-colourable.** Given an a-fold cover, colour Z arbitrarily. Each vertex of a copy loses at most one colour per neighbour in Z, so degree-2 vertices keep at least 2 and x, w at least 3 colours. Apply Lemma 1 in each copy (copies are not joined to each other).

**Not (2a,2)-DP-colourable.** Every z_i gets fibre {1,...,2a}. In H_P the fibre of a degree-2 vertex is 4 core colours plus pairs Q_1,...,Q_{a-2} (4+2(a-2)=2a), that of x, w is 6 core colours plus Q_1,...,Q_{a-3} (6+2(a-3)=2a). Core colours carry the cover of Lemma 2. The cover edge between z_i and a vertex v of H_P matches the two colours of P_i to the pair Q_i of v; no other cover edges. A 2-fold colouring picks 2-sets P_i on the z_i; in the copy H_P all colours in the Q_i are then blocked, so the copy is coloured from core colours, contradicting Lemma 2. QED

## a <= 2
(1,1)-DP-colourable means edgeless. A cycle is not (2,1)-DP-colourable (CITED: chi_DP(C_n)=3 for every n >= 3, arXiv 1910.03416v4, Introduction) and the property passes to subgraphs, so a (2,1)-DP-colourable graph is a forest, and forests are (2t,t)-DP-colourable greedily, each vertex seeing one earlier neighbour. QED

## Not covered
No claim for t >= 3 in the counterexample, for b >= 2 (for instance (5,2) to (10,4)), or that 121 vertices is minimal.
