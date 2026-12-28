# Bipartite graphs of diameter at most 4 in triangle-free graphs

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The conjecture is [proved in Lean](lean/README.md), with some steps done differently. Not peer reviewed. Novelty and priority are not established.

This proves Conjecture 3 of Grzesik, Győri, Salia and Tompkins, "Subgraph densities in K_r-free graphs", EJC 30(1) (2023), P1.51 (the case r = 3 of Conjecture 2 in arXiv 2205.13455v1): if H is bipartite with diameter at most 4, then ex(n,H,K_3) is asymptotically attained by a complete bipartite graph. For H of radius at most 2 this was already known (their Theorem 4).

Plan: Theorem 1 bounds the homomorphisms from H by those from a double star with the same colour classes, in any host graph. Lemma 2 bounds double stars in triangle-free graphs. Theorem 3 combines them.

Notation. Graphs are finite and simple. hom(H,G) counts homomorphisms, N(S) is the common neighbourhood of a set S,
N(v) = N({v}), d(v) = |N(v)|. For p, q >= 1 let D(p,q) be the double star: an edge xy, with p-1 further
leaves attached to y and q-1 further leaves attached to x. Its colour classes have sizes p (containing x) and q
(containing y), and

  hom(D(p,q), G) = sum over ordered pairs (u,v), uv in E(G), of d(v)^(p-1) d(u)^(q-1).      (0)

## Theorem 1 (comparison with a double star; G arbitrary)

Let H be a connected bipartite graph with colour classes X, Y, |X| = p >= q = |Y| >= 1, such that every x in X and
y in Y are at distance at most 3. (This holds if diam H <= 4, because such distances are odd.) Then for EVERY graph G,

  hom(H,G) <= hom(D(p,q), G).

### Proof
If hom(H,G) = 0 there is nothing to prove. Let phi be a uniformly random homomorphism H -> G, so
Ent(phi) = log hom(H,G). For nonempty S in Y, and for nonempty T in X, that have a common neighbour in H, put

  F(S) = E log |N(phi(S))|,   K(T) = E log |N(phi(T))|.

These are finite, since phi of a common neighbour lies in the set. Both are monotone: S subset S' gives F(S) >= F(S').
Write F(y), K(x) for singletons.

**Step 0 (exploration bound).** Take an ordering of V(H) starting with an edge x0 y0 in which every later vertex v has a
nonempty set P_v of earlier neighbours. Given the images of earlier vertices, phi(v) lies in N(phi(P_v)). By the chain rule,

  Ent(phi) <= Ent(phi(x0),phi(y0)) + sum_{x in X, x != x0} F(P_x) + sum_{y in Y, y != y0} K(P_y).      (1)

The ordering may depend on F and K, as these are fixed numbers.

**Step 1 (the ordering).** Claim: there is such an ordering with

  sum_{x != x0} F(P_x) + sum_{y != y0} K(P_y) <= (p-1) F(y0) + (q-1) K(x0).      (2)

Let a = max_{x in X} F(N(x)), attained at x*, and S* = N(x*). For y in S* let
s_y = F(y), and t_y = max{K(x) : x in N(y)}. By monotonicity s_y >= F(S*) = a.
Choose y0 in S* maximising s_y + t_y, choose x0 in N(y0) with K(x0) = t_{y0}, and write s = s_{y0}, t = t_{y0}.
Explore as follows.

 (i) x0, y0.
 (ii) x*, if x* != x0, from y0. Cost <= F(y0) = s. Put e = 1 if x* != x0, otherwise e = 0.
 (iii) The |S*|-1 vertices of S* \ {y0}, from x*. Each costs <= K(x*) <= t, as x* is a neighbour of y0.
 (iv) The vertices y of Y \ S*, one by one. As dist(x*,y) <= 3 there is a path x*, y', c, y, with y' in S*, c in X.
   Fix one such (y',c) for each y. If c is not explored yet, explore c (cost <= F(y') = s_{y'}) and then y
   (cost <= K(c) <= t_{y'}). Together this costs <= s_{y'} + t_{y'} <= s + t. Call such y fresh. If c is already
   explored, just explore y, at cost <= K(c) <= t_{y'} <= s + t - s_{y'} <= s + t - a. Call such y old.
 (v) The remaining vertices of X. All their neighbours are explored, so each costs F(N(x)) <= a.

Let f, o be the numbers of fresh and old vertices, and R the number of vertices in (v). Then
q - 1 = (|S*|-1) + f + o and p - 1 = e + f + R. The total cost is at most

  e s + (|S*|-1) t + f (s+t) + o (s+t-a) + R a = (p-1) s + (q-1) t + (o - R)(s - a).

It remains to see (o - R)(s - a) <= 0. We have s >= a. If |S*| = 1 then S* = {y0} and s = F(y0) = F(S*) = a. If |S*| >= 2,
then o - R = (q - |S*| - f) - (p - 1 - e - f) = (q - p) + (1 + e - |S*|) <= 0, since p >= q and e <= 1. This proves (2).

**Step 2.** Let (U,V) = (phi(x0),phi(y0)), a random ordered pair with UV in E(G), and
w(u,v) = d(v)^(p-1) d(u)^(q-1). By definition (p-1)F(y0) + (q-1)K(x0) = E log w(U,V). By (1), (2) and Gibbs' inequality,

  log hom(H,G) <= Ent(U,V) + E log w(U,V) <= log sum_{(u,v)} w(u,v) = log hom(D(p,q),G).   QED

## Lemma 2 (double stars in triangle-free graphs)
Let G be triangle-free on n vertices, p, q >= 1, m = p+q, and
M(p,q) = max_{0<=z<=1} ( z^p (1-z)^q + z^q (1-z)^p ). Then hom(D(p,q),G) <= M(p,q) n^m.

Proof. Group the two orders of each edge uv in (0). With i = d(u), j = d(v), the contribution is
i^(q-1) j^(p-1) + i^(p-1) j^(q-1) = (1/i + 1/j) (i^q j^p + i^p j^q)/(i+j) <= (1/i+1/j) M(p,q) (i+j)^(m-1),
the last step by z = i/(i+j). Adjacent vertices have disjoint neighbourhoods, so i+j <= n. Finally,
sum_{uv in E} (1/d(u)+1/d(v)) counts each non-isolated vertex once, so it is at most n. QED

## Theorem 3 (Conjecture 3)
Let H be a bipartite graph with diameter at most 4 (distance between components is infinite, so H is connected; H = K_1 is trivial), with colour classes of sizes p, q, and m = p+q >= 2. Then every
triangle-free G on n vertices has hom(H,G) <= M(p,q) n^m, and

  ex(n,H,K_3) = (M(p,q)/|Aut H| + o(1)) n^m,

attained asymptotically by the complete bipartite graph with parts floor(zn), n - floor(zn), where z attains M(p,q).

Proof. By symmetry p >= q, and H satisfies the hypothesis of Theorem 1. The upper bound is Theorem 1 plus Lemma 2; the number of
copies is the number of injective homomorphisms over |Aut H|. Conversely K_{A,B} has exactly A^p B^q + A^q B^p
homomorphisms from the connected graph H (the two placements of the colour classes), of which all but O(n^(m-1)) are injective. QED

(m = 1 is trivial.)

## Scope and credit
- Copies are subgraphs, not necessarily induced: a copy of H in G may have extra host edges. ex(n,H,K_3) counts such copies.
- From homomorphisms to copies: for fixed m, colliding maps number at most C(m,2) n^{m-1}; each copy has |Aut H| labellings; the two placements of H in K_{A,B} give the leading term, rounding costs O(n^{m-1}). A balanced split maximises the polynomial when p = q; for p != q the optimal split may be unbalanced (e.g. K_{1,4}), but need not be (e.g. K_{1,2}, K_{1,3}).
- Theorem 1 for H of radius at most 2: the proof of Theorem 4 in the source paper already compares H with a double star, up to lower-order terms, using Muirhead's inequality. For trees of diameter 4 on 7 vertices, all five comparisons with the double star with the same colour classes are credited to Sidorenko (1985, 1994) and Leontovich (1989) in the 7-vertex table of arXiv 2305.16542. More generally, Sidorenko (1994, Discrete Math. 131, Theorem 2.1, read in full 28 Dec 2026) gives Theorem 1 for every tree of diameter at most 4, hence for every H of radius at most 2; it does not state Theorem 1, and we found no way to obtain radius 3 or 4 from it.
- Lemma 2 is proved here in full but is not claimed as new. Győri, Wang and Woolfson (arXiv 2109.01536, Theorems 1-3) give the corresponding extremality for copies of double stars. A public note by B. Stone (blakestone-x/math, 22 December 2026) proves a stronger statement in density form by the same reciprocal-degree identity.
- The February 2026 survey (EJC, doi 10.37236/14563; arXiv 2506.03418), Conjecture 6.1, omits "asymptotically" and is a different statement. It is not settled here.
- Diameter at most 4 is used in Theorem 1, Step (iv): distances between opposite sides are odd, so at most 3.

## Remarks
- The proof uses triangle-freeness only in Lemma 2 (i+j <= n).
- The hypothesis cannot be relaxed to diameter 5: the Győri-Pach-Simonovits tree, two stars with sufficiently many leaves whose centres are joined by a path of length 3, has diameter 5 and fails (CITED, Example 1 of 2309.12866v1). In the proof, step (iv) breaks: a y at distance 5 from x*.
- "Asymptotically" is all that is proved. Exact extremality for large n is not claimed.
