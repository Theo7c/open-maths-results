# Delaunay triangulations in R^4 can have order Delta^5 edges
*Work in progress, 29 December 2026. AI-written and AI-reviewed; no human has checked it. No claim of novelty: see [prior art](PRIOR-ART.md) and [provenance](PROVENANCE.md).*

## Statement
The *spread* Delta of a finite set is its largest distance divided by its smallest. Two points of the set form a *Delaunay edge* if some sphere through both has no point of the set inside. Below, all other points are strictly outside, so the edge is in every Delaunay triangulation, however ties are broken. Complexity (the number of faces) is at least the number of edges.

**Conjecture (CITED: J. Erickson, arXiv cs/0110030, section 2.1).** "the Delaunay triangulation of any d-dimensional point set with spread Delta has complexity O(Delta^d)".

**Theorem (PROVED).** For every real r >= 4 there is a finite set in R^4 with Delta <= 1.1 r and at least 0.05 r^5 Delaunay edges, so at least 0.03 Delta^5.

**Corollary (PROVED).** The conjecture is false for d = 4. For each fixed d >= 3 the same method gives order Delta^(2d-3) edges, so it is false for every d >= 4.

Delta is unbounded here: n points of spread Delta in R^4 satisfy n <= (2 Delta + 1)^4 (disjoint balls), and n^2/2 >= 0.05 r^5. So no constant C gives 0.03 Delta^5 <= C Delta^4 throughout.

## Parameters, in order of choice
1. r.
2. The finite point set on the sphere (step 1).
3. Tiny angles eps_1 < ... < eps_M (one list per slice), with eps_M as small as needed in terms of r, and
   (E) eps_i > 12 r^2 eps_(i-1).
   Choose eps_M first, then go down.
4. W, depending on 1-3.
5. eta > 0, depending on 1-4.

Nothing depends on a later choice.

## Step 1: points on a sphere
Let S be the sphere of radius r about 0 in R^4. Write y = (y', y4), y' in R^3. For integers k >= 0 put t_k = pi/3 + 2k/r while t_k <= 2 pi/3. This gives at least pi r/6 values. The *slice* k is the 2-sphere {y in S : y4 = r cos t_k}, with radius rho = r sin t_k, so (sqrt3/2) r <= rho <= r.

A maximal 2-separated subset of a slice has at least rho^2 points: caps of chord radius 2 have area 4 pi and must cover area 4 pi rho^2. Keep 2M of them, M = floor(rho^2/2) >= 3r^2/8 - 1 >= 5r^2/16 (as r >= 4). Call M of them Q and the others P_1, ..., P_M. Leave Q fixed. Move P_i along S by increasing its polar angle from t_k to t_k + eps_i, keeping the direction of its y' part.

**Separation.** In one slice distances were at least 2. Points whose polar angles differ by a are at least 2r sin(a/2) apart, and 2r sin(1/r) >= 1.97 for r >= 4. So for eps_M small, all distances are at least 1.95.

**Order.** List the points slice by slice, k increasing; inside a slice Q first, then P_1, ..., P_M. Call them x_1, ..., x_N.

## Step 2: a separating function
**Lemma.** Let q in Q and p = P_i lie in the same slice. There is an affine function m with m(q) = 0, m(p) > 0, and m(x) < 0 for every other point x listed before p.

*Proof.* Let v = q'/rho (a unit vector), D(y) = rho - <y', v>, H(y) = q4 - y4, c = H(p)/(2D(p)) and m = H - cD.

*Sizes.* A point x of the slice in its unmoved position has D(x) = |x - q|^2/(2 rho), which for x not q lies in [2/rho, 2 rho]. Moving P_j changes y' by at most r eps_j. That is where eps_M << 1/r^2 is needed: it is negligible against 2/rho, even though moving may increase the slice radius. So 1/rho <= D(P_j) <= 3 rho. Also H(P_j) = 2r sin(eps_j/2) sin(t_k + eps_j/2) lies in [r eps_j/2, r eps_j]. Hence H(p)/(6 rho) <= c <= rho H(p)/2.

Clearly m(q) = 0 and m(p) = H(p)/2 > 0. The other points before p:
- x in Q, x not q: H(x) = 0 and D(x) > 0, so m(x) = -c D(x) < 0.
- x = P_j with j < i: m(x) <= r eps_j - c/rho <= r eps_j - r eps_i/(12 rho^2) < 0, by (E) and rho <= r.
- x in an earlier slice: x4 - q4 >= 2r sin(1/r) (sqrt3/2) - r eps_M > 1.6, and D(x) >= rho - r >= -r. So m(x) <= -1.6 + cr <= -1.6 + r^3 eps_M/2 < 0. QED

## Step 3: push the points outwards
Choose W > 2 larger than 2 + 2|m(x_j)|/m(p) for all p, q, j, and larger than 2 + 2 m(p)/|m(x_j)| for all p, q and all x_j before p other than q. These are finitely many conditions. Put w_j = W^j and, for eta > 0,

  y_j = (1 + eta w_j) x_j.

**Claim.** For eta small, y_p y_q is a Delaunay edge of {y_1, ..., y_N} for every pair p in P, q in Q of the same slice.

*Proof.* Fix the pair (here p, q also denote the indices), with m from the Lemma. Put

  L(y) = |y_q|^2 + lam (m(y) - m(y_q)), lam = (|y_p|^2 - |y_q|^2)/(m(y_p) - m(y_q)).

As eta -> 0 the denominator tends to m(p) > 0 and lam -> 0. L is affine, so {|y|^2 = L(y)} is a sphere near S. It passes through y_p and y_q, and its outside is {|y|^2 > L(y)}. Since |y_j|^2 = r^2(1 + 2 eta w_j) + O(eta^2),

  |y_j|^2 - L(y_j) = 2 r^2 eta B_j + O(eta^2), B_j = (w_j - w_q) - (w_p - w_q) m(x_j)/m(p).

- If x_j comes after p: w_j >= W w_p, so B_j >= w_p (W - 1 - max|m|/m(p)) > 0.
- If x_j comes before p and is not q: m(x_j) < 0, w_j > 0 and w_p - w_q >= (W - 1) w_q. So B_j > w_q ((W - 1)|m(x_j)|/m(p) - 1) > 0.

There are finitely many triples (p, q, j), so one eta makes every |y_j|^2 - L(y_j) positive. QED

## Step 4: count
Each slice gives M^2 edges, so there are at least (pi r/6)(5r^2/16)^2 > 0.051 r^5. For eta small the diameter is at most 2.01 r and the least distance at least 1.94, so Delta <= 1.1 r. Finally 0.051/1.1^5 > 0.03. **QED (Theorem)**

**Other dimensions.** In R^d, d >= 3, slices are (d-2)-spheres. Choose a maximal 2-separated set on each slice, as in Step 1. Its chord-radius-2 caps cover the slice. Each cap has (d-2)-dimensional area bounded above by a constant depending only on d: its angular radius is 2 arcsin(1/rho), so its geodesic radius is at most pi for rho >= 1. The slice has area proportional to rho^(d-2), and rho >= (sqrt(3)/2) r. Thus the set has at least c_d r^(d-2) points. Steps 2 and 3 do not use the dimension. For r large (depending on d) this gives order r (r^(d-2))^2 = r^(2d-3) edges and Delta = O(r). The exponent 2d-3 exceeds d exactly when d > 3. At d = 3 it is Delta^3, in agreement with Erickson's theorem.

## Two loopholes closed (PROVED)
- **General position.** Move all points very slightly. In the formula for L use the new points; the sphere through the new y_p, y_q changes continuously, so the finitely many strict inequalities survive. A generic small move therefore gives a set in general position with all these edges.
- **Dense sets.** Add all z in 2Z^4 with r + 2 <= |z| <= 2r. They are strictly outside S, so strictly outside all the spheres above once eta is small, and at least 1.94 from every other point. Spread is still O(r), and for large r the number n of points has order r^4. So the set is dense (Delta = O(n^(1/4))) and has at least a constant times n^(5/4) Delaunay edges. It has a large hole; nothing is claimed about sets without one.

## Relation to the author's remarks
- Erickson also says, without printed proof, that his methods "almost certainly imply" O(Delta^d) edges in R^d. The Theorem contradicts this for d >= 4. The earlier paper (cs/0103017) says its techniques "can show" O(Delta^(d+1)) edges. The construction contradicts that for d >= 5, but not for d = 4.
- His theorem in R^3 is not affected.
- HEURISTIC reason (from a reviewer): endpoints near a hyperplane number r^(d-2), which equals r only when d = 3.

## Not settled
The true maximum in R^4, the number of triangles and higher faces, and Erickson's other open questions (triangulations in R^3; hulls in R^4).
