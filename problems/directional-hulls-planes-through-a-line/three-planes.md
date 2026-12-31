# Three-plane directional hulls of finite sets are semialgebraic

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Not peer reviewed. The three-plane theorem below is [Lean-verified](lean/REPORT.md) ([replay log](lean/replay-log.txt)). Novelty and priority are not established.

Related prior work, not covering this case: Angulo and Garcia-Gutierrez, "The 2+1 convex hull of a finite set"
(arXiv:1806.08447v3; Adv. Calc. Var., doi 10.1515/acv-2023-0077) prove the hull of a finite set is semialgebraic when D is
one plane plus one line, and list the general-cone analogue as a conjecture "possibly not true in their full generality".

## Statement

**Theorem.** Let D ⊂ R^3 be the union of three distinct planes containing a common line, and K ⊂ R^3 finite, nonempty.
Then the functional hull conv_D K = {x : f(x) ≤ max_K f for all D-convex f: R^3→R} is semialgebraic, and is described by polynomials of degree at most 2.

So the sentence after Randomstrasse Conjecture 34 ("a concrete example of a non-semialgebraic D-convex hull is conjectured
to exist for any cone D consisting of three distinct planes in R^3 which all intersect in a line") is false for every such D,
and Meroni-Raita (arXiv:2509.07541v2) Question 1 has answer yes for three directions.
Not covered in this file: more than three directions (proved in [any-number-of-planes.md](any-number-of-planes.md)). Not covered anywhere: the first sentence of Conjecture 34 for other cones, and the lamination hull.

**Normalisation.** After a linear map the common line is the z-axis and D = D2 × R, where D2 = R e1 ∪ R e2 ∪ R e3 ⊂ R^2 and
e1+e2+e3 = 0 (three pairwise independent vectors can be rescaled to sum to 0), e1=(1,0), e2=(0,1).
π(p,z)=p. "D2-concave on X" means concave on every segment in X with direction in D2. A *D-line* is a line in R^2 with direction in D2.

**Setting.** Fix a closed triangle Q with sides in directions e1,e2,e3, rational vertices, and conv π(K) ⊂ int Q.
For M ≥ −min{z : (p,z)∈K} let W_M : Q → R be the infimum of all D2-concave u: Q→R with
u(π(k)) ≥ z_k for k∈K and u ≥ −M at the three vertices.
Every such u is ≥ −M on the sides, hence on Q. So W_M ≥ −M, W_M is D2-concave and is itself admissible.
The function equal to max z_k in int Q and −M on ∂Q is admissible, so W_M = −M on ∂Q and W_M ≤ max z_k.
Let Σ = union of the D-lines through the points of π(K) (at most 3|K| lines).

## Part A. W_M is quadratic on each cell of Σ

**Proposition A.** On each connected component C of int Q \ Σ, W_M is a polynomial of degree ≤ 2.

### Lattice problem
Let Λ_n = (1/n)Z^2; for n in a suitable infinite set the vertices of Q are in Λ_n, and then Q∩Λ_n is a triangular lattice triangle.
From here to Lemma 5, e_i means e_i/n. For each k let p_k^n be a nearest point of Λ_n to π(k); for n large these are distinct for distinct π(k) and lie in int Q. Let K_n be the set of them.
Let u=u_n be the pointwise least function on Q∩Λ_n that is concave on every lattice D-line, with
u(p_k^n) ≥ W_M(p_k^n), and u ≥ −M at the vertices. (The infimum of admissible functions is admissible.)
W_M restricted to Λ_n is admissible, so −M ≤ u_n ≤ W_M, and u_n = −M on ∂Q.

Put a_i(p) = 2u(p) − u(p+e_i) − u(p−e_i) whenever p±e_i ∈ Q. Then a_i ≥ 0.

(1) *If p ∈ int Q \ K_n then some a_i(p)=0.* Otherwise lowering u(p) slightly keeps every a_i ≥ 0 (the neighbours' a's only grow), contradicting minimality.
(2) *If p ∈ ∂Q is not a vertex, then a_i(p)=0 for i the direction of that side,* since u=−M there.

### Lemma 3
Let x_t = x_0 + t e1, 0≤t≤N, N≥2, be lattice points of Q such that, for 0<t<N, a_1(x_t)=0 and x_t ∈ int Q, and let this segment be maximal:
each end is in ∂Q or has a_1>0. Suppose no end is in K_n. Then on 0<t<N the pair (a_2,a_3)(x_t) does not depend on t, and a_2≡0 or a_3≡0.
The same holds with indices permuted.

*Proof.* A line through int Q in direction e1 misses the vertices of Q (through each vertex, the D-line that is not along a side meets Q only there).
So by (1) and (2) each end has a_2=0 or a_3=0 (defined and zero): an end in ∂Q lies on a side of direction e2 or e3; an interior end has a_1>0.
Write u_t=u(x_t)=u_0+st, A(t)=u(x_t+e2), B(t)=u(x_t−e2). Since −e3=e1+e2, x_t−e3 = x_{t+1}+e2 and x_t+e3 = x_{t−1}−e2, so
a_2(x_t)=2u_t−A(t)−B(t), a_3(x_t)=2u_t−A(t+1)−B(t−1), and A, B are concave as they are values of u at consecutive points of lattice D-lines in Q.

Case 1: a_2=0 at both ends. On [0,N], a_2(x_t) is convex (affine minus concave), ≥0, and zero at both ends, so it is 0.
Then A+B is affine with both concave, so A,B are affine on [0,N] with slopes α,β. For 0<t<N, a_3(x_t) = A(t)+B(t)−A(t+1)−B(t−1) = β−α, constant.

Case 1': a_3=0 at both ends. Same, exchanging e2 and e3.

Case 2: a_2(x_0)=0 and a_3(x_N)=0. Then A is defined and concave on [0,N+1] and B on [0,N−1].
From a_2(x_0)=0≤a_2(x_1): 2s ≥ [A(1)−A(0)]+[B(1)−B(0)].
From a_3(x_N)=0≤a_3(x_{N−1}): 2s ≤ [A(N+1)−A(N)]+[B(N−1)−B(N−2)].
By concavity the second right side is ≤ the first, so all are equal, A and B are affine, their slopes add to 2s, and a_2(x_t)=0 for t≤N−1, a_3(x_t)=0 for t≥1. Both vanish for 0<t<N.

Case 2': a_3(x_0)=0 and a_2(x_N)=0: exchange e2 and e3. ∎

### Lemma 4
Call p ∈ int Q∩Λ_n *free* if no D-line through p meets K_n. *At a free p at least two of a_1,a_2,a_3 vanish.*
*Proof.* By (1) some a_i(p)=0, so p is interior to a maximal segment as in Lemma 3. Its ends are on a D-line through p, so not in K_n. Lemma 3 gives a second zero. ∎

### Lemma 5
*If all lattice points within two lattice steps (steps ±e_i) of p are free (in particular in int Q), then a=(a_1,a_2,a_3) agrees at p and at each of its six neighbours.*

*Proof.* By symmetry (permutations, and −1) take r=p+e1.

(i) a_1(p)=0. Take the maximal e1-segment with p in its interior. If r is also interior to it, Lemma 3 gives a(r)=a(p).
Otherwise r=x_N is an end; as r is free and so in int Q, a_1(r)=σ>0, and a_2(r)=a_3(r)=0 by Lemma 4.
 - If a_3(p)=ρ>0, we are in Case 1 (the other cases give a_3≡0). There a_3(r) = 2u_N−A(N+1)−B(N−1) with A(N+1) ≤ A(N)+α by concavity, and B(N−1)=B(N)−β, so a_3(r) ≥ β−α = ρ > 0. Contradiction.
 - If a_2(p)>0, the same with e2,e3 exchanged.
 - If a(p)=0: since a_2(r)=0, r is interior to an e2-segment. The free point r+e2 is either interior to it, so has (a_1,a_2,a_3)=(σ,0,0) by Lemma 3, or is an end of it, so has a_2>0 and the others 0 by Lemma 4. Either way a_3(r+e2)=0 and a(r+e2)≠0. So r+e2 is interior to an e3-segment. The next point on it is r+e2+e3=p, with a_3(p)=0 and p∈int Q, so p is interior to the same segment and a(p)=a(r+e2)≠0 by Lemma 3. Contradiction.

(ii) a_1(r)=0: exchange the roles of p and r in (i). The only neighbourhood points used in (i) are neighbours of r, and of p after the exchange, so all are within two steps of p.

(iii) a_1(p)>0 and a_1(r)>0. Then a_2(p)=a_3(p)=0. By (i) for direction −e2, a(p−e2)=a(p); so a_3(p−e2)=0 and by (i) for direction −e3, a(p−e2−e3)=a(p). And p−e2−e3=p+e1=r. In the second step (i) uses p−e2, r and r's neighbours, again within two steps of p. ∎

### Lemma 6
*If a is constant on the lattice points of a convex open set C'', then on the lattice points of any compact convex C'⊂C'', for n large, u_n is the restriction of a polynomial of degree ≤2.*
*Proof.* A quadratic form is determined by its values on e1,e2,e3, so there is a quadratic q with the same a_i. Let v=u−q, so all a_i(v)=0 in C''.
Let m(p)=v(p+e1+e2)−v(p+e1)−v(p+e2)+v(p). From a_1(v)=0 at p+e1 and p+e1+e2, m(p+e1)=m(p); likewise m(p+e2)=m(p).
Using a_1(v)=a_2(v)=0, the second difference of v at p along e1+e2=−e3 equals m(p)+m(p−e1−e2)=2m. It is zero, so m=0.
Then the increments of v along e1 and e2 are constant, so v is affine. (Lattice points of C' are joined by e1,e2-staircases within O(1/n) of a segment in C'.) ∎

### Limit
Triangulate by the elementary lattice triangles of Λ_n (edges in directions e1, e2, e1+e2 = −e3). Q has vertices in Λ_n and sides in the
three directions, so it is a union of such triangles. Let ũ_n be the piecewise affine interpolant of u_n on Q.
The values u_n lie in [−M, max z_k] and are concave along lattice D-lines. If p is at distance ≥ ρ from ∂Q, each lattice D-line
through p continues for a length ≥ ρ on both sides inside Q, so by concavity its divided differences at p are bounded by a
constant depending only on ρ, M and max z_k. Hence the ũ_n are uniformly Lipschitz on compact subsets of int Q (n large), and by
Arzela-Ascoli a subsequence converges locally uniformly on int Q to a continuous w.

*w is D2-concave in int Q.* Take x, y in int Q with y−x parallel to some e_i and t ∈ [0,1]. Choose lattice points x_n → x and
y_n = x_n + m_n e_i/n → y, and z_n = x_n + floor(t m_n) e_i/n → (1−t)x + ty. Put t_n = floor(t m_n)/m_n → t.
Lattice concavity gives u_n(z_n) ≥ (1−t_n) u_n(x_n) + t_n u_n(y_n). Let n → ∞.

*Boundary.* Extend w by −M to ∂Q. A segment in Q with direction in D2 either lies in a side, where the extension is constant, or
meets ∂Q only at its ends. In the second case w is concave on the open segment and ≥ −M there, so giving the ends the value −M
keeps it concave. Hence the extension is D2-concave on Q, with −M ≤ w ≤ W_M (as u_n ≤ W_M at lattice points, and W_M is locally
Lipschitz in int Q for the same reason as above).

*Obstacles.* p_k^n → π(k), so w(π(k)) = lim ũ_n(π(k)) = lim u_n(p_k^n) ≥ lim W_M(p_k^n) = W_M(π(k)) ≥ z_k.
So w is admissible and w ≥ W_M. Hence w = W_M, and since this holds for every subsequence, **ũ_n → W_M** locally uniformly in int Q.

Let C be a component of int Q \ Σ, and C'⊂C''⊂⊂C convex, C' compact with interior, C'' open. The D-lines through K_n converge to those of Σ, so for n large all lattice points within O(1/n) of C'' are free, and Lemma 5 along staircases gives that a is constant on C''.
By Lemma 6 u_n equals a quadratic q_n on C'∩Λ_n. Choose six points s_j in the interior of C' at which evaluation determines a
quadratic, and lattice points s_j^n → s_j. The 6×6 evaluation matrices at the s_j^n converge to an invertible matrix and the values
q_n(s_j^n) = u_n(s_j^n) are bounded, so the coefficients of q_n are bounded. A subsequence q_n converges to a quadratic q, and since
u_n → W_M uniformly on C', W_M = q on C'. Exhausting C proves Proposition A. ∎
By continuity in int Q, W_M is the same quadratic on closure(C) ∩ int Q.

## Part B. From W_M to the hull

Let P = {p : f(p) ≤ max f(π(K)) for all D2-convex f: R^2→R}. Then P ⊂ conv π(K) ⊂ int Q. A D2-convex function of p alone is D-convex on R^3, so conv_D K ⊂ P×R.

**Lemma 7 (extension).** Let E ⊂ int Q be compact convex, and let u be D2-concave on Q with u ≥ −M. There is a convex h on R^2 with h=−1 on E and h ≥ 1 near and outside ∂Q (h = C dist(·,E) −1). For every large constant A,
F(p,z) = max(z−u(p), |z|+A h(p)) in int Q, and |z|+A h(p) outside, is D-convex on R^3; F(p,z)=max(z−u(p), |z|−A) on E.
*Proof.* Near ∂Q, z−u ≤ |z|+M ≤ |z|+A h if A ≥ M. So F is locally one of two D-convex expressions: it is convex near each point of any line with direction in D, hence D-convex. ∎

**Lemma 8.** *If p∈P then W_M(p) ≥ ζ := min z_k for every admissible M; so U(p) := lim_{M→∞} W_M(p) is finite (W_M decreases in M).*
*Proof.* For admissible u, apply the same gluing to ζ−u(p) and A h(p) with A ≥ ζ+M, E=conv π(K). The result is D2-convex on R^2, ≤0 on π(K), so ≤0 on P. ∎

**Lemma 9.** *If p∈P and z>U(p) then (p,z)∉conv_D K.*
*Proof.* Choose M with W_M(p)<z and use Lemma 7 with u=W_M, E=conv π(K), A ≥ M and A > max|z_k|, A > |z|. On K, F = max(z_k−u, |z_k|−A) ≤ 0, but F(p,z) ≥ z−W_M(p) > 0. ∎

Let L be the analogue for the reflected set {(p,−z)}: L = −U^{refl}. By reflection z<L(p) also implies (p,z)∉conv_D K.

**Lemma 10.** *If p∈P and L(p) ≤ z ≤ U(p) then (p,z)∈conv_D K.*
*Proof.* Let f be D-convex on R^3 with max_K f = 0. For δ>0 put C=max z_k^2 and F=max(f+δ(z^2−C),0). F is D-convex, zero on K, and for fixed p grows at least like δz^2/2 as |z|→∞ (f(p,·) is convex, so bounded below by an affine function).
For λ>0 let u_λ(p)=sup_z (z−λF(p,z)), finite for every p. D contains every direction of the plane (D-line)×R, so F is jointly convex on that plane, and u_λ is concave on the D-line (partial supremum of a jointly concave function). So u_λ is D2-concave on R^2, u_λ(π(k)) ≥ z_k, and it is ≥ −M at the vertices of Q for some admissible M. Hence u_λ ≥ W_M ≥ U on P.
So for p∈P there is z_λ (the supremum is attained) with z_λ−λF(p,z_λ) ≥ U(p). As F≥0, z_λ ≥ U(p), and F(p,z_λ) ≤ (z_λ−U(p))/λ. For λ≥1 the growth of F bounds z_λ, so F(p,z_λ)→0 and a limit point z* satisfies z* ≥ U(p), F(p,z*)=0.
By reflection there is z_* ≤ L(p) with F(p,z_*)=0. F(p,·) is convex and ≥0, so it is 0 on [z_*,z*], which contains z. So f(p,z) ≤ δ(C−z^2) ≤ δC. Let δ→0. ∎

Therefore **conv_D K = {(p,z) : p∈P, L(p) ≤ z ≤ U(p)}.**

## Part C. Semialgebraicity

*P.* Let W° be the function W_1 for the data π(K)×{0} (heights 0, value −1 at the vertices). Then P={p∈int Q : W°(p)=0}.
Indeed W° ≤ 0; if p∈P, Lemma 8 gives W°(p) ≥ 0. If p∈int Q\P, take f D2-convex with max f(π(K))=0<f(p); for small ε>0, −εf is ≥0 on π(K) and ≥ −1 at the vertices, so W°(p) ≤ −εf(p)<0. By Proposition A, P is semialgebraic.

*U.* Let C be one of the finitely many components of int Q\Σ and S=P∩closure(C) (semialgebraic). On S every W_M is the restriction of a polynomial of degree ≤2, and W_M→U pointwise with U finite. Restrictions to S of such polynomials form a finite-dimensional space of functions on S, which is closed under pointwise convergence. So U|_S is the restriction of a polynomial of degree ≤2. The sets S cover P. So U, and by reflection L, are semialgebraic on P, and so is conv_D K. ∎

## Remarks
- Explicit form: over each of the finitely many cells cut by the D-lines through π(K), hull = {p∈P, q_-(p) ≤ z ≤ q_+(p)} with q_± quadratic.
- The compatible grid of Meroni-Raita, Example 5.3 (irrational parallelogram) may be infinite, but it is not needed: one round of D-lines through π(K) is enough.
- Where three directions are used: the relation e1+e2+e3=0 makes a_2 and a_3 on an e1-line see the same two neighbouring rows (Lemma 3). With four directions this argument fails; [any-number-of-planes.md](any-number-of-planes.md) treats that case by a different method.
- Zyskind's counterexample for 2x13 matrices (cited in the README) does not conflict: no three-plane cone is involved.

## Checks run
`check_lemmas.py` (seeds 1, 2; seed 3 also clean), COMPUTED: Lemmas 4 and 5 on 4803 random lattice configurations (n ≤ 64, 1-7 points, 611372 lattice points, 12565 cells), 0 violations at tolerance 1e-7; Lemma 4 on 16212 configurations (n ≤ 11, 1-4 points) after rationalising and verifying D-concavity and property (1) exactly in rational arithmetic, 0 violations. These test the lattice lemmas only, not the limit or Part B.
