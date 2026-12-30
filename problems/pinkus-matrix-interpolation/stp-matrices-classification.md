# Pinkus's STP interpolation conjecture: for which (m,n,k) it holds

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Not peer reviewed, not Lean-verified. Novelty and priority are not established.

**Theorem.** Let m >= 1 and 1 <= k <= n. Condition (4.1) with its end-sign rule is sufficient for an
m x n strictly totally positive (STP) interpolant for *all* data (x_j, y_j), j=1..k, with x_1, …, x_k linearly independent, if and only if

    k = 1,  or  k = n,  or  m = 1,  or  (n,k) = (3,2).

So it fails for every m >= 2, n >= 4, 2 <= k <= n-1. For square matrices: true for n <= 3, and for n >= 4 true only for k = 1, n.

## 0. Credit and novelty: read first

Section 1 shows that Pinkus's question is the same as a later question about the totally positive Grassmannian. The conjecture was
therefore already refuted, in other language, before this work:

- **CITED.** Karp (arXiv:1503.05622, discussion after Thm 4.2) asked it in dual form. Karp-Williams (arXiv:1608.08288v2, IMRN 2019)
  state it as **Problem 3.14(ii)**: if V in Gr_{m,n} has \overline{var} <= l-1 on V\{0}, does V extend to a totally positive l-plane?
  Remark 3.15 credits a negative answer to **P. Galashin (private communication, March 2017)**.
- **CITED.** The explicit 6 x 3 matrix is Example 4.2 of Mandelshtam-Pavlov-Pratt (arXiv:2307.09603). It has dim V = 3, l = 4,
  ambient 6, i.e. **Pinkus's n=4, k=3, m=2**. Our n=4, k=3 refutation is thus not the first in substance. Only the translation to
  Pinkus's wording may be new.
- **CITED.** P. Wu (arXiv:1803.06825) gives a non-factorizable strong map from the rank-4 alternating oriented matroid on 8 elements to
  a rank-2 one. Any realisation V satisfies the hypothesis with **k=2, n=4, m=4**. An STP interpolant would give V < U < W with U a
  generic 3-plane, hence a factorization. So Wu's theorem already implies failure of the *square* 4x4, k=2 case. (This inference is ours, not Wu's.)
- Known positive cases: k=1 (Gekhtman-Johnson; Karp Lemma 4.1), k=n (Gantmakher-Krein / Pinkus Thm VD). Sykes (2006) reports n <= 3
  for the *P-matrix* question; that is not the STP statement here.
- **Notation of Remark 3.15.** In Karp-Williams l = dim V and k is the larger dimension, so their
  "l = 3, n = 6" is Galashin's example with dim V = 3.
- Not found in a short search: the theorem for (n,k)=(3,2), failures with k=2 and m=2 or 3, the full classification, or anyone linking Pinkus
  to Problem 3.14. That is "not found", **not** a novelty claim. Citing papers of 1608.08288 were not all checked.

## 1. Translation to the Grassmannian (PROVED)

N = n+m. For an m x n matrix A let W_A = { v(x,Ax) } with
v(x,y) = (x_1, -x_2, ..., (-1)^{n-1}x_n ; e y_m, ..., e y_1), e = (-1)^{n-1}. An n-plane in R^N is TP (TNN) if its maximal minors are
all nonzero of one sign (all weakly of one sign).

**1a. A is STP iff W_A is TP.** Take the basis v(e_j, Ae_j) and a maximal minor omitting columns C of the first block and using rows R of A, |R|=|C|=r.
It equals (-1)^{E(r)} det A[R,C], with E(r) = (n-r) + (n-r)(n-r+1)/2 + (n-1)r + r(r-1)/2 (signs of x-coordinates, Laplace, e^r, reversal).
E(r+1)-E(r) = 2r-2 is even, so the sign does not depend on R, C, r. Every TP n-plane is some W_A, as its first minor is nonzero.

**1b.** For V = { v(Xc,Yc) }, Pinkus's condition holds iff **S^+(v) <= n-1 for all v in V\{0}**. Use S^+(alt x) = n-1-S^-(x) for x != 0;
maximising assignments of alt x correspond to filling zeros of x with no new change, so trailing zeros take the last nonzero sign of x.
Hence S^+(v) is n-1-S^-(x)+S^+(y), plus 1 if some maximising assignment of y ends with a sign other than the last nonzero sign of x.
So S^+(v) <= n-1 iff S^+(y) <= S^-(x) and, at equality, last signs agree (first signs then agree by parity). For y=0 it reads
S^-(x) >= m, that is, the convention S^+(0) = m for the zero vector of length m. Conversely S^+(v) <= n-1 forces x != 0 for v != 0, so X has rank k
(V is a k-plane).

So the conjecture for (m,n,k) says: **every k-plane V in R^N with S^+ <= n-1 on V\{0} lies in a TP n-plane.**

## 2. Cases that hold (PROVED / CITED)

- **k = n.** CITED: Gantmakher-Krein; Pinkus Thm VD(b).
- **k = 1.** Count zeros on the moment curve. For V = span(v) pick t_1<...<t_N and a polynomial p with a simple root at each t_i with v_i = 0 and, between
  consecutive nonzero v's, one more root when needed for the sign. It has S^+(v) <= n-1 roots and sign p(t_i) = +-sign v_i. Scaling
  coordinates by positive factors turns the TP plane {(p(t_i))_i : deg p <= n-1} into one containing v.
- **m = 1.** N = n+1. W = w^perp is TP iff alt(w) can be taken positive, so we need a positive vector orthogonal to alt(V). By Stiemke it exists iff
  alt(V) has no nonzero vector >= 0, i.e. no v in V\{0} has S^+(v) = n.

**Theorem 3 (n,k) = (3,2), every m.** If V is a 2-plane in R^N, N >= 4, with S^+ <= 2 on V\{0}, then V lies in a TP 3-plane.

*Setup.* Let v_1..v_N in R^2 be the columns of a basis, so elements of V are (c.v_i)_i. We need h_i with det(w_i,w_j,w_k), w_i=(v_i,h_i),
of one strict sign for i<j<k; replacing h by -h flips the sign. Cyclic changes are even and at most linear changes + 1, so **S^+_cyc <= 2** for
every c != 0. This and 3x3 determinants are invariant under cyclic relabelling. Positive scaling of v_i is harmless.

*Case 1: no c != 0 has all c.v_i >= 0.* Then for each c both strict signs occur, so S^-_cyc >= 2, so S^-_cyc = S^+_cyc = 2 and
(*) every zero of (c.v_i) is isolated and lies between opposite strict signs. In particular v_i != 0: if v_i = 0, then (*) at every c would
make v_{i-1}, v_{i+1} strictly opposite for every c, false at c perpendicular to v_{i-1}.
For c perpendicular to v_j let P_j, M_j be the index sets strictly counterclockwise / clockwise of v_j. By (*) both are nonempty cyclic intervals,
and one of them starts right after j, the other ends right before j.
- *No two v's are positively parallel.* If v_l is a positive multiple of v_j, then l is the other zero and the cyclic order is j, Q, l, Q' with Q in {P_j, M_j}.
  By reflection take Q = P_j. Let p in Q have the largest angle from v_j, in (0,pi). With c perpendicular to v_p, all of Q, j, l are clockwise of p or
  parallel to it, and j, l strictly clockwise. So the first nonzero signs to the left and right of p agree, contradicting (*).
- *Winding.* Say P_j starts at j+1. Then j lies in M_{j+1} and is its left neighbour, so P_{j+1} starts at j+2. By induction (else reflect) v_{j+1} is
  counterclockwise of v_j by an angle in (0,pi) for every cyclic j. Lift the angles: 0 = a_1 < a_2 < ... < a_N < 2 pi w. If w >= 2, the last index
  with a < pi is followed by one with a in [pi,2pi), and the first index with a >= 2pi has a in (2pi,3pi), as 2pi is excluded by non-parallelism.
  Then P_1 is not an interval starting at 2, a contradiction. So w = 1.
Scale v_i to unit length and put h_i = 1: points in order once round a circle, so all determinants are positive.

*Case 2a: some c0 has all c0.v_i > 0.* Scale so v_i = (x_i, 1). Then (x_i - t)_i has S^+_cyc <= 2 for every t, and x is not constant. At t = max x the
zeros form one run of length <= 2 (else S^+_cyc >= 4); same at the minimum. On the arc from the last minimum to the first maximum x increases
strictly: if x_i >= x_{i+1} there, take t in [x_{i+1}, x_i], which lies strictly between min and max, giving -,+,-,+ and 4 cyclic changes. Likewise the other arc
decreases strictly. So the cyclic sequence is one strictly increasing block followed by one strictly decreasing block. Put the points (x_i,h_i) on a circle
of radius larger than all |x_i|, the first block on the lower half and the second on the upper half. They are distinct and in counterclockwise order, hence
strictly convex, and all determinants have one strict sign.

*Case 2b: some c0 != 0 has all c0.v_i >= 0, but none is strict.* The zeros of c0.v form one cyclic run of length <= 2 (else S^+_cyc >= 4). If the
corresponding v's were nonzero and codirectional, rotating c0 slightly would give 2a. So there is a zero vector or an antiparallel adjacent pair.
- *Antiparallel pair.* Relabel, reflect: v_1 = (1,0), v_N = (-1,0), others (x_i,1). The signs +, (x_i - t), - have at most one change under every
  assignment, so x_2 > ... > x_{N-1}. The angles 0 < ... < pi increase strictly; finish with h_i = 1 after scaling to the unit circle.
- *Zero vector.* Relabel so v_N = 0. Then (c.v_i)_{i<N} has S^+ <= 1 for all c != 0: if an assignment has >= 2 changes and equal ends, the free zero at N
  adds 2, giving 4; if ends differ it has >= 3, giving 4 cyclically. By the case k=n (=2), [v_i v_j] has one strict sign for i<j<N, so angles are strictly monotone within less
  than pi. Take the sign positive, scale to unit length, h_i = 1, w_N = (0,0,1). Then det(w_i,w_j,w_N) = [v_i v_j] > 0 and the rest are positive as before.
QED

COMPUTED support (`stp2-search.py`, random integer data, floating-point LP, seed 1): n=3, k=2, m=2,3,4,5 gave 5658, 2654, 939, 179 instances satisfying the
hypothesis, none infeasible.

## 3. Two explicit counterexamples (PROVED by hand)

**k=2, n=4, m=2.** X = [[1,2],[1,0],[0,1],[2,1]], Y = [[1,4],[4,1]].
- *Hypothesis.* c=(s,t): x = (s+2t, s, t, 2s+t), y = (s+4t, 4s+t). If s,t >= 0, not both 0, then S^-(x)=0 and x,y have the same sign with y>0. If st<0, take s=1:
  the signs of x are ++-+ (-1/2<t<0), 0+-+ (t=-1/2), -+-+ (-2<t<-1/2), -+-0 (t=-2), -+-- (t<-2), so S^-(x) >= 2 > 1 >= S^+(y).
- *No interpolant, even with nonnegative minors.* Row 1: a11+a12+2a14 = 1 and 2a11+a13+a14 = 4 give a12 <= 1, a13 >= 2. Row 2: a21+a22+2a24 = 4 and
  2a21+a23+a24 = 1 give a23 <= 1, a22 >= 2. So a12 a23 - a13 a22 <= -3.
- *Every m >= 2, n >= 4 at k=2.* Insert between the two rows of Y points spaced along the segment from (1,4) to (4,1): for st<0 the entries of y are strictly monotone,
  so S^+(y) <= 1. Repeat the last row of X: S^- is unchanged, and adding the corresponding columns of an interpolant gives an interpolant for n=4.
  So the square 4x4 case also fails, with Y = [[1,4],[2,3],[3,2],[4,1]].

**k=3, n=4, m=2 (Galashin's example, translated).** X = [[1,0,0],[0,1,0],[-2,-3,-2],[2,2,1]], Y = [[-1,-2,-2],[0,0,-1]].
- *Hypothesis.* c=(a,b,c): x = (a, b, -(2a+3b+2c), 2a+2b+c), y = (-(a+2b+2c), -c).
  y=0: x = b(-2,1,1,-2), S^- = 2 = m. x >= 0 nonzero: 2a+3b+2c <= 0 gives y_1 >= a+b > 0 and y_2 = -c > 0 (a=b=0 forces c=0).
  S^-(x)=1 with first sign + and last -: a violation needs y_1 <= 0 <= y_2, i.e. a+2b+2c >= 0 >= c. If a>0 then b >= -a/2 and x_4 >= (3a+2b)/2 > 0, not last sign -.
  If a=0<b then c >= -b, x_3<0<x_4 and S^-(x)=2. If a=b=0 then c=0. If S^-(x) >= 2 there is nothing to check.
- *No interpolant.* The rows must be (3-2u, 2-u, u, 2u-2) and (2-2U, 2-U, U, 2U-1). Positive entries need u > 1 and U < 1, but the minor in columns 2,3 is 2(U-u) < 0.

## 4. Failure for all m >= 2, n >= 4, 2 <= k <= n-1 (PROVED)

Call (V; k,n,N) **bad** if dim V = k, S^- <= n-1 on V, and V lies in no TNN n-plane.

**4a. Bad gives a counterexample with the same (m,n,k).** Let G_e be STP N x N matrices tending to I (e.g. exp(-(i-j)^2/e)). CITED (VD): S^+(G_e v) <= S^-(v) <= n-1 for v != 0. If G_e V lay in
a TP n-plane for a sequence e -> 0, a limit by compactness of the Grassmannian would be a TNN n-plane containing V. So G_e V is a counterexample for small e.

**4b. Moves.** Bad (k,n,N) yields bad
- (i) **(k,n,N+1)**, by a new first coordinate 0. Suppose a TNN n-plane W' contains 0+V. Deleting coordinate 1 gives a TNN plane W containing V, of dimension n, or n-1 if e_1 in W'. In the second case
  a TNN (n-1)-plane is a limit of TP ones U (apply G_e), and U + span(e_N) is a TNN n-plane: its minors are Delta_I(U) for I in [N-1], or 0. A limit is a TNN n-plane containing V. Contradiction.
- (ii) **(k+1,n+1,N+1)**, by V + span(e_{N+1}). S^- rises by at most 1. If a TNN W' contains it, then e_{N+1} is in W' and W' meets {v_{N+1}=0} in a TNN n-plane of R^N containing V. Contradiction.
- (iii) **(k,n+1,N+1)**, if v_N is not identically 0 on V, by appending v_{N+1} = -v_N. S^- rises by at most 1. If a TNN W' contains it, add coordinate N to coordinate N+1; this keeps minors nonnegative.
  The image W'' contains V+0. If v_{N+1} is not identically 0 on W'', its zero section is a TNN n-plane containing V. Otherwise v_{N+1} = -v_N on W', so minors using exactly one of the coordinates N, N+1 come in
  opposite pairs and vanish, and those using both vanish. So v_N = 0 on W', contrary to assumption.
Moves (i)-(iii) keep the last coordinate not identically 0.

**4c. Bases.**
- **(2,4,6)**, m=2: X as in the first example of section 3, Y = [[0,1],[1,0]]. For st<0, S^-(x) >= 2 > S^-(y); for s,t >= 0 there are no changes and the signs agree. So S^-(v) <= n-1-S^-(x)+S^-(y)+(junction) <= 3. Suppose a TNN 4-plane W contains V.
  Write W = lim W_{A_e} with A_e STP. At s=t=1, x > 0, so there are x_e -> x with A_e x_e -> y bounded; since A_e > 0, A_e is bounded. So W = W_A with A TNN and AX = Y. Then
  a11+a12+2a14 = 0 forces row 1 = (0,0,1,0), and 2a21+a23+a24 = 0 forces row 2 = (0,1,0,0). The minor in columns 2,3 is -1. Contradiction. The last coordinate is -y_1 = -t, not identically 0.
- **(3,4,6)**, m=2: V = { (s,t,u,s,-t,u) }. *S^- <= 3:* up to sign, with nonzero s,t,u, the words are ++++-+ (2), +-++++ (2), ++-+-- (3), +--++- (3); zeros only lower S^-. *Not in a TNN 4-plane:* if W contains V,
  U = alt(W^perp) is a TNN 2-plane (CITED: standard duality) inside alt(V^perp) = span(e1+e4, e5-e2, e3+e6). So the columns of a 2x6 matrix for U are p,-q,r,p,q,r with p,q,r in R^2. All minors are >= 0 in this order:
  [p,-q] and [p,q] give [pq]=0; [-q,r] and [q,r] give [qr]=0; [p,r] (columns 1,3) and [r,p] (columns 3,4) give [pr]=0. So U has rank <= 1. Contradiction.

**4d. Coverage.** From (k,n,m)=(2,4,2): (ii) reaches (k,k+2,2), then (iii) reaches every n >= k+2, then (i) every m >= 2. From (3,4,2): (ii) reaches (k,k+1,2) for k >= 3, then (i) every m >= 2.
Together: all m >= 2, n >= 4, 2 <= k <= n-1. With section 2 this proves the theorem.

## 5. Limits
- Prior-art search was short: Karp, Karp-Williams, Mandelshtam et al., Wu, and a few web searches. Lam's survey, Karp's thesis and full citation lists were not read.
- Only the STP conjecture is treated. Nothing here changes the P-matrix results.
- `checks/stp2-verify.py` is an exact integer check of section 3 and of the sign bound in 4c. The proofs do not depend on it.
