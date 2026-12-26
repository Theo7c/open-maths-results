# Two positive solutions of the discrete Lane–Emden equation near the Sobolev exponent

26 December 2026. **Status: paper proof, reviewed by AI only.** It has not been checked by a human mathematician, is not peer reviewed and is not formally verified in Lean. Novelty is not established and no priority is claimed; the prior-art search was limited (see [PRIOR-ART.md](PRIOR-ART.md)). How the note was made and reviewed is in [PROVENANCE.md](PROVENANCE.md).

This note proves a multiplicity result only. It does not determine the set of exponents for which positive solutions exist, and so does not settle the related catalogue entry. Theorem 3 keeps its number from the longer working manuscript, whose other sections are not published here.

## Setting

Let d >= 3 and consider positive solutions on Z^d of

    -Lap u = u^p,     -Lap u(n) = sum over neighbours m of n of (u(n) - u(m)).

Put p_S = d/(d-2), 2* = 2d/(d-2), p_c = 2* - 1 = (d+2)/(d-2). Let G be the Green function of -Lap on Z^d; G(n) is
comparable with (1+|n|)^(2-d) [LL]. Let E(u) be the sum over edges of |Du|^2, so E(u) = <-Lap u, u>, and let D be the
completion of the finitely supported functions under E. Then D embeds in l^{2*}, hence in l^inf, and
|u(n)|^2 <= G(0) E(u). A positive solution u is *fast-decaying* if c G <= u <= C G. Every positive solution satisfies
u^{p-1} <= 2d ([GN, (18)]).

Write F_t(u) = sum |u|^{t+1}, S* = sup{F_{p_c}(u) : E(u) <= 1}, and S_0 for the same supremum on R^d with the Dirichlet
integral.

## Statements

**Theorem 3.** For every d >= 3 there are eps, c > 0 such that for every p in (p_c - eps, p_c) there is a fast-decaying
positive solution v_p with sup v_p >= c.

**Corollary (multiplicity).** For p < p_c close enough to p_c there are at least two positive fast-decaying solutions
that are not images of each other under lattice symmetries.

*Proof.* [GN, Theorem 1.1(2), eq. (4)] gives fast-decaying positive solutions u_p with sup u_p -> 0 as p -> p_c-.
Theorem 3 gives v_p with sup v_p >= c. So sup u_p < sup v_p near p_c, and lattice symmetries preserve the supremum. QED

Existence of solutions just below p_c is already [GN, Theorem 1.1(2)]; the proof below does not use it for v_p.

## Proof of Theorem 3

### 3a. S* > S_0

This is [HJ, Theorem 1.8]. The argument used here is as follows.

Take u(n) = U(hn) with U a Sobolev extremal (bubble). The quantities approximating the continuum ones are
h^d F_{p_c}(u) and h^{d-2} E(u); the powers of h cancel in F_{p_c}/E^{2*/2}, because d = (d-2) 2*/2. Apply Poisson
summation to U^{2*} and to the squared centred difference quotients of U. The integrands are smooth, with decay
|x|^{-2d} and |x|^{2-2d} and integrable derivatives, so the lattice sums equal the integrals up to O(h^N). By
Plancherel the scaled discrete energy h^{d-2} E(u) equals

    int |grad U|^2 - (h^2/12) sum_j int (d_jj U)^2 + O(h^4),

which is strictly smaller than int |grad U|^2. Hence for small h the quotient exceeds S_0 [Au, Ta].

### 3b. Vanishing costs

If E(u_k) <= 1 and sup |u_k| -> 0 then limsup F_{p_c}(u_k) <= S_0.

Let Iu be the multilinear interpolant of u. Jensen's inequality gives int |grad Iu|^2 <= E(u). On each unit cube,
|Iu - u(n)| is at most a sum of |Du| over the edges of the cube. So the L^{2*} distance between Iu_k and the piecewise
constant extension of u_k is at most

    C ||Du_k||_{l^{2*}} <= C ||Du_k||_2^{2/2*} ||Du_k||_inf^{1-2/2*} -> 0.

Apply the sharp Sobolev inequality on R^d [Au, Ta] to Iu_k.

### 3c. Compactness at p_c

Let E(u_k) <= 1, F_{p_c}(u_k) -> S*, u_k >= 0, and let x_k be a maximum point of u_k. Then a subsequence of
u_k(x_k + .) converges strongly in D to a maximiser.

By 3a and 3b, sup u_k >= c, so the weak limit w is not zero. Let e = E(w). The Brezis–Lieb lemma [BL] gives

    S* <= S* (e^{2*/2} + (1-e)^{2*/2}),

so e = 1. In particular S* is attained.

### 3d. Uniform tails

Fix s in (p_S, p_c). Assume:
- 0 < K_k <= 1;
- q_k -> p_c with **q_k <= p_c** (q_k = p_c is allowed);
- u_k >= 0, E(u_k) <= 1, and u_k(x_k + .) -> u* in D;
- -Lap u_k <= A K_k u_k^{q_k} and sum K_k u_k^{s+1} <= B.

Then there is k_0 such that the sum of u_k^{s+1} over |n - x_k| > rho tends to 0 as rho -> infinity, uniformly in
k >= k_0. Here k_0 is chosen so that s+1 <= (q_k - 1)d/2 <= p_c + 1 for k >= k_0. If q_k = p_c for all k, the bound B
is not needed.

(The restriction to k >= k_0 cannot be dropped: for d = 3, s = 4, q_1 = 4.1, K_1 = (1+|n|)^{-0.1} and u_1 a small
multiple of (1+|n|^2)^{-0.295}, the other hypotheses hold for u_1 but sum u_1^5 diverges.)

*Proof.* Let k >= k_0 and V_k = A K_k u_k^{q_k - 1}. Since K_k <= 1 and d/2 >= 1,

    sum_far V_k^{d/2} <= A^{d/2} sum_far K_k u_k^{t_k},     t_k = (q_k - 1)d/2 -> p_c + 1.

As t_k lies between s+1 and p_c+1, interpolation between the bound B and the uniformly small l^{2*} tail makes
||V_k||_{d/2} on the far region small, uniformly in k. Since V_k u_k is in l^{2d/(d+2)}, the maximum principle gives
u_k <= G*(V_k u_k). Hence u_k <= g_k + T_k u_k, where g_k = G*(V_k u_k 1_ball) is bounded in l^t for each t > d/(d-2),
and T_k w = G*(V_k 1_far w) is positive and, by the discrete Hardy–Littlewood–Sobolev inequality [SW], a contraction
on l^t and on l^{2*} once the radius of the ball is large. Iterating, u_k <= sum_j T_k^j g_k, which is bounded in l^t
for one fixed t in (d/(d-2), s+1). Together with the smallness of sup u_k on the far region, this gives the tail
claim. QED

### 3e. The constrained problem

**Maximisers of S\*.** Normalised maximisers satisfy -Lap u = u^{p_c}/S*, so V = u^{p_c - 1}/S* is in l^{d/2} because
u is in l^{2*}. The iteration of 3d (K = 1, q_k = p_c, no use of B) gives F_s(u) < infinity for each of them. Suppose
F_s were unbounded on this set, and take maximisers with F_s(u_k) -> infinity. By 3c a recentred subsequence converges
strongly in D, so the l^{2*} tails are uniformly small; the same iteration bounds the l^t norm for one t < s+1, hence
F_s (sup u_k is bounded). So F_s is bounded on the set of maximisers of S*. Therefore

    rho_0 := inf over maximisers of F_{p_c}/F_s > 0.

Put r = rho_0/3.

**The weighted problem.** Let K_R(n) = exp(-|n|/R) and F^R_t(u) = sum K_R |u|^{t+1}. For q in (s, p_c) let

    W = {u in D : E(u) <= 1, F^R_q(u) >= r F^R_s(u)}.

F^R_q and F^R_s are weakly continuous on the unit ball of D (K_R lies in every l^sigma), so W is weakly compact (it
contains 0) and F^R_q has a maximiser u on W. Replacing u by |u| lowers E at most, so maximisers are taken nonnegative
from now on. If F^R_q(u) > 0 then E(u) = 1, since scaling up by tau > 1 keeps F^R_q >= r F^R_s and raises F^R_q.

**Claim.** There are eps, R_0, c > 0 such that for q in (p_c - eps, p_c) and R >= R_0 every maximiser is interior
(F^R_q > r F^R_s), has sup u >= c, and has K_R(argmax u) >= 1/2.

*Proof.* Otherwise there are q_k -> p_c, R_k -> infinity and maximisers u_k violating the claim.

- *Lower bound.* A maximiser u_0 of S* lies in W for large k (its ratio tends to a value >= 3r), and
  F^{R_k}_{q_k}(u_0) -> S*. So liminf F^{R_k}_{q_k}(u_k) >= S*.
- *Passage to p_c.* Hölder between s+1 and p_c+1, using F^R_s <= F^R_q / r, gives
  F^R_q <= r^{-(1-theta)/theta} F^R_{p_c} with theta -> 1. So F^{R_k}_{p_c}(u_k) -> S*, hence F_{p_c}(u_k) -> S*.
- *Compactness.* By 3c, u_k(x_k + .) -> u* strongly, with u* a maximiser. Since F^{R_k}_{p_c}(u_k) -> S*, the limit of
  K_{R_k}(x_k) is 1. So sup u_k >= c and K_{R_k}(x_k) >= 1/2 hold. Therefore the failure must be that the constraint is
  active: F^{R_k}_{q_k} = r F^{R_k}_s along the sequence.
- *Multipliers.* Apply the Fritz John conditions [FJ] on the whole space D (no sign constraint; |u|^{t+1} is
  differentiable). [FJ] is stated in R^n; it applies here because there are only finitely many (two) C^1 scalar
  constraints, so the multiplier rule for finitely many C^1 constraints on a Hilbert space applies (equivalently, reduce
  to the finite-dimensional span of the objective and constraint gradients), with constraints E - 1 <= 0 and r F^R_s - F^R_q <= 0. There are l0, mu, eta >= 0, not all zero, with

      2 mu (-Lap u) = K [(l0 + eta)(q+1) u^q - eta r (s+1) u^s].

  Here K = K_R and u = u_k. Pairing with u and using the active constraint,

      2 mu = F^R_q [l0 (q+1) + eta (q - s)] > 0

  (l0 = eta = 0 would force mu = 0; the case l0 = 0 < eta is included). Dropping the negative term,
  -Lap u <= A K u^q with A = (l0 + eta)(q+1)/(2 mu) <= (q+1)/((q-s) F^R_q), which is bounded.
- *Contradiction.* F^R_s(u_k) = F^R_q(u_k)/r is bounded. So 3d applies for large k, which is all that is needed. With
  K_{R_k}(x_k + n) -> 1 for each fixed n, F^{R_k}_s(u_k) -> F_s(u*) <= S*/rho_0 = S*/(3r). But
  F^{R_k}_s(u_k) = F^{R_k}_{q_k}(u_k)/r and the lower bound gives liminf >= S*/r. Contradiction. QED

### 3f. Slowly varying weights give entire solutions

**Lemma.** Let R_j -> infinity, u_j >= 0, -Lap u_j = c_j K_{R_j} u_j^q, and x_j points such that
w_j := (c_j K_{R_j}(x_j))^{1/(q-1)} u_j(x_j + .) satisfies w_j(0) >= c_0 > 0. Then -Lap w = w^q has a positive solution
w on Z^d with w(0) >= c_0, where w is the pointwise limit of a subsequence of the w_j.

*Proof.* K_R(x+n)/K_R(x) lies in [e^{-|n|/R}, e^{|n|/R}], so it tends to 1 for fixed n, uniformly in x. Since w_j >= 0,
-Lap w_j(n) = 2d w_j(n) - sum of w_j over the neighbours of n <= 2d w_j(n), while -Lap w_j(n) equals w_j(n)^q times
this ratio. So w_j^{q-1} times this ratio is at most 2d, and w_j is locally bounded. A pointwise limit solves -Lap w = w^q with w(0) >= c_0, and
w > 0 by the strong maximum principle. There is no box boundary, hence no half-space limit. QED

### 3g. End of the proof

Fix q in (p_c - eps, p_c). The interior maximiser u_R solves -Lap u = c_R K_R u^q with c_R = 1/F^R_q(u_R) (pair with
u). F^R_q is bounded above by r^{-(1-theta)/theta} S*, and, for q near p_c and R large, below by S*/2 (test with a
maximiser of S*, as in 3e). So c_R is bounded above and below, and K_R >= 1/2 at the maximum point. So 3f gives a
solution v_q of -Lap v = v^q with sup v_q >= c, with c independent of q.

*Summability.* Since F^R_s(u_R) <= F^R_q(u_R)/r is bounded and K_R(x_R) >= 1/2, the rescaled functions have a uniform
weighted l^{s+1} bound on finite recentred sets. By Fatou on finite recentred sets, where the weight ratios tend to 1, v_q is in l^{s+1} and l^{p_c+1}.

*Decay.* Shrink eps so that s+1 <= (q-1)d/2, and set V = v_q^{q-1}. Then V is in l^{d/2} for q near p_c, so the l^t
iteration of 3d applies and gives v_q in l^t for all t > d/(d-2). Since q > p_S and d >= 3, one can take t' with
max(1, p_S/(q-1)) < t' < d/2, and V is in l^{t'}. By the 3G inequality

    G(n-m) G(m) <= C G(n) [G(n-m) + G(m)]

and Hölder, w -> G*(V 1_far w) is a contraction in X = {w : sup (1+|n|)^{d-2} |w| < infinity} as well as in l^{2*}.
The source term G*(V 1_ball v_q) is at most C G. Iterating, v_q <= C G. The lower bound v_q >= c G holds for every
positive superharmonic function. So v_q is fast-decaying. QED

## Cited inputs

An independent AI review (Gemini 4 Neon, Google) checked that the references below exist and state what is
used here; the titles of [HJ] and [BL] and the HLS remark were added afterwards at its request. See
[PROVENANCE.md](PROVENANCE.md).

- [Au] T. Aubin, Problèmes isopérimétriques et espaces de Sobolev, J. Differential Geom. 11 (1976), 573–598.
- [Ta] G. Talenti, Best constant in Sobolev inequality, Ann. Mat. Pura Appl. 110 (1976), 353–372.
  ([Au], [Ta]: sharp Sobolev inequality and extremals on R^d.)
- [SW] E. M. Stein, S. Wainger, Discrete analogues in harmonic analysis II: fractional integration, J. Anal. Math. 80
  (2000), 335–355. (Hardy–Littlewood–Sobolev on Z^d; the linear case used here also follows directly from the
  continuous HLS inequality on R^d via piecewise-constant extension.)
- [GN] N. Garay, J. Novoa, Failure of the subcritical Liouville property for the Lane–Emden equation on Z^d,
  arXiv:2612.03397v1 (2 Dec 2026). Used: Theorem 1.1(2), eq. (4) (multiplicity); (18) (pointwise bound).
  Lemma 3.1 (uniform lower bound for limit exponent in (1, p_c)) is NOT used in this note.
- [HJ] Z. He, C. Ji, Singular limit of lattice graphs and its application to critical Lane–Emden equations on lattice
  graphs, arXiv:2606.03150v3 (5 Aug 2026), Theorem 1.8 (step 3a: S* > S_0 and attainment at p = p_c).
- [BL] H. Brezis, E. Lieb, A relation between pointwise convergence of functions and convergence of functionals,
  Proc. Amer. Math. Soc. 88 (1983), 486–490.
- [FJ] F. John, Extremum problems with inequalities as subsidiary conditions, in: Studies and Essays presented to
  R. Courant, 1948, 187–204.
- [LL] G. Lawler, V. Limic, Random Walk: A Modern Introduction, Cambridge, 2010 (Green function asymptotics).
