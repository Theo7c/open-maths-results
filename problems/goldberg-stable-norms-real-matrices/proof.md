# A norm on real n x n matrices is stable if and only if it is spectrally dominant

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The theorem is [Lean-verified](lean/README.md). Not peer reviewed. Novelty and priority are not established.

## Statement

||.|| is the Euclidean operator norm, rho the spectral radius, n >= 1. A norm N on R^{n x n} (as a vector space) is
*stable* if there is sigma with N(A^k) <= sigma N(A)^k for all A and k >= 1, and *spectrally dominant* if N(A) >= rho(A) for all A.

**Theorem 1 (Goldberg's conjecture).** A norm on R^{n x n} is stable iff it is spectrally dominant.

**Theorem 2.** Let S in R^{n x n} be convex, contain {E : ||E|| <= delta} for some 0 < delta <= 1, and satisfy rho(A) <= 1 for all
A in S. Then ||A^k|| <= C(n) delta^{-3} for all A in S, k >= 0. (Neither symmetry nor boundedness of S is assumed.)

**Theorem 2 => Theorem 1.** If N is stable, rho(A) = lim N(A^k)^{1/k} <= N(A). Conversely let N be spectrally dominant and
m||A|| <= N(A) <= M||A||. S = {N <= 1} is convex, rho <= 1 on S, and S contains the ball of radius delta = min(1, 1/M). By Theorem 2,
N(A)=1 gives N(A^k) <= M C(n) delta^{-3}. Scale for general A != 0. []

**Kreiss matrix theorem (CITED: Kreiss 1962; constant e n: Spijker, BIT 31 (1991)).** If rho(A) <= 1 and
||(z-A)^{-1}|| <= C/(|z|-1) for all complex |z|>1, then ||A^k|| <= e n C for all k >= 0.

So it suffices to prove, for A in S and |z|>1, with R(z) = (z-A)^{-1},

  (*)  ||R(z)|| <= C'(n) delta^{-3} / (|z|-1).

## Step 1: real perturbations (PROVED)

For v = v1 + i v2 (v1, v2 real) let s(v) be the smallest singular value of the real n x 2 matrix [v1 v2], i.e. the minimum of
|a v1 + b v2| over real a^2+b^2=1.

**Lemma 1.** For A in S and |z|>1: |(z-A)v| >= delta s(v) (|z|-1) for every complex v. If z is real, |(z-A)v| >= delta (|z|-1)|v| for every real v.

Proof. Suppose the first fails; then s(v)>0. As t decreases to 1/|z|, t/(1-t) decreases to 1/(|z|-1), so some t in (1/|z|,1) has
|c| <= delta s(v) for c = (t/(1-t))(z-A)v. As v1, v2 are independent, E = [c1 c2][v1 v2]^+ is real, Ev = c and ||E|| <= |c|/s(v) <= delta.
So E in S, hence X = tA + (1-t)E in S. But Xv = tAv + t(z-A)v = tz v with v != 0, so rho(X) >= t|z| > 1, a contradiction.
For z and v real use c real and E = c v^T/|v|^2. []

Hence ||R(x)|| <= 1/(delta(|x|-1)) for real |x|>1 (R(x) is real, so its norm is attained on a real vector).

## Step 2: from the real axis to the complex plane (PROVED)

Fix A in S with eigenvalues lambda_k = 1 + mu_k and a_k = |mu_k|. As |lambda_k| <= 1, Re mu_k <= 0.

**Lemma 2.** With K = 2^n 11^{n-1}, for every complex w != 0 with 1+w not an eigenvalue,

  ||R(1+w)|| <= (K / (delta |w|)) prod_k (|w|+a_k)/|w-mu_k|.

Proof. Q(w) = adj(1+w-A) is a matrix polynomial of degree <= n-1 with Q(w) = prod_k (w-mu_k) R(1+w). For real s>0, Step 1 gives
||Q(s)|| <= prod(s+a_k)/(delta s). Put x=|w|. On s in [x,2x] this is at most H = 2^n prod(x+a_k)/(delta x).
For unit vectors e,f the scalar polynomial q = f*Q e has degree <= n-1 and |q| <= H on [x,2x]. In the coordinate u = (s-3x/2)/(x/2) the interval is
[-1,1], and the point w has |u| <= 5. By Bernstein's inequality |q(w)| <= H (|u|+sqrt(|u|^2+1))^{n-1} <= 11^{n-1} H. Divide by prod|w-mu_k|. []

Always a_k <= |w|+|w-mu_k|, so each factor is at most 1 + 2|w|/|w-mu_k|.

## Step 3: the resolvent bound (PROVED)

Let |z|>1. We may assume Re z >= 0 (otherwise replace A, S, z by -A, -S, -z: the hypotheses and (*) are unchanged) and Im z >= 0
(||R(conj z)|| = ||R(z)|| as A is real). Put w = z-1; |w| >= |z|-1 > 0.

**Case I: |w-mu_k| >= |w|/2 for all k.** Every factor is <= 5, so ||R(z)|| <= 5^n K/(delta |w|) <= 5^n K/(delta(|z|-1)).

**Case II: |w-mu| < |w|/2 for some eigenvalue 1+mu.** First,

  Im z > |w|/2.

If Re w >= 0, then Re mu <= 0 gives Re w <= |w-mu| < |w|/2, so (Im w)^2 > (3/4)|w|^2. If Re w = -u < 0, then u <= 1 since Re z >= 0, and
1 < |z|^2 = 1-2u+|w|^2, so u^2 <= u < |w|^2/2 and (Im w)^2 > |w|^2/2.

*A contour.* Radii r in [|w|/4, |w|/2] with | |w-mu_k| - r | < |w|/(16n) for some k have total length at most n * 2|w|/(16n) = |w|/8 < |w|/4.
Choose r avoiding them all, and let G be the circle |zeta-w| = r. On G: |w|/2 <= |zeta| <= 3|w|/2 and |zeta-mu_k| >= |w|/(16n), so each factor in Lemma 2 at
zeta is <= 1+48n <= 49n, and

  ||R(1+zeta)|| <= L/(delta|w|) on G,  L = 2K(49n)^n.

*The projection.* Let P be the spectral projection of A for the eigenvalues inside 1+G. Then ||P|| <= r L/(delta|w|) <= p := L/(2 delta).
R(1+zeta)(I-P) is analytic inside G, so the maximum principle gives ||R(z)(I-P)|| <= (1+p)L/(delta|w|).

*The range of P.* Since Im z > |w|/2 >= r, the disc bounded by 1+G lies in the open upper half plane. As A is real, conj(P) is the spectral projection for the
conjugate disc, which is disjoint from it, so P conj(P) = 0. Let 0 != v = Pv = v1+i v2. Then P conj(v) = P conj(P) conj(v) = 0. For real a^2+b^2=1,
y = a v1 + b v2 = ((a-ib)/2) v + ((a+ib)/2) conj(v), so Py = ((a-ib)/2) v and |y| >= |v|/(2||P||) >= |v|/(2p). Thus s(v) >= |v|/(2p).
By Lemma 1, |(z-A)v| >= delta(|z|-1)|v|/(2p) on range P. For any u take v = R(z)Pu, which is in range P and has (z-A)v = Pu:

  ||R(z)P|| <= 2p ||P|| / (delta(|z|-1)) <= 2p^2/(delta(|z|-1)).

(If P=0 this term is absent.) Adding, ||R(z)|| <= [(1+p)L + 2p^2]/(delta(|z|-1)), and p = L/(2 delta), delta <= 1, give (*). []

## Why the earlier methods did not give this

Friedland-Zenger and Friedland's "Stable convex sets" use a supporting functional of the set {Ax : A in S}, which needs S to be invariant under complex
rotations (or all eigenvalues real). For real S a real perturbation cannot control a nearly real vector v at a non-real z. Step 2 handles exactly that situation
by using the resolvent on the real axis, where real perturbations suffice.

## Checks (COMPUTED, floating point, check.py; not used in the proof)

- Lemma 1's construction: 20000 random cases n=2..4, largest relative residual 1e-16, no violation of the bound on ||E||.
- 2x2 matrices [[cos t, K sin t], [-(sin t)/K, cos t]] near +-1, K up to 1000: sup||A^k|| ~ K, and a sampled upper bound for the admissible delta is ~ 2.1/K,
  as Theorem 2 requires (the bounds cannot stay fixed while K grows).
- 60 random 3x3 matrices with a conjugate pair and a real eigenvalue clustered near 1 (sup||A^k|| up to 1.5e6): sup||A^k|| * d_up is at most 357, where
  d_up is only a sampled upper bound for the admissible delta. No contradiction found. This is weak evidence; it does not test the exponent 3.

## Limits

The constant is far from sharp and depends on the norm through delta, as it must. Nothing is claimed for norms on proper real subalgebras: there the theorem
fails already in the complex case (Rodriguez Palacios 2000, per its zbMATH review), and Lemma 1 needs arbitrary real E.
