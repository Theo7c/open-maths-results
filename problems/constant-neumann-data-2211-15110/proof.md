# Convex counterexamples to two conjectures on constant Neumann data

31 December 2026. **Status: candidate proof, computer-assisted at some steps. Written and reviewed by AI only; no human has checked it.** Lean disproves both conjectures as worded in arXiv v2, over H¹ ([statements and limits](lean/REPORT.md), [replay log](lean/replay-log.txt)): the sector of radius 1 and angle 32/27 violates the inequality of Conjecture 1, and a 2 x 1 rectangle, with its long axis as the mirror line, refutes Conjecture 2 by a consequence of the source's own rectangle result. The note's stronger results (Theorem 1's range of limit values and zero limit, the equality Corollary, the angle 1.19 bounds of Theorem 2, the smooth examples of Theorem 3 and the exactly-one-mirror-line case of Theorem 4) are written arguments, computer-assisted where indicated, and are not in Lean. Novelty is not established and no priority is claimed. Who checked what is in [PROVENANCE.md](PROVENANCE.md).

The source is Y. Huang, Q. Li, Q. Li, R. Yao, *On Laplacian eigenvalue equation with constant Neumann boundary data*, [arXiv:2211.15110v2](https://arxiv.org/abs/2211.15110v2); journal version Math. Ann. 390 (2024) 4973-5004, [doi](https://doi.org/10.1007/s00208-024-02873-1).

Labels: PROVED (full argument here), CERTIFIED (proved with rigorous interval arithmetic), COMPUTED (floating point, not used in a proof), CITED.

## 0. Result
For a bounded Lipschitz planar domain Omega let P = perimeter, A = area, mu_2 = first nonzero Neumann eigenvalue,

- kappa_1 = inf { int|grad w|^2 / int w^2 : w in H^1(Omega), w != 0, int_{bdry} w = 0 };
- u_c = weak solution of -Lap u = c u in Omega, d_nu u = -1 on the boundary (nu outward), and **F(c) = c int_{bdry} u_c**.

**Theorem 1 (PROVED, with one CERTIFIED start value).** For every v in [0, 9.7] there is an angle a in (0, pi/2] such that the convex circular sector S(a) = {0<r<1, |theta|<a/2} has kappa_1 = mu_2 and lim_{c->mu_2} F(c) = v. For every sector P^2/(2A) = (2+a)^2/a >= 8. So the inequality of Conjecture 1 fails, and no positive constant can replace 1/2: the best constant is 0, and it is attained. (That the limit is >= 0 whenever kappa_1 = mu_2 is CITED from the source, Theorem 1.4. For the domains used here it is Lemma 2.)

**Corollary (PROVED, same certificate).** The equality statement in Conjecture 1 is false too: some convex sector has kappa_1 = mu_2 and lim F(c) = P^2/(2A) exactly, and a sector is neither a disc nor a regular polygon.

**Theorem 2 (CERTIFIED).** The sector of angle 1.19 radians has kappa_1 = mu_2 and 4.94 < F(mu_2) < 5.16, while P^2/(2A) > 8.55.

**Theorem 3 (PROVED).** The counterexamples can also be taken strictly convex with C^infinity boundary.

**Theorem 4 (PROVED, no computer).** There are convex domains whose only non-trivial symmetry is one reflection, whose mu_2 is simple with an *even* mode, and which have kappa_1 = mu_2. So Conjecture 2 of the source (the closing "even modes" conjecture) is false for domains with exactly one mirror line. Read literally, it already fails for a 2 x 1 rectangle; that follows from the source's own result on rectangles and is not a finding of this note (section 7).

## 1. What the source says
CITED from the LaTeX of arXiv v2 (29 April 2024). The printed journal text was not available to us, so its wording is unchecked.

> Conjecture 1. Let Omega be a convex domain in R^2 such that kappa_1 = mu_2. Then lim_{c->mu_2} c int_{bdry} u_c >= (1/2) P^2/|Omega|, with equality holding if and only if Omega is a disk or a regular polygon in R^2 with k sides, k >= 4.

> Conjecture 2 (end of section 9). Let Omega be a symmetric domain in R^2 with a line of symmetry. Suppose that mu_2 has only even modes. Then kappa_1 < mu_2.

- No smoothness, strict convexity or second mirror line is assumed. The paper's standing class is bounded Lipschitz domains, and sectors, rectangles and triangles are among its own examples.
- Our definitions and normalisation (sign of the data, factor c, P^2/(2A) in the plane) are the paper's.
- The paper treats sectors in section 9, to compare kappa_1 with mu_2. It proves kappa_1 < mu_2 just above the critical angle a0 = 1.1748... It does not evaluate F on sectors.

**How we read "even modes".** "Even" means even under reflection in the given line of symmetry. The source uses "odd with respect to the x-axis" and "anti-symmetric" in the same section in this sense. The conjecture does not say what happens if there are several such lines. We treat both readings: any line of symmetry (a rectangle is then a counterexample) and exactly one line of symmetry (Theorem 4). If the authors meant some further hypothesis that is not written, this note does not address it.

## 2. A variational formula for F
Let Omega be symmetric in a line and let H be the H^1 functions even in that line. Let m be the lowest nonzero Neumann eigenvalue with an even eigenfunction, and V = {z in H : int_Omega z = 0}. Put

    E_c(z) = int|grad z|^2 - c int z^2,    g(c) = inf_{z in V} [ E_c(z) + 2 int_{bdry} z ].

**Lemma 1.** Let 0 < c < m, with c not an eigenvalue having an odd mode. Then u_c is even and

    F(c) = P^2/A + c g(c).                                                         (1)

The right side is defined for all c in (0,m). It is continuous and strictly decreasing there. If mu_2 < m, then F(c) has the two-sided limit F(mu_2) := P^2/A + mu_2 g(mu_2) as c -> mu_2.

*Proof.* On V, int|grad z|^2 >= m int z^2, so E_c(z) >= (1-c/m) int|grad z|^2. Hence E_c is coercive on V and the infimum is attained at a unique z_c with int grad z_c.grad p - c int z_c p = -int_{bdry} p for p in V. Testing with z_c gives E_c(z_c) = -int_{bdry} z_c, so g(c) = int_{bdry} z_c. By uniqueness u_c is even. Testing its equation with 1 gives mean value P/(cA), and u_c - P/(cA) satisfies the equation of z_c. So F(c) = c[P^2/(cA) + g(c)].
Also g <= 0 (take z = 0), and g < 0 because int_{bdry} z is not identically 0 on V. As an infimum of functions affine and nonincreasing in c, g is concave, hence continuous on (0,m), and nonincreasing. So c g(c) is strictly decreasing. QED

**Lemma 2.** Suppose mu_2 < m (so every mu_2 mode is odd). Then kappa_1 = mu_2 if and only if F(mu_2) >= 0.

*Proof.* An odd mu_2 mode has zero boundary integral, so kappa_1 <= mu_2. Write c = mu_2. Take w with int_{bdry} w = 0 and split w = w_o + (t + z), with w_o odd, t constant, z in V. The boundary condition says tP = -int_{bdry} z. Parity and int z = 0 remove all cross terms:

    int|grad w|^2 - c int w^2 = E_c(w_o) + E_c(z) - c A (int_{bdry} z)^2 / P^2.

E_c(w_o) >= 0, since w_o has mean zero. By scaling, inf_{z in V} [E_c(z) + 2 int_{bdry} z] = -sup (int_{bdry} z)^2/E_c(z). So E_c(z) >= (int_{bdry} z)^2/|g(c)|, with equality for z_c. The expression is therefore nonnegative for all w exactly when 1/|g(c)| >= cA/P^2, that is, when F(c) = P^2/A - c|g(c)| >= 0. QED

This agrees with the paper's Theorem 1.4 (kappa_1 = mu_2 iff F > 0 on (0, mu_2)), since F is strictly decreasing. We do not rely on that theorem.

**Lemma 3 (upper bound).** If phi is an L^2-normalised even eigenfunction for m and b = int_{bdry} phi, then F(c) <= P^2/A - c b^2/(m-c) for 0 < c < m. *Proof.* Use z = t phi in g: t^2(m-c) + 2tb has minimum -b^2/(m-c). QED

## 3. Sectors: spectrum and continuity
Let 0 < a <= pi/2, nu = pi/a >= 2, and let j = j_{1,1} = 3.83170... be the first positive zero of J_1 = -J_0'. Let j'_{n,1} be the first positive zero of J_n' (n > 0).

**Spectrum.** Separation of variables gives the modes J_{k nu}(lambda r) cos(k nu(theta + a/2)), k >= 0. These are even in theta for even k and odd for odd k. The Rayleigh formula

    (j'_{n,1})^2 = min_f [ int_0^1 (r f'^2 + n^2 f^2/r) dr ] / [ int_0^1 r f^2 dr ]            (2)

is an infimum of affine functions of n^2, each with slope >= 1. So j'_{n,1} is continuous and strictly increasing in n, and j'_{n,1} >= n. With f = r^n, (j'_{n,1})^2 <= 2n(n+1).
- Even modes: k = 0 gives j^2; k >= 2 gives at least (j'_{4,1})^2 >= 16 > j^2 (as 2nu >= 4). So **m = j^2**, with mode phi = J_0(jr).
- Odd modes: the lowest is lambda(a) := (j'_{nu,1})^2, which decreases continuously in a.
- There is exactly one a0 with lambda(a0) = j^2, and lambda(a) < j^2 iff a > a0. For a in (a0, pi/2], mu_2 = lambda(a) < m. At a = 7/5, nu = 5pi/7 and 2nu(nu+1) = 14.559 < j^2 = 14.68, so **a0 < 7/5** (CERTIFIED, check C3).

**Lemma 4.** a -> F(mu_2(S(a))) is continuous on (a0, pi/2], and tends to -infinity as a decreases to a0.

*Proof.* Put theta = a t with |t| < 1/2. The condition int z = 0 becomes int int z r dr dt = 0, which does not depend on a. For even z,

    E_c(z) + 2 int_{bdry} z = p int int r z_r^2 + q int int z_t^2/r - s int int r z^2 + 2[ p int z(1,t) dt + int_0^1 (z(r,1/2)+z(r,-1/2)) dr ]

with (p,q,s) = (a, 1/a, ca). For each fixed z this is affine in (p,q,s). The set O of (p,q,s) with p, q > 0 for which the quadratic part is coercive on the fixed space V is open and convex. On O the infimum G(p,q,s) is finite, and it is an infimum of affine functions, so it is concave and hence continuous. By section 2, (a, 1/a, ca) lies in O whenever c < m. So F(mu_2(S(a))) = 2(2+a)^2/a + c G(a, 1/a, ca), with c = lambda(a), is continuous.
For the limit use Lemma 3. The unnormalised boundary integral of J_0(jr) is

    B(a) = a J_0(j) + 2 int_0^1 J_0(jr) dr.

It decreases in a, since J_0(j) < 0 (CERTIFIED, C1), and B(7/5) > 0.005 (CERTIFIED, C3). So for a0 < a <= 7/5, b^2 >= B(7/5)^2 / (a int_0^1 r J_0(jr)^2 dr) stays above a positive constant. Meanwhile m - c = j^2 - lambda(a) -> 0+. Hence F -> -infinity. QED

*Note on C1.* The script certifies that j in (3.8317, 3.8318) is the *first* positive zero of J_1. J_1 > 0 on (0,2] (alternating series) and on [2,3] (interval cover). On [3, 3.84] an interval cover gives J_0 < 0; at a zero of J_1 we have J_1' = J_0 < 0, so there is at most one zero there.

## 4. The start value, and proof of Theorem 1
**Lemma 5 (CERTIFIED).** For the quarter disc (a = pi/2), F(mu_2) >= F(pi^2) > 9.7.

*Proof.* Here nu = 2. J_2'(pi) < 0 (C2), so j'_{2,1} < pi and mu_2 < c := pi^2 < m = j^2. F is strictly decreasing, so F(mu_2) > F(pi^2). Use coordinates in which the domain is {x, y > 0, x^2+y^2 < 1} and take

    v = (sin pi x + sin pi y)/pi + alpha J_0(pi r).

Then -Lap v = pi^2 v, v is symmetric in x = y, and d_nu v = -1 exactly on both straight sides. Let eps = 1 + d_nu v. It vanishes on the sides, and on the arc

    eps = e0(theta) - alpha pi J_1(pi),   e0 = 1 + cos(theta) cos(pi cos theta) + sin(theta) cos(pi sin theta).

Choose alpha so that eps has mean zero on the arc.

*Lower bound.* Let w = u_c - v = w0 + z, with w0 constant and z in V. Then -Lap w = cw and d_nu w = -eps. Green's identity for v and w gives int_{bdry} w = int_{bdry} v eps + int_{bdry} w eps. Testing the equation of w with w gives int_{bdry} w eps = c w0^2 A - E_c(z) >= -E_c(z). Testing it with z gives E_c(z) = -int_{bdry} eps z <= ||eps|| (K E_c(z))^{1/2}, where K is any constant with int_{bdry} z^2 <= K E_c(z) on V. So E_c(z) <= K int eps^2 and

    F(c) >= c [ int_{bdry} v + int_{bdry} v eps - K int_{bdry} eps^2 ].                      (3)

*The constant K.* Let p be the incentre and rho = sqrt2 - 1 the inradius. Then (x-p).nu >= rho on the boundary: equality holds on the sides, and on the arc it is 1 - p.x >= 1 - |p| = 1 - sqrt2 rho = rho. Let R = max|x-p| = ((1-rho)^2 + rho^2)^{1/2}, attained at the corners on the arc (the tip is at distance sqrt2 rho, which is smaller). For z in V,

    rho int_{bdry} z^2 <= int div((x-p) z^2) <= 2||z||^2 + 2R ||z|| ||grad z|| <= (2/m + 2R/sqrt m) ||grad z||^2,

and ||grad z||^2 <= E_c(z)/(1-c/m). So K = (2/m + 2R/j)/(rho(1-c/m)) = 3.7615.

*Numbers.* All integrals in (3) expand as power series in pi with rational coefficients. [verify/start_certificate.py](verify/start_certificate.py) (standard library, exact rationals, outward rounding, explicit tails, about 1 s) gives int v = 0.996958, int v eps = 0.008343, int eps^2 = 0.005619 and F(pi^2) >= 9.7133. QED

**Proof of Theorem 1.** By Lemmas 4 and 5, F(mu_2(S(a))) is continuous on (a0, pi/2], exceeds 9.7 at pi/2 and tends to -infinity at a0. So it takes every v in [0, 9.7] at some a in (a0, pi/2]. There mu_2 < m, and Lemma 2 gives kappa_1 = mu_2. Lemma 1 gives the limit. S(a) is convex since a <= pi/2 < pi. P = 2+a and A = a/2, so P^2/(2A) = (2+a)^2/a = a + 4 + 4/a >= 8. QED

**Proof of the Corollary.** Put D(a) = F(mu_2(S(a))) - (2+a)^2/a. It is continuous on (a0, pi/2] and tends to -infinity at a0. At pi/2, (2+a)^2/a = pi/2 + 4 + 8/pi < 8.12, so D > 9.7 - 8.12 > 0. So D(a) = 0 for some a in (a0, pi/2). There F(mu_2) = P^2/(2A) > 0, and Lemma 2 gives kappa_1 = mu_2. QED

A bare counterexample needs only F(mu_2) > 0 at a = pi/2; the certified 9.7 leaves a very wide margin.

## 5. A named example (Theorem 2, CERTIFIED)
Take a = 1.19 and s = j'_{nu,1} ≈ 3.792818, so mu_2 = s^2 ≈ 14.38547 < j^2 ≈ 14.68197. [verify/named_sector.py](verify/named_sector.py) (python-flint/Arb, under 1 s) isolates s by signs of J_nu'. That is valid because the range searched lies below j = j_{1,1} (asserted in the script), while the second zero satisfies j'_{nu,2} > j_{nu,1} > j_{1,1}: the zeros of J_nu and J_nu' interlace, and j_{nu,1} increases with nu > 0 (CITED, [DLMF 10.21](https://dlmf.nist.gov/10.21)). So J_nu' changes sign only once there.

The trial function is a series sum r^{2k+1} h_k(theta) with h_0 = cos(theta)/sin(a/2). It has d_nu = -1 on both sides and solves the equation up to a residual rho_v = Lap v + cv, |rho_v| < 1e-35. Added to it are multiples of J_0(sr), J_{2nu}(sr)cos(2nu theta) and J_{4nu}(sr)cos(4nu theta). The script bounds each of these by the size of its coefficient, using |J_n(x)| <= 1 for real x and n >= 0 (CITED, [DLMF 10.14.1](https://dlmf.nist.gov/10.14.E1)). The argument of section 4, carrying the residual, gives, with l(p) = -int_{bdry} eps p + int_Omega rho_v p,

    F/c = int_{bdry} v - l(v) + l(1)^2/(cA) - E_c(z),   0 <= E_c(z) <= ( (K int eps^2)^{1/2} + ||rho_v||/(m-c)^{1/2} )^2.

K is as before, with incentre at distance d = 1/(1+S) from the tip and inradius S/(1+S), S = sin(a/2). F is monotone, so evaluating at both ends of the bracket for s is enough. Result: **4.9443 < F(mu_2) < 5.1593 < 8.5513 < P^2/(2A)**. The ratio is at most 0.6034, and F > 0 gives kappa_1 = mu_2. This check does not use Lemma 4 or an intermediate value argument, so it supports the disproof by a second route.

## 6. Smooth, strictly convex counterexamples (Theorem 3)
Let Omega = S(a*), where a* in (a0, pi/2] is an angle from Theorem 1 with F(mu_2(S(a*))) = 1. This choice uses only the standard-library certificate, not python-flint. (S(1.19) from Theorem 2 works equally well.) Let Omega_n -> Omega be C^infinity strictly convex domains, symmetric in the same line, converging in the Hausdorff sense. (For example, smooth the support function symmetrically and add a small ball.) Use polar coordinates about an interior point on the axis. The radial functions R_n are uniformly Lipschitz, R_n -> R uniformly, and R_n' -> R' almost everywhere. (The gauge functions of Omega_n are convex and converge locally uniformly to that of Omega. So their gradients converge at every point where the limit is differentiable, which is almost every direction, and R_n is the reciprocal of the gauge on the unit circle.) Pull everything back to Omega by the maps x -> x R_n/R. The coefficients of int|grad.|^2, int(.)^2 and int_{bdry} are bounded, uniformly elliptic, and converge almost everywhere (not uniformly, because Omega has corners).

*Claim: if c_n -> c, where c is not an even eigenvalue of Omega, then the even solutions u_n converge weakly in H^1 to u_c, and F_n(c_n) -> F(c).* If ||u_n||_{L^2} is bounded, coercivity bounds it in H^1. A weak limit solves the limit equation: the coefficients times a fixed gradient converge strongly by dominated convergence, and the L^2 and trace embeddings are compact. If ||u_n||_{L^2} were unbounded, normalising it to 1 would produce a non-zero even solution of the homogeneous problem at c, which is impossible. The same argument (fixed trial functions for the upper bound, weak compactness for the lower; in the even case the trial function is first corrected by its weighted mean on Omega_n, which tends to zero) shows that the lowest odd and lowest non-zero even eigenvalues converge.
*The lower semicontinuity used here.* Let A_n be the pulled-back gradient matrices, A_n -> I almost everywhere and bounded, and let p_n -> p weakly in H^1. Put B_n = A_n^{1/2}. For fixed psi in L^2, B_n psi -> psi strongly in L^2 by dominated convergence, so int B_n grad p_n . psi = int grad p_n . B_n psi -> int grad p . psi. Hence B_n grad p_n -> grad p weakly in L^2, and liminf int A_n grad p_n . grad p_n = liminf ||B_n grad p_n||^2 >= ||grad p||^2.

So for large n, mu_2(Omega_n) is still below m(Omega_n). Then F_n(mu_2(Omega_n)) -> F(mu_2(Omega)) = 1, and P_n^2/(2A_n) -> P^2/(2A) >= 8. Lemma 2 gives kappa_1 = mu_2 for large n. QED

## 7. The closing "even modes" conjecture (Theorem 4)
**A rectangle already breaks the literal wording. This is not a finding of ours:** it follows from the source's own result on rectangles, so the authors probably had a narrower statement in mind. For (-1,1) x (-1/2,1/2), mu_2 = pi^2/4 is simple with mode sin(pi x/2). That mode is even in the long axis y = 0, which is a line of symmetry, yet the source itself proves kappa_1 = mu_2 for rectangles. They may have meant domains with exactly one mirror line. That version is false too, and this is what Theorem 4 adds.

**Construction.** For t in R and small d > 0 let

    h(x) = 1 + d(-4x^2 + cos(t) x + sin(t) x^3),   Omega_{d,t} = { |x| < 1, |y| < h(x)/2 }.

- *Convex:* h'' = d(-8 + 6 sin(t) x) < 0.
- *Only one mirror line:* the boundary has exactly four corners, (±1, ±h(±1)/2), so any symmetry preserves their convex hull. That is a trapezoid or rectangle with vertical sides of length about 1 and other sides of length about 2. If h(1) != h(-1), its only non-trivial symmetry is y -> -y. If h(1) = h(-1), the only other candidates are x -> -x and the half-turn, and each would make h even. But cos(t) x + sin(t) x^3 is odd and never identically 0.

**Step 1.** Pull back to the 2 x 1 rectangle Q by (x,y) -> (x, h(x)y). These maps tend to the identity in W^{1,infinity} as d -> 0, uniformly in t, and depend continuously on t. So the forms int|grad.|^2 and int(.)^2 and the functional l = int_{bdry} vary norm-continuously. On Q, mu_2 = pi^2/4 is simple and the next eigenvalue is pi^2. So for small d and all t, mu_2 is simple, and its normalised mode phi_t, with sign fixed by int x phi_t > 0, depends continuously on t in H^1. By simplicity phi_t is even or odd in y, and int x phi_t != 0 forces **even**.

**Step 2: a zero boundary integral.** Let b(t) = int_{bdry} phi_t, which is continuous. The reflection x -> -x maps Omega_{d,t} onto Omega_{d,t+pi}, because cos and sin change sign. It carries phi_t to a mode whose sign must be flipped to keep int x phi > 0. So phi_{t+pi}(x,y) = -phi_t(-x,y), and **b(t+pi) = -b(t)**. Hence b(t*) = 0 for some t* = t*(d).

**Step 3: kappa_1 = mu_2 at t*.** Write c = mu_2, phi = phi_{t*}, l = int_{bdry}. The operator T = (int grad.grad - c int . .) + (phi, .)(phi, .) on H^1 is invertible, since c is simple with mode phi. Solve T u = -l. Testing with phi gives (u,phi) = -l(phi) = 0, so u solves the equation at c. All its solutions have the same boundary integral, because b = 0. As d -> 0, T and l converge in norm to the operator and functional of Q. For every t let Phi(t) := c l(T^{-1}(-l)), with T, l, c those of Omega_{d,t}. (Only where b(t) = 0 does this solve the original problem at c. There Phi = F(mu_2).) So Phi converges, uniformly in t, to the value for Q. For Q an explicit solution is

    u = (2/pi)[ cos(pi x/2) + cos(pi y/2)/sin(pi/4) ],   giving F = (pi^2/4)(32/pi^2 + 8/pi) = 8 + 2pi > 0.

So F(mu_2) = Phi(t*) > 0 for small d. Now repeat Lemma 2 with w = t0 + beta phi + z, where int z = int z phi = 0 and t0 is constant. Since l(phi) = 0, phi drops out of the boundary condition, and since E_c(phi) = 0 it drops out of the form. The form E_c is coercive on these z because c < mu_3. The same algebra gives int|grad w|^2 >= c int w^2 whenever F(mu_2) >= 0. So kappa_1 >= mu_2, and phi itself (l(phi) = 0) gives kappa_1 <= mu_2. QED

By the paper's own Theorem 1.1, b = 0 means that u_{mu_2} exists. As a limit of F(c), use c -> mu_2 with b = 0: the phi-component of u_c is 0, so F is continuous there. These domains do *not* violate Conjecture 1: the ratio F/(P^2/(2A)) is near (8+2pi)/9 = 1.587.

## 8. Floating-point cross-check (COMPUTED, not used in any proof)
[verify/crosscheck.py](verify/crosscheck.py) uses polynomial Galerkin, a method unrelated to the certificates.

| sector angle | mu_2 (odd) | first even | F(mu_2) | ratio to P^2/(2A) |
|---|---|---|---|---|
| pi/2 | 9.32836 | 14.68197 | 10.3422 | 1.2741 |
| 1.40 | 11.14277 | 14.68197 | 10.0021 | 1.2113 |
| 1.25 | 13.30793 | 14.68197 | 9.1200 | 1.0793 |
| **1.19** | 14.38547 | 14.68197 | **5.1590** | **0.6033** |
| 1.18 | 14.57960 | 14.68197 | -4.1225 | -0.4811 (here kappa_1 < mu_2) |

The 1.19 value lies in the certified interval. The rectangle gives 14.28318531 = 8+2pi. For Theorem 4 at d = 0.05, b changes sign between t = 0.524 and 1.047, with zero t* = 0.659904; there mu_2 = 2.68933, the next y-even eigenvalue is 10.0858, F = 13.4699 and the ratio is 1.5869. That d = 0.05 counts as "small enough" is only computed; Theorem 4 itself gives no explicit d.

## 9. Attempts to break the argument
- *Is F(mu_2) really the limit in the conjecture?* Yes. b = 0 for the odd mu_2 mode, F is continuous through mu_2, and the limits from both sides agree.
- *Is kappa_1 = mu_2 really true so close to a0, where the paper proves kappa_1 < mu_2?* The two are consistent. Just above a0, F < 0 and kappa_1 < mu_2. As a grows, F passes 0 and kappa_1 = mu_2 from then on wherever F >= 0. The counterexamples lie just past that point. Theorem 2 certifies one directly.
- *Multiplicity:* mu_2 is simple for a > a0, and no mode of order 2nu interferes because a <= pi/2.
- *Corners:* only weak formulations, the trace theorem and the divergence theorem on Lipschitz domains are used. Theorem 3 removes the corners.
- *Normalisation:* our F gives P^2/A as c -> 0, as in the paper's Theorem 1.2, and the paper's rectangle formula gives 8+2pi for the 2 x 1 rectangle, as here.

## 10. What stays open
- Conjecture 1 under extra hypotheses, for example two mirror lines.
- Which convex domains with kappa_1 = mu_2 satisfy the inequality.
- When exactly equality holds. The Corollary shows that the proposed list (disc and regular k-gons, k >= 4) is incomplete; the note does not check the shapes on the list.
- An explicit d in Theorem 4. The value d = 0.05 is computed only.
