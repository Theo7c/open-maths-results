# n = 5 with the extended Q; fractions 9/10 and 99/100

Notation (as in [roundI-notes.md](roundI-notes.md)): s = k - Lambda z, c = k/Lambda, f = -Lap u = Lambda z - k + delta. Measure = volume/|S^4|, V(r) = int_0^r sin^4, V = V(R) = |Omega|. K = Lambda*^(1/2). ||.|| is the L^2 norm.

## 1. The function Q and the kink
  Q = |grad u|^2 + u delta - h(z) - J(u) j(z),   h(0) = j(0) = 0, so Q = 0 on the boundary.
J(u) = u for u <= U2; J' falls linearly from 1 to 0 on [U2, U2+W]; J constant afterwards. So J <= Jm = U2 + W/2, 0 <= J' <= 1, J'' = -1/W or 0.
**Identity** (o-sym.py, exact radial check, residual 0; in general Bochner and the product rule):
Lap Q = 2|D^2u|^2 + [2(n-1) - J''j]|grad u|^2 + (s-delta)delta - J'j(s-delta) + (h'+Jj')u - 2(Lambda+J'j') grad u.grad z - (h''+Jj'')|grad z|^2.
**Choice.** 0 < q < 1, z1 = qc, D = t Lambda, r = t(1/q-1)Lambda. j = -r z for z <= z1 (also for z < 0, so there is no kink at 0), j = D(z-c) for z >= z1; continuous at z1.
G1 = 8 - tk(1-q)/W > 0. This is a lower bound for 8 - J''j, since j >= -tk(1-q) on [0,c], and -J''j >= 0 where j >= 0.
 z >= z1: h' = 2e1(c-z), e1 = Lambda^2(1+t)^2/(2G1).
 z < z1:  h' = 2e1(c-z1) + Jm(r+D) + A0 + 2e0(z1-z), 2e0 = Lambda^2/G1, A0 >= 0 free. B = h'(0).
So 0 <= Lambda+J'j' <= Lambda(1+t) above z1, 0 <= Lambda+J'j' <= Lambda below it (r <= Lambda), and off {z = z1} the gradient terms are >= 0 by completing the square.
**At z1:** j' jumps by +(r+D), h' by at most -Jm(r+D). So -(h''+Jj'')|grad z|^2 has on {z = z1} the density (Jm - J(u))(r+D)|grad z| or more, >= 0 for EVERY u, because J <= Jm. (To avoid measures: mollify j' at z1 and take h'' = -Jm j'' + the old part; errors tend to 0.) **Kink closed.**
Price: h' rises by Jm(r+D) below z1, which lowers the tolerance eta. At n = 5 there is room.

**Zero-order terms.** 2|D^2u|^2 >= (2/5)(s-delta)^2. Here |.2s + J'j| <= .4|s| (for z >= 0: |j| <= t|s| with t <= .4, and [R13] j and s have opposite signs, so .2s + J'j lies between .2s and (.2-t)s; |j| <= .2 s for z < 0 as r <= .2 Lambda), so the delta terms cost at most .04 s^2 + 1.6 delta^2. What is left, with p = .36:
  p s^2 - J'j s + (h' + Jj')u.                                              (*)
Proposition N1 rechecked: signs right; with mu = 0 its first condition is (a) below with p for 2/n.
- **z >= z1, u <= U2:** (*) >= (p+t)s^2 + (2e1/Lambda)su + Du^2 (for J' = 1), >= 0 for all u, z if (a) Lambda(1+t)^4/(4 G1^2) < t(p+t).
- **z1 <= z <= c, u > U2:** all terms >= 0.
- **z > c, u > U2:** (*) >= -(e1^2/(p Lambda^2)) u^2. BAD+.
- **z < z1, u >= 0:** >= 0, as h' >= r Jm and r|z|s <= .2 s^2 for z < 0.
- **0 <= z <= z1, u < 0:** >= 0 when |u| <= eta, if (b) p s^2 + r z s >= h'(z) eta + (r + 10e0^2/Lambda^2) eta^2 on [0,z1]. If |u| > eta: (*) >= -(B/eta + r)u^2. BAD-.
- **z < 0, u < 0:** p s^2 - r|z|s - .1 Lambda^2 z^2 >= p k^2 and 2e0|z||u| <= .1 Lambda^2 z^2 + 10 e0^2 u^2/Lambda^2, so (b) at z = 0 suffices for |u| <= eta; else (*) >= -(B/eta + r + 10e0^2/Lambda^2)u^2. BAD-.

## 2. Bad points, and the end
Suppose Lambda <= Lambda*. lam1 = first Dirichlet value of the cap. D- = {u<0}, |D-| <= nu (section 3).
- u <= U1 + e+, e+ = G_Omega|delta|, ||e+|| <= ||delta||/lam1 (Faber-Krahn). With U2 = (1+kap)U1, u > U2 gives u <= (1+1/kap)e+. So BAD+ <= A+ e+^2, **A+ = e1^2(1+1/kap)^2/(p Lambda^2)**.
- On D-: -Lap(-u) = k - Lambda z - delta, so u- <= kT(nu) + e-, T(nu) = maximal torsion of a ball of measure nu (Talenti), e- = G_{D-}(Lambda z- + |delta|), ||e-|| <= T(nu)(Lambda||z-|| + ||delta||) (first Dirichlet value >= 1/T(nu)). If (c) eta >= 2kT(nu), then |u| > eta gives |u| <= 2e-. So BAD- <= A- e-^2, **A- = 4B/eta + 4r + 40e0^2/Lambda^2**.
- ||z-|| <= gY: z- <= G_Omega(u- 1_N) on N. g^2 = value at the centre of G*(G*1_ball(nu)), G* the cap's Green operator (Schur test). Then the proof of I2 gives
  ||delta||^2 + Lambda^2 Y^2/kfac <= 2 Lambda k int z-,  kfac = 1/(1/Lambda* - g^2),   (1')
 hence Y||delta|| <= k kfac^(1/2) int z-. This uses |D-|, not |N|.
**End.** Lap Q >= -Theta, Theta = 1.6 delta^2 + A+ e+^2 + A- e-^2, so Q <= G_Omega Theta and int_N Q <= tau int Theta, tau = maximal torsion of the cap (so **no bound on |N| is needed**). On N, Q >= u delta + (B - r Jm)z-. So N is empty if
  (d) tau 2 Lambda k [1.6 + A+/lam1^2 + 2A- T(nu)^2 (1 + g^2 kfac)] + k kfac^(1/2) < B - r Jm.
Then z >= 0 and Lemma H1 finishes, with equality only for a cap. Raising A0 helps (d) until (b) and (c) stop it.

## 3. Explicit bounds from Lambda <= Lambda*
- Lambda >= lam1^2. c <= c_hi = ||G*1||/V, k = Lambda c.
- ||delta|| <= k dk, dk^2 = V g^2 kfac, from (1') and int z- <= V^(1/2) gY.
- u - G_Omega delta = G_Omega(Lambda z - k) <= U1 = int_0^R (Lambda*||G* 1_{B_r}|| - k_lo V(r))+ / sin^4 r dr (Talenti).
- ||z+||^2 >= 1/Lambda* - g^2, because f is orthogonal to the harmonic k - delta: ||Lambda z||^2 = Lambda + ||k-delta||^2.
- z = G_Omega(u - G_Omega delta) + G_Omega G_Omega delta. The first part is <= Z1 = int_0^R min(V(r)^(1/2)(1 + ||delta||/lam1), U1 V(r))/sin^4 r dr; the second has norm <= err = Lambda* c_hi dk/lam1^2. So c >= (||z+||^2 - ||z+|| err)/(Z1 V). Iterate with k_lo = lam1^2 c_lo.
- **Where the CITED two-cap theorem enters: only for |D-| <= nu.** Choose the sign so that D- is the smaller part. If its share of Omega were p > nu/V, then with V(a) = pV, V(b) = (1-p)V, the certificate gives S(K*;a,b) < 0 or J(b) >= 0, so the two-cap minimum exceeds Lambda*, and the theorem gives Lambda(Omega) > Lambda*. Can it be avoided? One would need a small bound on |D-| from (1') and near-equality in H1. Not tried; GAP.
- **Disconnected Omega:** some component W has Lambda(W) = Lambda(Omega). Enlarge W to a smooth connected Omega'' of measure V that is not a cap ([R13] it exists: W is a proper part of Omega with |W| < V, so join small smooth pieces of the rest to W by thin tubes, choosing their size to reach V exactly and their shape so that the result is not a ball; keep smooth boundary); Lambda(Omega) >= Lambda(Omega'') > Lambda*. In connected Omega, u is analytic, so {u=0} is null.

## 4. The certificates (COMPUTED with verified bounds)
- o-ball.py: 50-digit interval arithmetic for R, a lower bound for lam1, and K*, including a check that no smaller zero exists. [R13] K* is the zero between the first and second Dirichlet values of the cap, below the next pole; the boxes now overlap the final bracket.
- [R13] The series tail in o-cert-cap.py is now a proved bound (see its docstring).
- o-cert-cap.py: S < 0 at the starting share, then dS/dv = D(a) - D(b) < 0 on boxes up to share 1/2 or J(b) >= 0.
- o-cert-close.py: for every (Lambda,k) in the box of section 3 (24 x 24 cells) finds t, q, kap, W, A0 with (a) to (d).
| fraction | K* | share nu/V | cap boxes | T(nu) <= | U1 <= | c in | ratio in (d), worst accepted |
|---|---|---|---|---|---|---|---|
| 9/10 | 3.72243017878... | 1.8e-10 | 3 x 128 | 2.47e-5 | 11.4 | [.0363,.667] | 3.88 |
| 99/100 | 2.18283913907... | 7.81e-17 | 3 x 256 | 7.31e-8 | 39.6 | [.0413,2.54] | 1.054 |
All passed. The ratio must exceed 1; the search stops at the first parameters above 1.05, so 1.054 is not the best possible.
**Trusted, not interval arithmetic:** the radial integrals in o-cert-close.py are one-sided Riemann sums of monotone data in doubles, inflated by 1e-9. I judged rounding to be about 1e-12; that is an estimate, not a proof. [R13] The reviewer redid this step with outward rounding: all 400 cells pass at both fractions (worst ratios 1.042, 1.041).
Commands: `o-cert-cap.py 9 10 1.8e-10 i 3` (i = 0,1,2), `o-cert-close.py 9 10 1.8e-10`; `o-cert-cap.py 99 100 7.81e-17 i 3`, `o-cert-close.py 99 100 7.81e-17`. Each about 15 to 35 s.
