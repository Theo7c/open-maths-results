# fractions above 1/2
"Certified" = interval arithmetic on boxes covering the whole stated range.

## Statement
1. PROVED (computer-assisted): the half-cap inequality K(L) < lambda_D(L0) for EVERY n >= 4 and EVERY L in [pi/2, pi).
2. PROVED (computer-assisted), given Kristaly's Theorem "fundametal-tones-double" (CITED, its proof not audited): for n = 4 the conjecture holds for every fraction >= 1/2, by a new argument replacing his step. So v_4 < 1/2.

## 1. Kristaly's criterion, exactly (2204.11455v1, section 6; label necessarily-1)
Lambda(Omega) >= min over V(a)+V(b)=V(L) of lambda(a,b)^4, where lambda(a,b)^2 =: k(a,b) is the first zero in K of
S = h(a)+h(b), h(t) = sin^m t (I'/I - J'/J), Lap I = K I, Lap J = -K J, both regular at the pole.
K(L) = k(0,L) = sqrt(clamped value). f1(t)^2 = lambda_D(t). For each K-interval between poles h is increasing in K.
Claim in the paper: "lambda_D(L0) >= K(L)", 2V(L0)=V(L), is sufficient at that SAME L. No other L' is needed. v_n is the fraction of sup of the failing set, so "v_n < 1/2" would need strict inequality for all L >= pi/2.
The proof of sufficiency says "a similar computation as in Karp and Sitnik shows dS/dalpha < 0 for every alpha in (0,alpha_0)". No computation is given.

## 2. Half-cap inequality: PROVED for all n >= 4, L in [pi/2,pi)
Scaling: eps = 1/n, zeta = sqrt(n) cos t, alpha = -sqrt(n) cos L, G u = (1-eps zeta^2)u'' - zeta u' (= Lap/n), weight w = (1-eps zeta^2)^(1/(2 eps)-1). eps = 0 is the Gaussian limit, included as a box edge.
**Lower bound (Lemma B, by hand).** Let b = sqrt(n) cos L0 > 0 and 1 < nu < 2+2 eps with 2(nu-1)^2 <= nu(1+2 eps nu) b^2. Then lambda_D(L0) >= n nu.
Proof: phi = (zeta-b)(zeta+b+c), c = 2(2+2eps-nu) nu b/(nu-1)^2 > 0, is positive in the cap and zero on its edge. -G phi - nu phi = (2+2eps-nu)zeta^2 - (nu-1)c zeta + nu(b^2+cb) - 2 has discriminant <= 0 exactly under the hypothesis. Integrate against the first eigenfunction (Barta).
**Upper bound.** Trial u = y^2+c1 y^3+c2 y^4, y = zeta+alpha, lies in H^2_0. By M_k(1+(k-1)eps) = (k-1)M_{k-2} + (-alpha)^{k-1}E, all moments reduce to M_0 and M_1 = E = (1-eps alpha^2)^(1/(2 eps)). M_0 = r0(eps) + int_0^alpha w.
r0 = sqrt(pi/2) times a factor between sqrt(1+eps/2) and sqrt(1+eps/2+eps^2/8). Proof: g(x) = (Gamma(x+1)/Gamma(x+1/2))^2 divided by x+1/4 decreases to 1 along x -> x+1, and divided by x+1/4+1/(32x) increases to 1; sympy differences -1/16 and (3x+4)/(128x(x+1)). r0 increases in eps because psi(N+1/2)-psi(N) > 1/(2N).
**Sweep.** K(L) and lambda_D(L0) both decrease in L. On [alpha_i,alpha_{i+1}] certify K(alpha_i)/n < nu <= lambda_D(L0(alpha_{i+1}))/n. b is bounded below through int_0^b w + (1/2)int_0^alpha w = r0/2. For alpha >= 0.9: K < n < lambda_D(L0), since L0 < pi/2.
**Certificate:** b-halfcap-cert.py, 14 alpha strips, all real eps in [0,1/4], 3473 boxes, smallest 2^-14, about 90 s in three calls (`4 0 5`, `4 5 10`, `4 10 14`). There is no large-n remainder.
Margins of these bounds (floating): 0.59% at the hemisphere for n = infinity, 10% for n = 4. The true margins are 2.2% and 11%.

## 3. Obstruction: the criterion is not sufficient for any n >= 5 (PROVED by hand)
Put p = -J'/J, q = I'/I, D = p^2-q^2. Riccati gives h' = sin^m (2K+D). Fix K = K(L), let v = V(a) and b = b(a). Since h(L) = 0, the 2K terms cancel:
S(K(L)) = int_0^v [D(a(v')) - D(b(v'))] dv'.
Near the pole p-q = 2K^2 a^3/(n^2(n+2))+..., so D(a) = 4K^3 a^4/(n^3(n+2)) (1+o(1)), of order v^(4/n). At L, p = -q, so D(b) = O(v).
For n >= 5, 4/n < 1, hence S(K(L)) > 0 for small a. S rises from -infinity just above f1(b)^2, and f1(b)^2 < K(L) for b near L, so its zero lies below K(L) (S > 0 on (0, f1(b)^2), so there is no earlier zero to miss; if a pole lay below K(L), a zero would occur even earlier): k(a,b) < K(L). QED, for every L in (0,pi).
In words: a small second cap adds order a^(n+4) to int u^2 but costs only order a^(2n).
Floating check (b-twocap-deficit.py, 40 digits, hemisphere), k(a,b)/K(L)-1: n=5: -3.0e-10 (a/L=0.1); n=10: -4.8e-5 (0.5); n=30: -4.7e-4 (0.75, small cap 3% of the volume). n=4: +6.4e-8 (0.1), +3.5e-4 (0.3). n = 6 and L = 0.7 pi also fails.
For n = 4 both orders are v; small a gives S < 0 iff K^2/96 < q(L)/sin^3 L.
Not affected: n = 2, 3 at small a (4/n > 1). The rest of his n = 2, 3 step was not checked.
No erratum was found (one web search; arXiv has v1 only). The published GAFA version was not opened.

## 4. n = 4, every L with K(L) <= 7.2, so every L >= pi/2 (PROVED given the cited two-cap theorem)
Goal: S(K(L)) < 0 for every 0 < a <= b with K = K(L), J(b) < 0. Then k(a,b) > K(L). If J(b) >= 0, k(a,b) >= f1(b)^2 >= K(L) already.
(a) q >= K sin t/4 for K <= 8: the right side is a Riccati subsolution, with residual <= -K(1-cos t)^2/2.
(b) Y = -h(b) > 0 solves dY/dv = 2K + 2qY/s^3 + Y^2/s^6 >= 2K + KY/2 + Y^2, Y(0) = 0. So Y >= y, the solution with equality. y blows up at v*(K) = int_0^inf dy/(2K+Ky/2+y^2), so V(a) < v*(K) always. L has dropped out.
(c) X = h(a) solves dX/dv = 2K + (p-q)X/s^3. X < y follows if, whenever V(a) < v*(K) and a <= pi/2,
   (C) J(a) > 0 and p(1/s^3 - s^3) < K/2 + q(1/s^3 + s^3),
   since then (y-X)' > (y-X)(K/2+X+y). a <= L0 < pi/2 holds. So S = X - Y < 0.
(d) (C) for s^2 <= 3/10, by hand: (K s/4)(1+2s^2) is a supersolution for p, residual at least (K/4) S(8-15S-11S^2) > 0 with S = s^2; then (1+2S)(1-S^3) < 1+2S+S^3.
(e) (C) for the rest: b-n4-cert.py, boxes in (K,x), x = sin^2(a/2) in [0.08,1/2], 0 < K <= 7.2: 463 boxes checked, 26 excluded by V(a) > v*, 5 s. (J > 0 at a box corner rules out an earlier zero because K <= 7.2 < 18, the second radial Dirichlet value of the hemisphere.) It uses that p/K and s^3 p increase, q/K decreases in K and s^3 q increases in a. K(pi/2) < 7.2 is certified there.
Weakest place: K = 7.2 near v*, sides 3.31 against 3.63 (floating).
Equality: only a = 0 survives, so u has one sign and Kristaly's equality argument applies (CITED).
Combined with the conditional theorem of round 1: n = 4 at ALL fractions would follow from (R) for n = 4 alone.
