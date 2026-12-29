# Partial subadditivity of quantum Tsallis entropy: non-integer q > 2

Status: reviewed by AI only (final review by GPT Sol; see PROVENANCE.md); not peer reviewed; the claim, not each step, is checked in Lean (see lean/README.md). Continues PROOF.md (Prop. A is used, nothing else there).
Notation: r = q-1, s = r-1. (L_r): w^r + w_A^r (x) I <= I + I (x) w_B^r for every state w on A (x) B.
By Prop. A, (L_r) for all states gives the conjecture for q = 1 + r, all dimensions, all rho, all T >= 0.

**Theorem 4.** (L_r) holds for all states and 1 < r <= 2. Hence the conjecture holds for 2 < q <= 3. (PROVED here, s.1-2)
**Theorem 5.** (L_r) holds for all states and all r >= 2. (PROVED here, s.1 and 3-6; uses Lemma 2)
With PROOF.md Theorem 1 (r <= 1) this gives the conjecture for every real q > 1, all finite dimensions, all rho, all T >= 0.
The integer case is reproved, so PROOF.md s.3-4 are not needed.

## 1. Block reduction (PROVED, all r > 1)
By continuity take w > 0. Work in an eigenbasis of a = w_A, eigenvalues a_j > 0, sum a_j = 1 (dim A = 1 is trivial).
Write w = GG\*, G invertible, G = column (G_j), w_jl = G_j G_l\*. Put b = w_B = sum_j G_j G_j\*, sigma_j = G_j\* G_j,
R = G\*G = sum sigma_j. Then Tr sigma_j = a_j and w^r = G R^s G\*. Let U_j = 1 - a_j^r + b^r > 0, U = (+)U_j.

**Lemma 1.** If G_j R^s G_j* <= a_j U_j for every j, then w^r <= U, i.e. (L_r).
Proof. The hypothesis gives R^{s/2} G_j* U_j^{-1} G_j R^{s/2} <= a_j (M >= YY* implies Y* M^{-1} Y <= I). Sum over j:
R^{s/2} G* U^{-1} G R^{s/2} <= I, i.e. G R^s G* <= U. QED

Fix j, drop the index, e = 1 - a. Put W = G_j G_j* (Tr W = a, so 0 <= W <= a) and beta = b - W >= 0, Tr beta = e, so
0 <= beta <= e. Likewise R = sigma + kappa, kappa >= 0, Tr kappa = e, so R <= sigma + e.

## 2. Proof of Theorem 4: 0 < s <= 1
x^s is operator monotone (CITED, Loewner-Heinz), so G_j R^s G_j* <= G_j (sigma+e)^s G_j* = W (W+e)^s. Enough:

  (T)  a (1 - a^r + b^r) >= W (W+e)^s.

x^r is operator convex for 1 <= r <= 2 (CITED), and W > 0 (G invertible), so b^r >= W^r + D(W^r)[beta], where in an
eigenbasis of W (eigenvalues x_i) D(W^r)[beta] has entries m(x_i,x_j) beta_ij, m(x,y) = (x^r-y^r)/(x-y), m(x,x) = r x^s.

**Lemma 2.** D(W^r)[beta] >= -e k(W), with f(x) = m(x,a), k(x) = f(x)^2/(r a^s) - r x^s.
Proof. For 0 < s < 1, x^r = c int_0^inf (x - l + l^2/(x+l)) l^{s-1} dl with c > 0, so
m(x,y) = c int (1 - l^2/((x+l)(y+l))) l^{s-1} dl, and
 k1(x,y) := m(x,a) + m(a,y) - m(x,y) - m(a,a) = c int l^{s+1} (1/(x+l) - 1/(a+l)) (1/(y+l) - 1/(a+l)) dl
is a positive semidefinite kernel (it is 0 if s = 1). With M = m(a,a) = r a^s,
 m(x,y) = f(x)+f(y)-M-k1 = f(x)f(y)/M - [ (M-f(x))(M-f(y))/M + k1(x,y) ].
The bracket K(x,y) is a positive semidefinite kernel, so 0 <= beta <= e gives K o beta <= K o (e I) = e K(W,W) (Schur).
The first term gives f(W) beta f(W)/M >= 0. And K(x,x) = (M-f)^2/M + 2f - r x^s - M = f^2/M - r x^s. QED

So (T) follows from the scalar inequality, 0 <= x <= a: a(1-a^r) + a x^r - x(x+e)^s - a e k(x) >= 0. Put x = a y,
0 <= y <= 1, h = (1-y^r)/(1-y); then k(x) = a^s K0, K0 = h^2/r - r y^s. Divide by a:
  1 - a^r (1-y^r) - y (1 - a(1-y))^s - e a^s K0 >= 0.                                              (3)
By concavity (tangent at a = 1), (1-a(1-y))^s = (y + e(1-y))^s <= y^s + s y^{s-1}(1-y) e. So the left side is at least
  (1-a^r)(1-y^r) - e [ s y^s (1-y) + a^s K0 ],
and as 1 - a^r >= e, a^s <= 1, it is enough that 1 - y^r - s y^s(1-y) >= max(K0,0). Let u = y^s in [0,1].
Left side = 1 - s u - (1-s) u y >= 1 - u >= 0. Next h <= 1 + s u, because (1-y)(1+su) - (1-y^r) = su + (1-s)uy - y
= u [ s + (1-s) y - y^{1-s} ] >= 0 (weighted AM-GM). Hence
  K0 <= (1+su)^2/(1+s) - (1+s)u = (1-u)(1-s^2 u)/(1+s) <= 1 - u.   QED
(y = 0: (3) reads 1 - a^r - e a^s/r >= 0, clear.)

**Remark (other reference points).** In Lemma 2 and the last computation, a may be replaced by any z > 0 with W <= z
(only 0 <= beta <= e and x <= z are used). With exponent p in (1,2] this gives, as K0 <= 1-u <= 1,
  b^p >= W^p - e k_p(W),  k_p(x) <= z^{p-1} (1 - (x/z)^{p-1}) for 0 < x <= z.                       (4)

## 3. r >= 2 (s >= 1): upper bound for R^s

**Lemma 3.** For s >= 1, R^s <= 1 - a^s + sigma^s. Hence G_j R^s G_j* <= (1-A) W + W^r, A := a^s.
Proof. Let R_t = sigma + t kappa, tau = Tr R_t = a + te, so R_t <= tau. It is enough that tau^s - R_t^s increases, i.e.
D(R^s)[P] <= s tau^{s-1} for 0 <= R <= tau and unit rank-one projections P = |v><v|. Scale to tau = 1. s = 1 is clear.
- 1 < s <= 2: with m_s(x,y) = (x^s-y^s)/(x-y), f(x) = m_s(x,1) in [1,s], the kernel k1 of Lemma 2 (exponent s, reference
  point 1) gives D(R^s)[P] <= {f(R),P} - sP. With g = s - f(R), 0 <= g <= s-1, we need s(1-P) + {g,P} >= 0. On
  alpha v + gamma y, y unit and orthogonal to v, this is s|gamma|^2 + 2|alpha|^2 g_vv + 2 Re(conj(alpha) gamma g_vy), which is
  >= 0 since |g_vy|^2 <= <v|g^2|v> <= (s-1) g_vv <= 2 s g_vv.
- s > 2: m_s(x,y) = x^{s-1} + y^{s-1} + xy m_{s-2}(x,y), so D(R^s)[P] = {R^{s-1},P} + R D(R^{s-2})[P] R. The first term is
  <= 2. The second is <= s-2: by induction if s-2 >= 1; if 0 < s-2 < 1 its kernel xy m_{s-2} is positive semidefinite
  (x^{s-2} operator monotone) with diagonal (s-2) x^{s-1} <= s-2, and P <= I. (R > 0 by continuity.)
Finally G_j sigma^s G_j* = W^{1+s}. QED

By Lemma 1 it is now enough to show, for each j,
  (V)  a (1 - a^r + b^r) >= (1-A) W + W^r.
Suppose b^r >= W^r - e k(W) for some function k. With x = aY running over the spectrum of W (0 <= Y <= 1) and
1 - a^r = (1-A) + eA, (V) follows from
  e k(aY) <= (1-A)(1-Y) + e A (1-Y^r).                                                             (5)
Also (1-A)/(eA) = (a^{-s}-1)/(1-a) >= s, so (5) follows from k(aY) <= A [ s(1-Y) + 1 - Y^r ].          (6)

**Lemma 4 (large powers, a not close to 1).** If r a^r <= 1 then (V) holds.
Proof. b^r >= a^r + r a^s (b - a) >= a^r + r a^s (W - a) (convexity of t^r, then b >= W). Then (V)/a becomes
1 - r a^r (1-Y) - (1-A) Y - A Y^r = (1-Y)(1 - r a^r) + A (Y - Y^r) >= 0. QED

## 4. Recursion for lower bounds of b^r
**Lemma 5.** Let z > 0, W <= z, theta = e/z. Suppose b^p >= W^p - e k_p(W) with 0 <= k_p <= C z^{p-1} on spec W (p >= 0), and
C theta^2 < 2. Then b^{p+2} >= W^{p+2} - e k_{p+2}(W) where, with y = x/z,
  0 <= k_{p+2}(x) <= z^{p+1} [ y^2 C + (1 - y^{p+1} + theta y C)^2 / (2 - C theta^2) ];
and if z is an eigenvalue of W and k_p(z) = 0 then k_{p+2}(z) = 0.
Proof. Let X = W^p - e k_p(W) >= -e C z^{p-1}. b^{p+2} = b b^p b >= (W+beta) X (W+beta) = W^2 X + {beta, g(W)} + beta X beta,
g(x) = x^{p+1} - e x k_p(x). As beta^2 <= e beta, beta X beta >= -e^2 C z^{p-1} beta. For c = z^{p+1}, h = c - g(W) and mu > 0,
(mu - h) beta (mu - h) >= 0 gives {beta,g} = 2c beta - {beta,h} >= (2c - mu) beta - h beta h/mu >= (2c-mu) beta - e h^2/mu.
Take mu = 2c - e^2 C z^{p-1} = z^{p+1}(2 - C theta^2). Then k_{p+2}(x) = x^2 k_p(x) + (c-g(x))^2/mu, and
0 <= c - g(x) <= z^{p+1}(1 - y^{p+1} + theta y C). QED

Start values: C = 0 (k = 0) for 0 <= p <= 1, since x^p is operator monotone; C = 1 for 1 < p <= 2 by (4), with k_p(z) = 0
if z is an eigenvalue.

## 5. 2 <= r <= 3
Take z = a, p = r-2 in [0,1], C = 0: k_r(aY) <= A (1-Y^s)^2/2 <= A (1-Y^s) <= A (1-Y^r). So (6), hence (V), holds.

## 6. r > 3
By Lemma 4 assume r a^r > 1, so e/a = 1/a - 1 < H_r := r^{1/r} - 1, which decreases for r >= 3. Let omega = top eigenvalue
of W and t = omega/a <= 1. Write r = p0 + 2n, p0 in (0,2], and apply Lemma 5 n times.

**Case 1: t >= 2/3.** Take z = omega. As Tr W = a, omega is simple and every other eigenvalue is <= a - omega, so has
y <= (1-t)/t <= 1/2 and Y <= 1/3. At omega all k vanish, so (6) is trivial there. On the other eigenvalues Lemma 5 gives
C -> Phi(C) = C/4 + (1 + theta C/2)^2/(2 - C theta^2), increasing in C and theta, with theta <= 1.5 H_r. We need C_r <= 2.2:
(6) at Y <= 1/3 has right side >= A(2*2/3 + 1 - 1/27) > 2.2 A, and z^s <= A.
 - r >= 7: theta <= 0.482 and Phi(3/2) ~ 1.4974 < 3/2 (close; hand arithmetic, Claude review), so C <= 3/2 throughout (start values 0 or 1).
 - 3 < r <= 4: theta <= 0.664:  1 -> <= 1.40.          - 4 < r <= 5: theta <= 0.622:  0 -> 0.5 -> <= 0.87.
 - 5 < r <= 6: theta <= 0.570:  1 -> 1.24 -> <= 1.46.  - 6 < r <= 7: theta <= 0.523 (1.5*H_6 = 0.522009):  0 -> 0.5 -> 0.82 -> <= 1.04 (hand values 0.8112, 1.0356).

**Case 2: t < 2/3.** Now Y <= 2/3 on spec W.
 (a) If e >= 3 (2/3)^r/(r+2), use only b^r >= 0: (V)/a is implied by
   1 - a^r - (1-A)Y - A Y^r = (1-A)(1-Y) + eA - A Y^r >= A [ e (s/3 + 1) - (2/3)^r ] >= 0.
 (b) Otherwise e < 3 (2/3)^r/(r+2) <= 0.178, a > 0.822. Take z = 2a/3 >= omega, theta = 1.5 e/a. Claim C_p <= (p+1)/2 for all
   p = p0, p0+2, ..., r. True at the start. In the step (y <= 1), C -> <= C + (1+theta C)^2/(2 - C theta^2) <= C + 1, because with
   C <= (r-1)/2 we have v = theta C <= 0.33 and theta <= 0.33 (the bound for v decreases in r >= 3; at r = 3 it is 0.325), and
   (1.33)^2 < 2 - 0.33^2. So k_r <= (r+1)/2 (2/3)^s A. For r >= 3 this is <= (8/9) A, below the right side of (6), which
   is >= A(s/3 + 1 - (2/3)^r) >= 1.37 A. QED

Theorem 5 follows from Lemmas 1 and 3 and (V).
