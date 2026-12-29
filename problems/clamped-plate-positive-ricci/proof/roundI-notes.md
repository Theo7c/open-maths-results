# fractions near 1, every n >= 5

## Statement
- **Lemma H1: proved** (section 1), stated for M with Ric >= n-1, with the equality case.
- **Theorem I3 (PROVED by hand).** For every n >= 5 there is eps_n > 0 such that every smooth open Omega in the round S^n with |S^n \ Omega| <= eps_n has Lambda(Omega) >= Lambda(cap of the same volume), with equality only for a cap.
- eps_n is computable in principle (no compactness argument is used) but was NOT computed; expect it to be very small.

## 1. Lemma H1, checked
(M,g) compact, Ric >= n-1, |Omega|/|M| = |Omega*|/|S^n|, Lambda* = Lambda(Omega*). u in H^2_0(Omega), f = -Lap u, -Lap z = u in Omega, z = 0 on the boundary. If z >= 0 then int f^2 >= Lambda* int u^2.
Use normalised volumes; I = isoperimetric profile of S^n, V = |Omega|, U(v) and F(v) = integrals over [0,v] of the decreasing rearrangements u*, f*.
- int f = 0, so F is concave with F(0) = F(V) = 0, hence F >= 0.
- U is concave, U(0) = 0, U(V) = int u = boundary flux of z >= 0, hence U >= 0.
- For a.e. t > 0 the flux of z through {z = t} is int_{z>t} u <= U(|{z>t}|). Cauchy-Schwarz, coarea and Levy-Gromov (CITED) give -dz*/dv <= U/I^2. Where z* = 0 this reads 0 <= U/I^2.
- int u^2 = int z f <= int z* f* = int (-dz*/dv) F <= int U F/I^2 = int u* w, with -Lap w = f* on the cap, w = 0 on its edge. w' = -F/I vanishes at the edge, so w is in H^2_0(cap) and int w^2 <= int f^2/Lambda*. Cauchy-Schwarz ends it.
**Equality** (u not 0): w is a first clamped eigenfunction of the cap (positive) and u* is a positive multiple of w, so u > 0 in Omega; F, U > 0 on (0,V), so equality in Levy-Gromov at a.e. level: M is the round sphere (CITED) and a.e. {z>t} is a cap. Omega = {z>0} is their increasing union, a cap.

## 2. Two consequences (any M as above, every fraction)
From here u is a first eigenfunction of a smooth Omega, int u^2 = 1, Lambda = Lambda(Omega). N = {z<0}, P = {z>0}, Y^2 = int_N u^2, z+ and z- >= 0 the parts of z, c = mean of z+ over Omega, k = Lambda c.
**Lemma I1.** Lambda* int_Omega (z+ - c)^2 <= int_P u^2.
Proof. Section 1 with z+ in place of z, u 1_P in place of u, and f replaced by z+ - c, which has mean 0. (int_P u >= 0: test with min(z+/e, 1).)
**Lemma I2.** Lap(f - Lambda z) = 0, so f = Lambda z - k + delta with delta harmonic in Omega. If Lambda <= Lambda* and lam_N = first Dirichlet value of N, then
  int delta^2 + Lambda^2 (1/Lambda* - 1/lam_N^2) Y^2 <= 2 Lambda k int z-.   (1)
Proof. f is orthogonal to harmonic functions and z - c = f/Lambda - delta/Lambda, so int (z-c)^2 = 1/Lambda + int delta^2/Lambda^2. Also int (z-c)^2 = int (z+ - c)^2 + int z-^2 + 2c int z-. Use I1 with int_P u^2 = 1 - Y^2, and ||z-|| <= Y/lam_N. QED
In words: a counterexample must almost solve the overdetermined problem f = Lambda z - k. This is the use of "f is orthogonal to EVERY harmonic function".

## 3. The maximum-principle function (any M with Ric >= n-1)
  Q = |grad u|^2 + u delta - B z + E z^2,  E = B/(4c),  B >= Lambda k/(n-1).
[R10] "Smooth Omega" means: smooth boundary with Omega on one side of it; then u, z, f, delta are smooth up to it, so Q = 0 on the boundary and the maximum principle applies. With s = k - Lambda z, Bochner, |D^2u|^2 >= f^2/n, and E >= Lambda^2/(4(n-1)) (which absorbs -2 Lambda grad u . grad z into 2(n-1)|grad u|^2 + 2E|grad z|^2):
  Lap Q >= s^2/n - (n/4) delta^2 + b(z) u,  b(z) = B(1 - z/(2c)).   (2)
The term u delta cancels the uncontrolled grad delta. On N, Q >= u delta + B z-. (If delta = 0 and the right side of (2) is >= 0, then Q <= 0, so N is empty.)

## 4. Proof of Theorem I3
Suppose Lambda <= Lambda*. We show N is empty; then H1 gives equality, so Omega is a cap. K = S^n \ Omega, |K| = omega_n rho^n. C, C' depend only on n, rho is small. d = distance. G = Green function of the closed sphere (mean 0) plus a constant, so that C^-1 d^(2-n) <= G <= C d^(2-n). G also denotes the operator; it is bounded on every L^p.
**(a) Size of Lambda*.** A cutoff trial gives Lambda* <= C rho^(n-4), which tends to 0 (n >= 5).
**(b) Sign and first bounds.** Choose the sign of (u,z) with |N| <= |P|. Then lam_N >= n (Faber-Krahn, hemisphere), and (1) holds with 1/(2 Lambda*) in place of the bracket. As int z- <= |N|^(1/2) Y/n, maximising in Y gives ||delta||^2 <= 2k^2 |N| Lambda*/n^2. On N, |f - delta| >= k, so k|N|^(1/2) <= Lambda^(1/2) + ||delta||, hence k|N|^(1/2) <= 2 Lambda*^(1/2) and ||delta|| <= C Lambda*. So ||s|| = ||f - delta|| <= 2 Lambda*^(1/2).
AM-GM in (1): Y ||delta|| <= k (2 Lambda*)^(1/2) int z-.   (3)
The mean ub of u over S^n has ||u - ub|| <= Lambda^(1/2)/n. [R10] If Omega is disconnected, u and z may vanish on whole components; as |ub| is near |S^n|^(-1/2), the bound on ||u - ub|| gives such components total size <= C Lambda*, so |P| >= |Omega|/2 - C Lambda*. This and int_P u >= 0 force ub > 0, so ub >= |S^n|^(-1/2)/2.
**(c) k >= C^-1 rho^-2.** Average u = ub + G(f 1_Omega) over K (int f = 0): ub = -int_Omega g f, g = G(1_K)/|K| >= 0. g <= C rho^(2-n) and |{g>H}| <= C H^(-n/(n-2)) for H >= C. Take H = (R rho)^(2-n).
 Where g <= H: at most ||f|| (int_{g<=H} g^2)^(1/2) <= C Lambda*^(1/2) (R rho)^((4-n)/2) <= C R^((4-n)/2); this needs n > 4.
 Where g > H: -f <= k + Lambda z- + |delta|, giving at most C k R^2 rho^2 + ||g|| C Lambda* <= C k R^2 rho^2 + C rho^((n-4)/2).
 Fix R large. The claim follows. Hence |N| <= 4 Lambda*/k^2 <= C rho^n and c = k/Lambda >= C^-1 rho^(2-n), large.
**(d) k <= C rho^-2.** Where z < c/2, s >= k/2, so |{z < c/2}| <= C rho^(n-4)/k^2 <= C rho^n. Coarea over 0 < z < c/2, where co-volumes lie between |K| and C rho^n: (c rho^(n-1)/C)^2 <= |{0<z<c/2}| int |grad z+|^2, and int |grad z+|^2 = int u z+ <= ||z+|| <= C c ([R10] because ||z - c|| = ||s||/Lambda <= 2 c Lambda*^(1/2)/k). So c rho^(2n-2) <= C rho^(n-4)/k^2; with c >= k rho^(4-n)/C this is k^3 <= C rho^-6.
**(e) Pointwise bounds.** H denotes any function >= 0 with ||H|| <= C||delta|| (it changes from line to line; GH is again such a function).
 - z+ <= c + G u+, since -Lap z+ = u 1_P minus a measure >= 0 and mean z+ <= c.
 - u = ub - G(s 1_Omega) + G(delta 1_Omega) and s- <= Lambda G u+, so u+ <= ub + Lambda G G u+ + G|delta|. Iterate (Lambda small): u+ <= C + H, hence (z - c)+ <= C + H.
 - s+ <= k(1 - z+/c)+ + Lambda z-. Near x (d < rho) the first part gives at most C k rho^2 <= C; far away use ||s|| and n > 4: at most C Lambda*^(1/2) rho^((4-n)/2) <= C. Also z- <= C + G u-. Iterating, u- <= C + H and z- <= C + H.
 - **There is e = e(n) > 0 such that z(x) >= (1-e)c implies u(x) >= ub/4 - H(x).** Put p = 1 - z+/c on S^n (p = 1 on K). -Lap p >= -u+/c, so the average of p over a ball B_r(x) is at most p(x) + (C/c) G u+(x). [R57: G inverts -Lap on functions of mean zero, so subtracting the mean of u+ gives one more term, of order r^2 mean(u+)/c; as G is bounded below by a positive constant, it is at most (C/c) G u+(x) and is absorbed there.] Integrating over radii (layer cake for d^(2-n)), and using p- <= (C + H)/c, k int_{d<R rho} G p+ <= C k R^2 rho^2 e + (k/c)(C + H) <= C R^2 e + C Lambda* + H. The far part is at most C R^((4-n)/2), and the part of s+ from Lambda z- at most C Lambda* + H. Choose R, then e, then rho.
**(f) Claim:** with B = 2k(2 Lambda*)^(1/2), the right side of (2) is >= -Theta with int Theta <= C(1+B)||delta||^2. (B >= Lambda k/(n-1) holds.)
 - u >= 0, z <= 2c: clear.
 - u >= 0, z > 2c: c < z - c <= C + H, so H >= c/2 >= 1, z <= 4H and the bad term is <= B (z/2c) u <= C B H^2.
 - u < 0, z >= 2c: good sign.
 - u < 0, z < (1-e)c: s >= ke and b(z) <= B s/(ke). As |u| <= C + H, the bad term is <= (B s/(ke))(C + H). The C part is <= s^2/(2n) once B <= k^2 e^2/C, i.e. Lambda*^(1/2) <= k/C', true. The H part is <= s^2/(2n) + C (B/k)^2 H^2.
 - u < 0, (1-e)c <= z < 2c: by (e) H >= ub/4 and |u| <= H, so the bad term is <= B H <= C B H^2.
**(g) End.** Q = 0 on the boundary, so Q <= G_Omega Theta. By Talenti sup G_Omega 1_N <= int min(v,|N|)/I(v)^2 dv <= C rho^2 (parts: |N|^(2/n), and |N| rho^(2-n) from co-volumes near |K|). So int_N Q <= C rho^2 (1+B) ||delta||^2 <= C rho^2 (1+B) Lambda k int z-, by (1).
By (3), int_N Q >= B int z- - Y||delta|| >= (B/2) int z-.
But rho^2 Lambda k / B <= C rho^2 Lambda*^(1/2) and rho^2 Lambda k <= C Lambda*, both small. So int z- = 0 and N is empty. QED
Non-smooth open Omega: the inequality follows by exhaustion ([R10] with eps_n slightly smaller, since the exhausting sets have slightly larger complement); equality is not claimed.
