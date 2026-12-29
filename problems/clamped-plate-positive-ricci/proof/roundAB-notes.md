# The gain, closeness and gradient lemmas AB1 and AB2 (used for n >= 7, V >= .86)

Used by [roundAF-notes.md](roundAF-notes.md), [roundAK-notes.md](roundAK-notes.md) and [roundAN-notes.md](roundAN-notes.md). Sections 0 to 2 are written out for this folder, in the notation of those notes, from the working notes quoted in section 3. **Status: an outside read of an earlier version of this file found faults in it (records/release-text-read-2.md). Sections 0 to 2 were rewritten in answer. A later outside re-check of the rewritten text (records/release-text-read-3.md) verified the repair; it did not check the cited theorems or the rest of the proof.**

## 0. Setting, and what A is
**Setting** (Theorem A and Theorem D of [optimal-note.md](optimal-note.md)). Units n-1 = 1, |M| = 1. u is a minimiser with int u^2 = 1 and Omega its open set, V = |Omega| < 1; no smoothness of the boundary is assumed. Used from there:
- u is in H^2_0(Omega) (an H^2 limit of functions with compact support in Omega), u is C^{1,1} on M, u = 0 and grad u = 0 off Omega;
- z in H^1_0(Omega) is the weak solution of -Lap z = u; it is bounded, and continuous in Omega, so w0 = {z<0} is open;
- f = -Lap u = Lam z - k + delta, bounded, delta harmonic in Omega, 0 <= delta <= 2k;
- int f^2 = Lam > 0, int f = 0, int f delta = 0; and r = Lam/Lam* <= 1.

All integrals, means and L^2 norms are over Omega unless a set is written. dbar = mean delta, eta = delta - dbar, kb = k - dbar, D = |eta|^2/Lam, N = {u<0}, p = |w0|, q1 = int z_-, q2 = int z_-^2.

**A = int u^2 over the UNION of N and w0.** The words "over {u<0} and w0" in earlier texts of this folder could be read as the intersection; the working notes say "over N u w0". The union is what makes all of these true, and each is used:
 (A1) |g|^2 = 1 - A for g = (u 1_{u>0, z>0})* (section 1; u = -Lap z = 0 a.e. on {z = 0});
 (A2) int_w0 u^2 <= A (the closing (3) of roundAF);
 (A3) int_w0 u_-^2 <= A (the losses q1 <= B A^(1/2), q2 <= |G 1_N|^2 A, section 2, and int_w0 t delta).
If p > 0 then A > 0: with A = 0, u = 0 a.e. on w0, so int |grad z_-|^2 = -int u z_- = 0 and z_- = 0. So division by A is allowed when p > 0, and A = 0 gives p = 0.

*With the intersection the scheme does not close as written.* Put E1 = int u^2 over {u>0, z<0} and J = 1 - A - |g|^2 >= E1. Closeness then needs r J inside L. But in the closing int_w0 u^2 = A + E1, and E1 uses up part of that J, so K(D + L) with the enlarged L is not obtained. With the union neither term appears, and L stays as below.

**The cap.** I(s) = isoperimetric profile of the model, a function of volume; functions on the cap of volume V are functions of s in (0,V), -Lap w = -(I^2 w')'. "Clamped" means radial and in H^2_0 of the cap. Lam* < Lam2 are the first two radial clamped values, u* the first mode, |u*| = 1, f* = -Lap u*, |f*|^2 = Lam*, k* = -f*(V), C0 = Lam2/(Lam2 - Lam*). *u* can be taken >= 0 and decreasing:* let Lap^2 v = h >= 0 on the cap, v clamped. Then -Lap v = G h + const is decreasing with integral 0, so its integral over (0,s) is >= 0, and v >= 0 is decreasing. So the inverse R of the radial clamped problem preserves order, |u*|/Lam* = |R u*| <= R|u*|, and |u*| also attains the largest value 1/Lam* of the form <h, R h>, |h| = 1. As Lam* is simple (optimal-note.md, section 8), u* = +-|u*|; then u* = Lam* R u* is decreasing, and so is f*.

## 1. Gain and closeness (AF (1), AK items 1 and 2)
f - eta = Lam z - kb, and int f = 0 gives Lam (mean of z) = kb. Put m = mean z_+ = kb/Lam + q1/V and phi = z_+ - m on Omega, X = |phi|^2.

**(a)** f is orthogonal to eta, so |Lam (z - kb/Lam)|^2 = |f - eta|^2 = Lam + |eta|^2. Expanding z - kb/Lam = phi - (z_- - q1/V) gives |z - kb/Lam|^2 = X + q2 + q1^2/V + 2 q1 kb/Lam. Hence **Lam X = 1 + D - S**, S = 2 kb q1 + Lam q2 + Lam q1^2/V.

**(b)** On the cap let -Lap w = phi* (decreasing rearrangement), w = 0 at the edge, and F(s) = int_0^s phi*. F >= 0 and F(V) = 0, so w is clamped, w >= 0, and Lam* |w|^2 <= |phi*|^2 = X.
Talenti in the weak form: Lemma 1.2 of [n5-note.md](n5-note.md) and its proof (any dimension; it uses Levy-Gromov, CITED, for sets of finite perimeter, and no regularity of Omega). For t >= 0 the test function min((z-t)_+/h, 1) is in H^1_0(Omega), and int_{z>t} u <= int_0^{|{z>t}|} g, since the left side is at most the integral of u 1_{u>0, z>0} over {z>t}. So z_+* is locally Lipschitz on (0,V] and -(z_+*)'(s) <= I(s)^-2 int_0^s g a.e.; let d(s) >= 0 be the difference of the two sides (where z_+* = 0, d is the whole right side).
As int phi = 0, z_+* - m = phi*, F(0) = F(V) = 0 and z_+* is bounded,
  X = int phi z_+ = int phi* z_+* = int F (-(z_+*)') = int g w - int d F.

**(c)** 2 Lam* int g w = |g|^2 + Lam*^2 |w|^2 - |g - Lam* w|^2 and |g|^2 = 1 - A by (A1). So
  Lam* X + Lam* (X - Lam* |w|^2) + |g - Lam* w|^2 + 2 Lam* int d F <= 1 - A.

**(d)** Multiply by r (so that r Lam* = Lam) and use (a):
  **(1 - r)(1 - A) + A + D + L <= S**, L = Lam [(X - Lam* |w|^2) + Lam* |w - g/Lam*|^2 + 2 int d F].
All three parts of L are >= 0. This is AK item 1. As r <= 1 and A <= 1, it gives **A + D + L <= S**, which is AF (1).

**(e) Closeness.** Put l^2 = L/r = Lam*(X - Lam*|w|^2) + |g - Lam* w|^2 + 2 Lam* int d F, and tt = Lam*/Lam2, so 1 - tt = 1/C0. Write Lam* w = c u* + b with b orthogonal to u*, and g = a u* + g', a = <g,u*>, g' orthogonal to u*. Expanding w in the radial clamped modes, Lam*(X - Lam*|w|^2) >= ((1-tt)/tt) |b|^2. Hence
  l^2 >= ((1-tt)/tt)|b|^2 + |g' - b|^2 + (a - c)^2 >= (1-tt)|g'|^2 + (a - c)^2 = |g'|^2/C0 + (a - c)^2,
the second step being the minimum over b. With |g|^2 = 1 - A and C0 >= 1 this gives:
 - |g'| <= C0^(1/2) l and **<g,u*>^2 = 1 - A - |g'|^2 >= 1 - A - C0 l^2**;
 - |g - c u*|^2 = |g'|^2 + (a-c)^2 <= C0 l^2, and as c >= 0 (w, u* >= 0), c >= |g| - |g - c u*| >= (1-A)^(1/2) - C0^(1/2) l;
 - Lam* phi* = c f* + e with e = -Lap b orthogonal to f*, and again by modes |e|^2 <= C0 Lam* . Lam*(X - Lam*|w|^2) <= C0 Lam* l^2.
So AK item 2 holds with alpha = c = Lam* <w,u*>.

**(f) The part of L called gain.** M := int g = int u over {u>0, z>0} (written M+ in the working notes). On the last p of the volume z_+* = 0, phi* = -m, F(s) = m (V - s), and int_0^s g = M, because |{u>0, z>0}| <= V - p. So d = M/I(s)^2 there, and 2 Lam int d F >= 2 Lam m M int_{V-p}^V (V-s)/I(s)^2 ds >= Lam m M p^2/Imax^2 >= kb M p^2/Imax^2, with **Imax = the maximum of I(s) over [V-p, V]** (not I(V)).
In the layer bounds of AK item 4 the same M = int g is meant: d(s) <= M/I(s)^2 and z_+*(s) <= M int_s^V I^-2. With M* = int u* and n1 = (V - M*^2)^(1/2) = |1 - M* u*|: M = a M* + int g' and |int g'| <= n1 |g'|. So M >= a M* - n1 C0^(1/2) l, and the upper bound is that of AK item 3.

**(g) dbar (AK item 5).** The layer estimate gives Lam* m >= a k* - (C2 + Cx) l. So dbar = k - Lam m + Lam q1/V <= k - r a k* + r (C2 + Cx) l + Lam q1/V, and r k* >= r^(1/2) k (Theorem C). Then k(1 - r^(1/2) a) = k (1 - r a^2)/(1 + r^(1/2) a), and by (e) and (d)
  1 - r a^2 <= (1-r) + rA + C0 L = (1-r)(1-A) + A + C0 L <= S + (C0 - 1) L.
With S <= 2 kb q1 + (1-lg) A this is the bracket of AK item 5 and the b0, b1 of roundAN.

**(h) Closing (AF (3)).** Integrate the bound for Phi (Theorem D, 3) over w0. There u = -t where u < 0, and the part -u delta with u > 0 is <= 0, so
  2k q1 + Lam q2 + (2/K) int_w0 P^2 <= int_w0 u^2 + (2/K) int_w0 t delta + (1/K) int theta delta^2.
By (A2) and (d), int_w0 u^2 <= A <= 2 kb q1 + Lam q2 + e - D - L with e = Lam q1^2/V, and kb <= k. This is AF (3), with the same L as in (e).

## 2. Gradient bound (AF section 3, Lemma AB2)
Let p > 0, so A > 0. On w0 put v = -u. Then -Lap v = kb + Lam z_- - eta there, and z_- is in H^1_0(w0) (it is in H^1_0(Omega) and continuous in Omega: cut (z_- - e)_+ off by functions of compact support in Omega). Testing against z_-:
  int_w0 grad v . grad z_- = kb q1 + Lam q2 - int eta z_-.
Let lam be the Faber-Krahn value for volume p. From -Lap z = u, with v_+ = u_- on w0 and int_w0 v_+^2 <= A by (A3),
  lam |z_-|^2 <= int |grad z_-|^2 = int_w0 z_- v <= int_w0 z_- v_+ <= A^(1/2) |z_-|.
So |z_-| <= A^(1/2)/lam and int |grad z_-|^2 <= A/lam. (The sign of v is not used; only v_+ matters.) Since S >= A + D + L and kb q1 + Lam q2 >= (S - e)/2 with e = Lam q1^2/V, the first display is
  >= (A + D + L - e)/2 - K (A D)^(1/2)/lam,  K^2 = Lam.
Cauchy-Schwarz, (int_w0 grad v . grad z_-)_+^2 <= int_w0 P^2 . A/lam with P = |grad u|, then gives
  **int_w0 P^2 >= lam A [(1 + (D + L - e)/A)/2 - K (D/A)^(1/2)/lam]_+^2.**

## 3. The working notes these come from
Quoted without change, except that one phrase naming another working note is left out. Sections 1 and 2 above do not use the other lemmas these passages mention (Z1, AC2). Their notation differs: there delta is orthogonal to f and to 1 (the eta above), k is the kb above, c is the mean of z (kb/Lam above), L2 is Lam2, and Y^2 is the integral of u^2 over the union of N and w0, that is A. So "||g||^2 = 1 - Y^2" below is (A1). "I" there is Imax of section 1 (f). In "u_+* is within ..." u_+* must be read as g. Where the quotations and sections 0 to 2 differ, sections 0 to 2 are the text used.

> **Lemma AB1.** If Lam <= Lam*:  (1-r) + r Y^2 + D + gain <= B + e. Hence (1) **Y^2 + D + gain <= S.**
> Proof. phi = z_+ - m, m = c + q1/V, has mean 0. Pair phi* with the clamped w on the cap, -Lap w = phi*, Lam*||w||^2 <= ||phi||^2, exactly as in Lemma Z1 (this produces the gain k M+ (1-|w0|/V)|w0|^2/I^2). Then use ||z-c||^2 = 1/Lam + ||delta||^2/Lam^2 = ||phi||^2 + q1^2/V + 2c q1 + q2. QED. (Lemma AC2 is the same without e and the gain; delta = 0 gives Z1.)
> Put **sig = S - Y^2 - D** >= gain >= 0. It also measures closeness to the cap: ||phi* - th(z_cap - c_cap)||^2 <= C0 sig/Lam*, and u_+* is within ||e_u|| <= sig^(1/2)(1 + (Lam*/L2)^(1/2) C0^(1/2)/(1-Q)) of a multiple <= Lam*/(1-Q) of the w-part, Q the absolute bound of S.

The same step written out:

> **Step 2 (Lemma AB1).** phi = z_+ - mm, mm = c + q1/V >= c, has mean 0. On the cap let -Lap w = phi*, w = 0 at the edge; w is in H^2_0. Put F(v) = int_0^v phi* >= 0 and g = (u 1_{u>0,z>0})*.
> - ||phi||^2 = int phi z_+ <= int phi* z_+* <= int_0^mu0 (int_0^v g) F/I^2 dv, mu0 = |{z>0}| (1.2), while int g w is the same integral up to V. On the last |w0| of volume phi* = -mm, so F = mm(V-v). Hence int g w >= ||phi||^2 + tail, tail >= M+ mm |w0|^2/(2 I^2), M+ = int_{z>0} u_+, I = largest cap perimeter there.
> - Write phi* = th(z_cap - c_cap) + e', e' orthogonal to z_cap - c_cap. Then Lam*||w||^2 <= ||phi||^2 - ||e'||^2/C0. Expanding ||g - Lam* w||^2:
>  Lam*||phi||^2 + Lam*||e'||^2/C0 + ||g - Lam* w||^2 + 2 Lam* tail <= ||g||^2 = 1 - Y^2.
> - f - delta = Lam(z-c) and f is orthogonal to delta, so Lam||z-c||^2 = 1 + D and **Lam||phi||^2 = 1 + D - S**.
> As Lam <= Lam*: **sig >= gain + Lam*||e'||^2/C0 + ||g - Lam* w||^2, gain = k M+ |w0|^2/I^2.** So S >= Y^2 + D, ||e'||^2 <= C0 sig/Lam*, g = th u_cap + e_u with ||e_u|| <= sig^(1/2) E, E = 1 + (K*/K2) C0^(1/2). Also 0 <= th <= 1 (Chebyshev; Lam*||phi||^2 <= 1), th^2 >= 1 - S - C0 sig, and Lam >= Lam*(1-S).

> **Lemma AB2 (PROVED).** int_w0 P^2 >= (Y^2/g)[((1-2kg^2) + d^2)/2 - g kap d]_+^2, d = D^(1/2)/Y.
> Proof. On w0 put v = -u, so -Lap z_- = v and -Lap v = k + Lam z_- - delta. As z_- is in H^1_0(w0), int grad v . grad z_- = k q1 + Lam q2 - int z_- delta >= B/2 - g kap Y D^(1/2), and B >= (1-2kg^2)Y^2 + D by (1). Also int |grad z_-|^2 = int z_- v <= g Y^2. Cauchy-Schwarz. QED
