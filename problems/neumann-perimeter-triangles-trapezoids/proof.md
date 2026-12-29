# The Bogosel-Henrot-Michetti bound for all trapezoids

**Status: work in progress, computer-assisted. It covers trapezoids and triangles only; the conjecture for all planar convex domains stays open.** AI-written and AI-reviewed (see [PROVENANCE.md](PROVENANCE.md)). Not peer reviewed, no Lean, novelty not established. The programs and their run logs are in [checks/](checks/README.md).

## 0. Statement
Eigenvalues are counted from 1 with multiplicity: 0 = mu_1 < mu_2 <= mu_3 <= ... are the Neumann eigenvalues of the Laplacian. So mu_3 is the second positive one (written mu_2 by authors who start at mu_0 = 0). |dO| is the perimeter.

**Theorem.** Let O be a convex quadrilateral with at least one pair of parallel sides, or a triangle. Then mu_3(O) |dO|^2 <= 36 pi^2, with equality if and only if O is a rectangle with side ratio 2:1.

**Source of the conjecture.** Bogosel-Henrot-Michetti, arXiv:2402.04117, section 4; restated as (1.2) in Lotoreichik-Rohleder, arXiv:2502.11542v1.
**Prior work.** For PARALLELOGRAMS this is Lotoreichik-Rohleder, Theorem 4.3, including the equality case. That part is not new; the proof below happens to cover it again and does not use it. For RECTANGLES it follows from van den Berg-Bucur-Gittins, arXiv:1512.00224, Theorem 3.1 (k = 2 in their counting); that part is not new either.

**Tools used throughout.** O is a bounded Lipschitz domain, so the spectrum is discrete and min-max holds: if int |grad u|^2 <= L int u^2 for all u in a 3-dimensional subspace of H^1(O), then mu_3 <= L; if the inequality is strict for all u != 0 there, then mu_3 < L.

## 1. Parameters: why every shape is covered
Take a pair of parallel sides (any pair, if there are two) and call them bases. For a triangle, take any side as one base and the opposite vertex as a base of length 0. The quantity mu_3|dO|^2 is invariant under scaling and isometries. So scale the longer base to length 2, put it on y = 0 as [-1,1], and let the domain lie above it. The other base has length 2(1-g), 0 <= g <= 1, at height h > 0, with midpoint (d,h). Reflecting x -> -x gives d >= 0. Put
 al = d/h >= 0, be = 1/h > 0, p = |dO|/2.
Legs have horizontal displacements d+g and d-g, so with L_± = sqrt(h^2+(d±g)^2),
 **p = 2-g+(L_+ + L_-)/2, and the target is mu_3 p^2 <= 9pi^2.**
Every (g,al,be) in [0,1]x[0,oo)x(0,oo) is a legitimate shape and every shape of the theorem occurs, some more than once. No limiting argument is needed: g = 1 (triangle), g = 0 (parallelogram) and al = 0 (isosceles) are ordinary points, and very flat, very tall or very slanted shapes are large or small parameter values, settled in section 3. We prove the bound at EVERY parameter point, so the choice of base does not matter.
The 2:1 rectangle is exactly the two points (0,0,1) (bases are the long sides) and (0,0,1/4) (bases are the short sides).

**The four parts.** Let Q = [0,1]x[0,4]x[.092,2.7].

| Part | Region | Settled by | Equality |
|---|---|---|---|
| I | all points outside Q | section 3 (hand, Lemma K) | none |
| II | Q minus the cells of III and IV | sections 4 and 5 (computer, exact) | none |
| III | A = {g <= 1/50, al <= 1/50, 49/50 <= be <= 51/50} | section 6 (computer, exact) | only (0,0,1) |
| IV | B = {g <= 2/11, al <= 1/5, 1+al^2 >= be(2-g)} | section 7 (hand) | only (0,0,1/4) |

## 2. Lemma K (Kroeger's bound, the case needed)
**Lemma K.** Let O be a convex polygon of diameter D, and j = j_{0,1} the first positive zero of J_0. Then mu_3(O) <= ((2j+pi)/D)^2.
**Attribution.** P. Kroeger, Proc. Amer. Math. Soc. 127 (1999). Lotoreichik-Rohleder state it as their Theorem 4.2 for every bounded convex planar domain, with the same counting (mu_1 = 0) and the same constant, citing a "Theorem 1" of their reference [10]. We read that statement. We could NOT open the primary source (the publisher's page answered HTTP 403). So here is a direct proof, and nothing below rests on the citation.
**Proof.** Put a diameter on the x-axis from 0 to D. O lies over 0 < x < D: a point beyond either end would be farther than D from the other end. Let f(x) be the length of the vertical section of O. It is positive, concave and piecewise linear on (0,D). For u = u(x), int_O u^2 = int f u^2 and int_O |grad u|^2 = int f u'^2. Let m = ((2j+pi)/D)^2, k = sqrt m. Then j/k + pi/k + j/k = D. Cut (0,D) into three intervals of these lengths. On each we give a function, zero at the interior cut points and extended by 0, with int f u'^2 <= m int f u^2.
- *Left, (0,l), l = j/k:* u = J_0(kx). Then u >= 0, u' <= 0, u'(0) = 0, u(l) = 0 and u'' = -m u-u'/x. Integrating by parts, int f u'^2 = -int u(f u')' = m int f u^2 - int u u'(f'-f/x). Here u u' <= 0, and f' <= f/x because f is concave with f(0+) >= 0. So the last integral is >= 0.
- *Right:* the mirror image.
- *Middle, (c,c+pi/k):* f is bounded below there. u = s/sqrt f, s = sin(k(x-c)). With q = f'/(2f), f u'^2 = (s'-sq)^2 = s'^2-(s^2)'q+s^2q^2. On each linear piece q' = -2q^2, and q jumps down at the breaks. So -int (s^2)'q = int s^2 dq <= -2 int s^2q^2, and int f u'^2 <= int s'^2 = m int s^2 = m int f u^2.
The three functions have disjoint supports, so they span a 3-dimensional space on which int |grad u|^2 <= m int u^2. QED

**Constant.** j < 2.40483, because J_0(0) = 1 and J_0(2.40483) < 0 (alternating series; K1, K2). Hence 1.1853 (2j+pi) < 3pi (K3), and:
 **(2.1) if p < 1.1853 D, then mu_3 p^2 < 9pi^2.**

## 3. Part I: outside Q
Let k = 1.1853. By (2.1) we may assume p >= kD. We show the point lies in Q. Use D >= 2 (long base), D >= L_±, D >= 2-g+d (horizontal part of a diagonal), and (L_+ + L_-)/2 <= h+max(d,g).
- p <= 2+L_+ and p >= kL_+, so h <= L_+ <= 2/(k-1), and be >= (k-1)/2 = .09265 > .092 (C1).
- If d >= g, then p <= 2-g+d+h <= D+h. If d < g, then p <= 2+h. With D >= 2 both give h >= 2k-2 = .3706, so be < 2.7 (C2).
- Suppose al > 4. Then d > 4(.3706) = 1.4824 > 1 >= g (C3) and h < d/4. By concavity of the root, (L_+ + L_-)/2 <= sqrt(h^2+d^2+g^2) <= sqrt(17d^2/16+g^2) <= 1.0308 d+.4851 g^2/d (C4, C5). So p-kD <= -(k-1)(2-g)-(k-1.0308)d+.4851 g^2/d. As 2-g >= 1, g <= 1 and d > 1.4824, this is < 0 (C6), a contradiction. So al <= 4. QED

## 4. Part II: the cell test
**Claim.** Let c = [g0,g1]x[a0,a1]x[b0,b1] be a cell in Q. If trap_cert_exact.py accepts c by its 3x3 test, then mu_3 p^2 < 9pi^2 for every (g,al,be) in c.

**(1) Form.** Put x = X+al y, y = Y/be. The trapezoid becomes D_g = {|X| < 1-gY, 0 < Y < 1}, the Jacobian is the constant 1/be (it cancels), u_x = u_X and u_y = be u_Y - al u_X. For a real polynomial u let
 M_g = int u^2, X_g = int u_X^2, Y_g = int u_Y^2, Z_g = 2 int u_X u_Y (all over D_g), K = (1+al^2)X_g + be^2 Y_g - al be Z_g,
and L(g,al,be) = 9pi^2/p^2. If N = L M_g - K is positive definite on a 3-dimensional coefficient space, those polynomials are linearly independent (a combination that vanishes as a function has N = 0), and min-max gives mu_3 <= max K/M < L. So positivity of N is enough. The space may change from cell to cell but is FIXED inside a cell.

**(2) Trial space.** Floating point proposes four polynomials u_1..u_4 of degree <= 8 (Ritz functions at the cell centre). Their coefficients are rounded to integers over 2^48, and from then on they are exact given numbers. The 3-dimensional space is spanned by u_1, u_2 and c u_3 + s u_4 with (c,s) integers over 2^20. Nothing about the quality of the proposal is used.

**(3) Energy in (al,be).** For fixed g and u the density u_X^2+(be u_Y-al u_X)^2 is convex in (al,be), hence convex in each variable. So K at (al,be) is <= the bilinear interpolation of its values at the four corners (a,b).

**(4) Lower bound for L.** If f'' <= C on an interval of length w, then f >= (linear interpolation) - C w^2/8. Apply this in g, then al, then be. Interpolation has non-negative weights summing to 1, so the errors add:
 L >= (trilinear interpolation of L) - e, e = (9pi^2/8)(C_g (g1-g0)^2 + C_a (a1-a0)^2 + C_b (b1-b0)^2),
where C_* bound the second partial derivatives of p^-2 on c from above. We have (p^-2)'' = 6p'^2/p^4 - 2p''/p^3. Write h = 1/be, d = al h, L_± = |(h, d±g)|, p = 2-g+(L_+ + L_-)/2.
- *Lower bound of p:* by convexity of the norm (L_+ + L_-)/2 >= |(h,d)| = h sqrt(1+al^2), so p >= pm := 2-g1+sqrt(1+a0^2)/b1.
- *g:* (L_+ + L_-)/2 is convex and even in g with slope < 1, so its slope for g >= 0 is in [0,1), p_g is in [-1,0) and p_gg >= 0. C_g = 6/pm^4.
- *al:* p is convex in al and |p_al| <= h <= 1/b0. C_a = 6/(b0^2 pm^4).
- *be:* let q(h) = (|(h,al h+g)|+|(h,al h-g)|)/2, convex in h with |q'| <= sqrt(1+al^2). Then p_be = -h^2 q' and p_bebe = 2h^3 q' + h^4 q'' >= 2h^3 q'. The + term of q' is >= 0. The - term has the sign of (1+al^2)h - al g and is >= -sqrt(1+al^2), so q' >= -sqrt(1+al^2)/2, and q' >= 0 if (1+al^2)h >= al g. Hence C_b = 6(1+a1^2)/(b0^4 pm^4), plus 2 sqrt(1+a1^2)/(b0^3 pm^3) unless (1+a0^2)/b1 >= a1 g1.
The script takes L at the 8 corners rounded down (p rounded up, pi rounded down) and e rounded up. Both are safe because M_g >= 0.

**(5) Reduction to corners.** By (3), (4) and M_g >= 0, N at (g,al,be) is >= the average, with the bilinear weights of (al,be), of the four forms
 N_ab(t) = (l_ab(t) - e) M_g - K_(g,a,b), g = (g0+g1)/2 + t(g1-g0)/2, |t| <= 1,
with l_ab(t) the linear interpolation between the bounds at g0 and g1. So it suffices that each N_ab(t) is positive definite on the one chosen space, for all |t| <= 1.

**(6) Expansion in g.** int X^i Y^j over D_g is 0 for odd i and int_0^1 Y^j 2(1-gY)^(i+1)/(i+1) dY for even i. With i+j <= 16 it is a polynomial in t of degree <= 17, computed exactly by two binomial expansions. So N_ab(t) = sum_(k<=18) Q_k t^k exactly, with symmetric rational 4x4 matrices Q_k.
- Q_0+tQ_1+t^2Q_2 is affine in (t,tau) with tau = t^2, and (t,tau) lies in [-1,1]x[0,1]. So it is a convex combination of the four matrices Q_0±Q_1+tau Q_2, tau in {0,1}.
- For k >= 3, |z^T Q_k z| <= |Q_k|_F |z|^2. Let pen be the sum of these Frobenius norms, rounded up.
- With z = Rw, R the 4x3 integer matrix of the chosen space, |z|^2 = w^T (R^T R) w.
Hence the four 3x3 matrices R^T(Q_0±Q_1+tau Q_2)R - (pen+mu)R^T R being positive definite, at each of the four corners (16 matrices), proves N >= mu|z|^2 > 0 on the whole cell. mu > 0 is a rational margin proposed by floating point.

**(7) Decision.** All 16 matrices are brought to integers by one positive factor per corner, and their three leading minors are checked to be > 0 (Sylvester). QED

## 5. Part II: the run, and no gap between the parts
**What the program does with a cell,** in this order:
1. *Excluded:* it is set aside if (A) g1 <= 1/50, a1 <= 1/50, b0 >= 49/50, b1 <= 51/50, or (B) g1 <= 2/11, a1 <= 1/5, 1+a0^2 >= b1(2-g0).
2. *Diameter test:* it is accepted if p < 1.1853 D on the whole cell. be p = (2-g)be+(|(1,al+g be)|+|(1,al-g be)|)/2 is convex in (g,al) for fixed be and in be for fixed (g,al), so its maximum is at one of the 8 corners. be D is at least 2b0 (long base), |(1,(2-g1)b0+a0)| (diagonal) and |(1,a0+g0 b0)| (leg). Roots are rounded outward. By (2.1) the bound is strict on the cell.
3. *3x3 test* of section 4: strict on the cell.
4. Otherwise the cell is halved. If a cell gets too small the program stops and reports failure.

**Excluded cells lie in III or IV.** (A) is region A of the table, literally, as g0, a0 >= 0. For (B), at any point of the cell 1+al^2 >= 1+a0^2 >= b1(2-g0) >= be(2-g), so the point is in region B. A cell may lie in both; that does no harm.
**Coverage.** The starting cells are the products of consecutive points of three rational lists running from 0 to 1, from 0 to 4 and from .092 to 2.7, so they fill Q. Halving keeps the union (cells are closed). When no cell is waiting, every point of Q lies in a cell that was excluded or accepted. The program also checks that the exact volumes add up to that of Q.
**No gap.** A point outside Q is in part I. A point of Q lies in a closed cell that passed test 2 or 3 (strict bound), or in A, or in B.
**The run.** 2026-12-28, about 40 s, fresh state, one thread, no -O, exit 0, "ALL BOXES CERTIFIED": 626 cells by test 2, 1707 by test 3, 31 excluded, 681 halvings. Smallest proved margin 2.692e-4. Log: checks/logs/cell-run.txt.

## 6. Part III: the long-side box
**Proposition A.** For 0 <= g <= 1/50, 0 <= al <= 1/50, |be-1| <= 1/50: mu_3 p^2 <= 9pi^2, with equality only at (0,0,1). (Script trap_local_exact.py.)

**(1) Form.** b = be-1, th = (g,al,b), |th| = max|th_i| <= r = 1/50, L = 9pi^2/p^2. In 4(1) put X = xi w, w = 1-gY, |xi| < 1. Then u_X = V_xi/w, u_Y = V_Y + g xi V_xi/w, dX = w dxi, and N = L M-(1+al^2)A-be^2 B+al be C with
 M = int w V^2, A = int V_xi^2/w, B = int w V_Y^2 + 2g int xi V_xi V_Y + g^2 int xi^2 V_xi^2/w, C = 2 int V_xi V_Y + 2g int xi V_xi^2/w.
Basis: 1, sin(pi xi/2), cos(pi xi), sin(3pi xi/2), each times cos(k pi Y).

**(2) Trial space.** span{1, phi, v(th)}, phi = sin(pi xi/2), v(th) = sqrt2 cos(pi xi) - cos(pi Y) + g v_g + al v_a + b v_b. v_g, v_a, v_b have the rational coefficients in the table TRIAL. They are given numbers; how they were found is irrelevant.

**(3) Exact coefficients.** All integrals are int x^m cos or sin(n pi x/2) over (-1,1) or (0,1), done by the recursion of integration by parts. So every Taylor coefficient is an exact element of Q(sqrt2)[pi,1/pi]. A bound on such a number uses 20 decimals of pi, isqrt for sqrt2, and outward rounding.

**(4) Remainders.** Each quantity is a polynomial of degree <= 3 in th plus an error <= R|th|^4 on the box:
- *Products:* a term of degree d >= 4 with coefficient c is <= |c| r^(d-4)|th|^4. Products with remainders use the sup of the polynomial part.
- *1/(c+x)* = 1/c-x/c^2+x^2/c^3-x^3/c^4 + x^4/(c^4(c+x)), an identity. The script proves c+x >= m > 0 first, so the error is <= x^4/(c^4 m).
- *sqrt(1+x):* Lagrange, fourth derivative/24 = -(5/128)(1+s)^(-7/2), and 1+s >= m on the box, so the error is <= (5/128) min(m,1)^(-4) x^4. Used for L_±^2 = h^2+(d±g)^2, which is 1 at th = 0. In both cases |x| <= lip|th|.
- *1/w* = sum_(k<=3) g^k Y^k + g^4 Y^4/w. For basis functions with xi-frequencies i pi/2 and j pi/2, |xi^m| <= 1, 1/w <= 1/(1-r), and Cauchy-Schwarz bounds the last term by g^4/(1-r) (i pi/2)(j pi/2) int_0^1 Y^4 dY = g^4 ij pi^2/(20(1-r)), because int_(-1)^1 of the squared sine or cosine is 1 for i, j >= 1, and |cos(k pi Y)| <= 1.

**(5) Elimination.** t11 = N(1,1), s22 = N(phi,phi)-N(1,phi)^2/t11, s23 = N(phi,v)-N(1,phi)N(1,v)/t11, F = N(v,v)-N(1,v)^2/t11-s23^2/s22. The script proves t11 >= 19.39 and s22 >= 7.25 on the box. So N is positive definite on the span exactly when F > 0 (Schur complement). This equivalence uses that 1, phi and v are linearly independent: by TRIAL the coefficient of cos(pi xi) in v is sqrt2 - g + 2b >= sqrt2 - .06 > 0 throughout A, while 1 and phi have no cos(pi xi) term.

**(6) The zeros and the linear term, by hand.** At th = 0, L = pi^2 and N is diagonal. v0 = sqrt2 cos(pi xi)-cos(pi Y) is in its kernel, so F(0) = 0. N(1,v) and N(phi,v) vanish at 0, so their squares have no linear part, and the terms with v_g, v_a, v_b drop out since N(0)v0 = 0. Hence the linear part of F is that of N(v0,v0).
- *al:* xi -> -xi, al -> -al leaves N unchanged and v0 is even in xi, so the coefficient is 0.
- *b:* L = 9pi^2/(2+1/be)^2 has derivative 2pi^2/3. M(v0) = 2+1 = 3, B(v0) = pi^2. So 2pi^2/3*3 - 2pi^2 = 0.
- *g:* dL/dg = 2pi^2/3. The diagonal entry of cos(pi xi) is 2pi^2/3-pi^2/2-pi^2/2 = -pi^2/3, weight 2. That of cos(pi Y) is 2pi^2/3-pi^2/2+pi^2/2 = 2pi^2/3, weight 1. They cancel. The mixed entry is -int xi(-pi sin pi xi)dxi int(-pi sin pi Y)dY = -(-2)(-2) = -4, weight 2 sqrt2 (-1). So the coefficient is 8 sqrt2 = 11.3137 > 0.
The script finds the same three zeros as exact cancellations in Q(sqrt2)[pi,1/pi] (no tolerance), and stops if they fail or if the lower bound of the g coefficient is negative.

**(7) Positivity.** For 0 <= g <= r, 8 sqrt2 g >= (8 sqrt2/r) g^2. A positive g al coefficient may be dropped since g, al >= 0. Cubic terms and remainder are together <= (r sum|c_e| + R r^2)|th|^2 =: cub|th|^2, and |th|^2 <= g^2+al^2+b^2. The remaining 3x3 rational matrix (diagonal lower bounds; off-diagonal midpoints, with the sum of the off-diagonal radii in each row subtracted from the diagonal) minus cub times the identity has positive leading minors. Result:
 **F >= 15.25 (g^2+al^2+b^2)** on the box; cub <= 4.144.
So for th != 0, N > 0 on a 3-dimensional space and mu_3 p^2 < 9pi^2. At th = 0 the domain is the 2x1 rectangle: mu_3 = pi^2, p = 3, equality. QED

## 7. Part IV: Proposition B
**Proposition B.** If g <= 2/11, al <= 1/5 and 1+al^2 >= be(2-g), then mu_3 p^2 <= 9pi^2, with equality only at (0,0,1/4).
Labels such as S12 name lines of trap_thm6_check.py, which checks the number in exact arithmetic.

**7.1 Coordinates.** Let m be the segment joining the midpoints of the bases. Rescale so that the bases have projected mean length 1, as follows. Put the x-axis along m and let the bases have direction (s,1), s = al = tan of the angle between m and the normal to the bases. Points are x = X+sy, X = l xi, y = H Y, with |xi| < 1, |Y| < 1/2, H = 1+om xi.
- om = (B1-B2)/(B1+B2) = g/(2-g) for base lengths B1 >= B2, so 0 <= om <= 1/10.
- |m| = 2l. In the old scale |m| = h sqrt(1+al^2), and the mean base 2-g corresponds to sqrt(1+s^2) here. So 2l = h(1+al^2)/(2-g), and the hypothesis says exactly **l >= 1/2**.
Put a = s^2 in [0,.04], b = om^2 in [0,.01], S = 1+a, sig = S/l^2. The point (0,0,1/4) is a = b = 0, l = 1.
The change (x,y) -> (X,y) has Jacobian 1, and |grad u|^2 = (1+a)u_X^2-2s u_X u_y+u_y^2, with u_y = u_Y/H and u_X = (u_xi-om Y u_Y/H)/l.
Write E for the average over xi and Y. Up to a common factor 2l, mass is M(u) = E[H u^2], and K(u) = E[H|grad u|^2]/pi^2.
*Half perimeter (this scale):* the bases contribute sqrt(1+a), the legs are sqrt((2l±s om)^2+om^2). By concavity of the root,
 p <= q0(l) := 1+a/2+2l+(1+a)b/(4l). Put La = 9/q0^2 <= 9/p^2.
**It is enough that N = La M-K is positive definite on a 3-dimensional space;** then mu_3 p^2 < 9pi^2.

**7.2 Common part.** All averages below are exact (I1-I31). Let phi = sin(pi xi/2). M(1) = 1, K(1,.) = 0, M(1,phi) = 4om/pi^2, M(phi) = 1/2, K(phi) = sig/8. Eliminating 1 leaves for phi
 Phi = La/2-sig/8-16b La/pi^4, and l^2 Phi = J := c_b x-S/8, with x = l^2 La, c_b = 1/2-16b/pi^4 >= .49835 (S8).

**7.3 Space I: 1, phi, v = C-A chi,** C = cos(pi xi), chi = sin(pi xi/2) sin(pi Y).
- M(1,C) = 0, M(C) = 1/2, M(phi,C) = -20om/(9pi^2), K(phi,C) = -8om sig/(9pi^2), K(C) = sig/2.
- chi is odd in Y. So it has no mass coupling with functions of xi. For w = w(xi), only the term -2s u_X u_y couples: K(w,chi) = -(s/(l pi^2)) E[w' phi] Ey[(sin pi Y)'] = -(2s/(l pi^2)) E[w' phi]. This is 0 for w = phi and 8s/(3pi^2 l) for w = C.
- M(chi) = 1/4. In K(chi) the s-term vanishes by parity in Y, and E[phi^2/H] <= 1/(2(1-b)) by pairing xi with -xi. So K(chi) <= e := sig(1/16+.0083b)+1/(4(1-b)) (S4).
Take A = (8s/(3pi^2 l))/(e-La/4) (e - La/4 > 0 for l >= l0, the range where Space I is used: section 7.7, M13 and the lines there; S22 bounds Phi, not this). Twice the Schur complement of v is at least
 **(I) La-sig+2(8/(3pi^2))^2 a/(l^2(e-La/4))-2T^2/Phi, T = om(20La-8sig)/(9pi^2).**
If Phi > 0 and (I) > 0, the bound is strict.

**7.4 Space II: 1, phi, G = g(xi) sin(pi Y), g = 1+6om xi.** M(1,G) = M(phi,G) = 0 and K(phi,G) = -2s/(pi^2 l). 2M(G) = E[Hg^2] = 1+16b. In 2K(G) the s-term vanishes; the u_X part is sig b(36-6)/pi^2 + 2Ey[Y^2cos^2 pi Y] sig b q, and the u_y part is q := E[g^2/H]. Writing 1/H = 1-om xi+b xi^2/H twice, q <= 1+8b+b(1/3+24b/5+b(1/5+36b/7)/(1-om)) <= 1+8.4094b (S6). Twice the Schur complement is at least
 **(II) La(1+16b)-(1+8.4094b)-c b sig-.082128 a/(l^2 Phi), c = 3.0751 (S3, S5, S7).**
If Phi > 0 and (II) > 0, the bound is strict.

**7.5 The dividing length l0 = 1-.8a+2.4b.** It lies in [.968,1.024] (S9). There q0 = 3-1.1a+(4.8+th)b, th = (1+a)/(4l0) in [.2441,.2686] (S10, S11).
- *La.* Write q0 = 3(1-u), u = (1.1a-(4.8+th)b)/3, so La = (1-u)^-2 >= 1+2u >= 1+.7333a-3.3792b (S12, S13). Also La = 1+2u+u^2(3-2u)/(1-u)^2. The factor increases for 0 <= u < 1 and is <= 3 for u <= 0. If u >= 0, then u <= 1.1a/3; if u < 0, then |u| <= (4.8+th)b/3. So La <= 1+.7499a-3.2749b (S14, S15).
- *sig.* With w = .8a-2.4b, sig = (1+a)(1-w)^-2. In the same way 1+2.6a-4.8b-4.8ab <= sig <= 1+2.7477a-4.6191b (S16, S17).
- *Ranges.* .966 <= La <= 1.03, .9536 <= sig <= 1.11, Phi >= .3426 (S18-S22).
*(I) > 0.* La-sig >= -2.0144a+1.2399b. By 1/(1-b) <= 1+1.0102b, l0^2(e-La/4) = (1+a)(1/16+.0083b)+(l0^2/4)(1/(1-b)-La) <= (1/16)(1-1.74a+18.56b) (S23-S25). Since 1/(1+t) >= 1-t, the gain is >= 2.3359a-43.36ab (S1, S26); split 43.36ab equally, using b <= .01 and a <= .04. The last term is <= .1246b (S27, S28). In total (I) >= .1047a+.248b (S29, S30).
*(II) > 0.* La(1+16b) >= 1+.7333a+(16-3.3792-.5407)b. The phi term is <= .2559a (S31). In total (II) >= .477a+.257b (S32, S33).
So both hold at l0 unless a = b = 0.

**7.6 (II) for 1/2 <= l <= l0.** We show (II) is decreasing in l. q0' = 2-(1+a)b/(4l^2) is in [1.989,2] (M1), and q0-l q0' = 1+a/2+(1+a)b/(2l) > 0.
- x' = 18l(q0-l q0')/q0^3 > 0, so J increases. J >= .1433 at l = 1/2 (M2, M3), so Phi > 0 on the range. With q0 >= 1+2l, l/q0^3 <= 1/16, so x' <= 1.16 and J' <= .58 (M4). So the phi term .082128a/J changes at a rate <= .094 (M5).
- -c b sig has derivative 2c b S/l^3 <= .0641/l^3 (M6).
- La(1+16b) has derivative <= -18(1.989)/q0^3. l/q0 increases with l and is >= .2468 (M7).
Multiplying by l^3: 18(1.989)(l/q0)^3 > .0641+.094 l^3 (M8). So (II) at l is >= (II) at l0. This is > 0 if (a,b) != 0. For a = b = 0, (II) = 9/(1+2l)^2-1 > 0 for l < 1.

**7.7 (I) for l >= l0.** We show l^2(I) = x-S+2(8/(3pi^2))^2 a/E0-F(x) is increasing. Here E0 = e-La/4 and F(x) = 2b(20x-8S)^2/(81pi^4 J).
- x' >= 18l/q0^3 >= 17.4/q0^3 (M9), and J > 0 since it increases.
- E0 >= n(l) := (1+a)/(16l^2)+(1-La)/4. n' = -(1+a)/(8l^3)+4.5q0'/q0^3 > 0, since 36q0'(l/q0)^3 > 1+a (M10). At l0, n >= .0625-.025a >= .0615 by the bounds of 7.5 (M11-M13). So E0 >= .0615. (This also gives e > La/4 for l >= l0, as needed in 7.3.)
- e decreases, so E0' <= -La'/4 = 4.5q0'/q0^3 <= 9/q0^3. The gain term falls at a rate <= .1461a(9/q0^3)/.0615^2 <= 13.92/q0^3 (S2, M14).
- With r = (20x-8S)/J, F'(x) = (2b/(81pi^4)) r(40-c_b r) <= (2b/(81pi^4)) 400/c_b <= .0041 (M15).
So the derivative is >= (17.4(1-.0041)-13.92)/q0^3 > 0 (M16). Hence (I) > 0 for l >= l0 if (a,b) != 0. For a = b = 0, (I) = 9/(1+2l)^2-1/l^2 > 0 for l > 1.

**7.8 Conclusion.** Every l >= 1/2 is covered with strict inequality, except a = b = 0, l = 1. That point is the 2:1 rectangle, where mu_3 p^2 = 9pi^2 (rectangle of sides 1 and 2: eigenvalues 0, pi^2/4, pi^2, pi^2, ... and p = 3). QED

## 8. Conclusion, equality, and what the proof rests on
By section 5 every parameter point is in part I, in an accepted cell, in A or in B. All are strict except the points (0,0,1) and (0,0,1/4), both the 2:1 rectangle, where equality holds. This proves the theorem, given the scripts below.

| Item | Kind |
|---|---|
| Sections 1-3 and the reductions in 4-7 | by hand; trap_thm6_check.py checks 89 labelled constants and inequalities of sections 2, 3 and 7 (its docstring says 6 where 7 is meant, and "every"), not the argument joining them |
| Accepted cells of part II | computer, exact arithmetic: trap_cert_exact.py. Floating point (trap_cert.py, numpy floating point, scipy) only proposes trial functions |
| Proposition A | computer, exact arithmetic: trap_local_exact.py |
| Lemma K | proved here for polygons; due to Kroeger (primary source not read) |
| Used from the literature | min-max; the ODE of J_0; the first 20 decimals of pi |

| Script (in checks/) | Run on 2026-12-28 |
|---|---|
| trap_cert_exact.py | passed, checks/logs/cell-run.txt |
| trap_cert.py (imported by it) | proposals only |
| trap_local_exact.py | passed, checks/logs/long-side-box-run.txt |
| trap_thm6_check.py (imports trap_local_exact.py) | passed, 89/89 steps, checks/logs/constants-run.txt |

Commands, from checks/: `python trap_cert_exact.py run NEWSTATE 600`, `python trap_local_exact.py`, `python trap_thm6_check.py`. Each exits 0 only on success. Run without -O.
The scripts are kept exactly as they were run, so some comments in them are out of date: box A is no longer floating point (section 6), Lemma K replaces the citation of Kroeger's bound, section 4 replaces the references to "notes 13.x" (working notes, not part of this package), and the docstring of trap_thm6_check.py says "section 6" where section 7 is meant. Mentions of trapezoid_theorem.md and "Theorem 6" mean this file and Proposition B; trap_local.py is an older floating-point script that is not included.
By hand only, not by script: how (I) and (II) are assembled from the averages; that l/q0 increases and l/q0^3 <= 1/16; J' <= .58; the formula for n' and E0' <= 9/q0^3; F' <= 400K/c_b with K = 2b/(81 pi^4); that (3-2u)/(1-u)^2 increases; the even split of the ab term.
Second program for part II: indep_compact_check.py was written by another Claude instance from the text of this proof, without opening the certificate scripts or run logs. It has its own cell test (it also uses Lemma K) and certified all of Q outside A and B (checks/logs/second-program-run.txt). The proof does not depend on it.
Trust: Python integers, Fractions and math.isqrt, numpy's object-array operations on them (moments, products and matrix sums in trap_cert_exact.py), and the correctness of the three programs.
Not done: Lean, human review. GPT Sol's review did not rerun the full cell sweeps or open the earlier rectangle paper.
