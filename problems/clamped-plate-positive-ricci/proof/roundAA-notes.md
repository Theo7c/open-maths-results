# the middle range for n = 6, and the map in n

## Statement
**Candidate Theorem AA (computer-assisted, given the cited theorems).** n = 6, every fraction from .5 to .8837: every smooth open Omega in S^6 has Lambda(Omega) >= Lambda(cap of the same volume), equality only for a cap.

## 1. Changes from n = 5 (PROVED by hand)
aa-box.py is t-box.py with n as a parameter: recursion c_{j+1} = c_j (j^2+(n-1)j+lam)/((j+1)(2j+n)); in forms() the constants n+1, n-1, n+2 for 6, 4, 7. Tail for n >= 4: |c_{j+1}/c_j| <= .5(1+((n/2-2)j+K)/j^2). With n = 5 it reproduces the first line of part T's log (4360 cells, margin .164).
aa-cstar.py: KK = (D'+(n-1)CL)/F2, the rest as roundY section 2.

## 2. n = 6, certified ranges (COMPUTER-PROVED)
| Part | Range of zR | Boxes | Open | Smallest margin | Seconds |
|---|---|---|---|---|---|
| T(R), aa-box.py | 1 to 1.48 | 471 slices, 40,862 cells | 0 | .0029 in (ii), at the upper end | 154 |
| c*, aa-cstar.py | 1 to 1.48 | 415 slices, 214,000 cells | 0 | see below | 198 |
| (J) and two caps, aa-cap.py | 1 to 1.4765625 | 44 boxes | 0 | S ratio .986 (must be < 1) | 133 |

| zR | certified c* >= | used in (J) | p0 |
|---|---|---|---|
| 1 to 1.125 | 1.12 | 1 | .2 |
| 1.125 to 1.203 | .63 | .5 | .2 |
| 1.203 to 1.297 | .13 | 0 | .15 |
| 1.297 to 1.4766 | -1.09 | -1.5 | .15 |
K at the hemisphere is the first root (aa-first.py, 6100 boxes); continuity as in roundT section 4.

## 3. A simpler two-cap step, for every n (PROVED by hand; aa-cap.py)
p-cap.py needs elementary functions, which even n does not have. Here only point values are needed. h = sin^(n-1)(I'/I-J'/J).
- Let Kh >= K*(R0) for the box [R0,R1]. S increases in K between poles. So it is enough that S(Kh;a,b) < 0 with J(a) > 0, or J(b) >= 0 at Kh.
- At Kh, h(a) increases in a (Riccati, as roundG section 2), and Y = -h(b) decreases in b once Y > 0, since dh/dt = sin^(n-1)(2Kh+p^2-q^2) and p^2-q^2 = Y^2/sin^(2n-2)+2qY/sin^(n-1) > 0.
- So on a strip [a_i,a_{i+1}] and for ALL R in the box: h(a_{i+1}) < -h(b_i) is enough, where V(b_i) >= V(R1)-V(a_i). Strips run from share p0 until J(b_i) >= 0 or half the volume.
- J' < 0 on (0,R1] at Kh is checked by boxes, so J has at most one zero. lambda_D(share p0) > lam is checked as J > 0 on the closed cap at K = lam.
- Equal shares a = b (each half the volume) are excluded too: J > 0 at Kh on the closed half-volume cap, so K(R) <= Kh < lambda_1(half cap); the code checks this [R25].
It does not reach the tiny shares part P needs, but C1 covers those here.

## 4. The theorem for n = 6 and its inputs
| Fractions | Route | Status |
|---|---|---|
| (0,.5] | (R): M0, G2, G3, part A | reviewed, two codes for M0 and G2 (R18) |
| [.5,.8837] | T(R), C1 (reviewed), two caps | this file |
| [.87,1) | Theorem W | reviewed (R22) |
CITED: Kristaly's two-cap theorem and equality argument, Faber-Krahn, Talenti, Levy-Gromov, first mode of a cap positive.

## 6. Uniform in n: scaled forms and the first obstacle
z = 1-sqrt(nu) zeta, zeta = sqrt(n) cos t, y = zeta at the edge, K = n k0. Put W = sqrt(n) W^, A = sqrt(n) A^, V = n V^, X = sqrt(n) X^, sigma = 1-nu zeta^2. Then
- L = sqrt(n) L^, L^ = sigma W^+A^+nu zeta;  k = n k^, k^ = V^+nu-2nu zeta W^;  q = k0^2/V^^2
- D' = n D^, D^ = sigma^2 W^^2-(1+nu)sigma zeta W^+nu zeta A^+nu^2 zeta^2-(1-nu)sigma+2 sigma V^-sigma A^ X^
- d log F2/d zeta = -2(W^(A^+nu zeta)-nu-V^)/L^
- KK/n = (D^+(1-nu)zeta L^)/F2,  H/sqrt(n) = L^ sqrt(sigma)/F2,  bracket/n = (1-nu)(1-nu y^2/(1-nu y^2))+c*/n
- with m^ = V^-A^W^:  E4/n^2 = 2W^A^(sigma m^+nu zeta A^)-nu sigma(A^-zeta m^)^2+k^ q (sigma m^+nu zeta A^)^2.
**theta-g^2 itself is O(nu)** (n(1-g^2/theta) = 4.8, 5.0, 5.1 at zeta = 1 for n = 50, 200, 1000), but E4 has that cancellation removed: E4/n^2 has a positive limit there. So nu = 0 can lie inside a closed box. The other relative margins at the hemisphere stay above .5 (n = 50 to 1000, zeta >= 1).
The two-cap step and (J) at the hemisphere are already uniform (part G); section 3 gives the step for boxes in y.
**First obstacle: the far zone, zeta from about 3 to sqrt(n).** Our series start at the pole, which moves to infinity, and need of order n terms. Near the edge part G's start at zeta = 0 (Lemma G1 plus Taylor) is available. Far out a chart in s = 1/zeta and nu zeta^2 in [0,1] is needed. There the ratio rho of the I-part to the J-part behaves like zeta^(-2 k0), not smooth in s; it must be a free parameter with its own bound. That makes four variables (s, nu zeta^2, k0, rho). The margins there are wide (.9 and more in E2, E3).
**A limit of the method (HEURISTIC):** as zeta -> infinity at nu = 0, zeta W^ -> k0-1, A^/zeta -> 1, V^ -> k0, m^ -> 1, so E4/n^2 -> 3k0-2. So theta >= g^2 with this weight needs K/n > 2/3 in the limit, which is about fraction .935 (floating, n = 200). Beyond that another weight is needed even where T(R) still holds.
