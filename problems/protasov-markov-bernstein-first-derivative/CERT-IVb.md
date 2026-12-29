> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed. Partial theorem for l = 1 only; 4 <= n < exp(10^13) and every l >= 2 are not settled here. The lines below are the working note; only names, internal version labels and file names were edited (see [PROVENANCE.md](PROVENANCE.md)).

Update (29 December 2026, added later): a second version of the n = 3 certificate does not need the assumption about mpmath's interval exp, sin, cos and pi; see [CERT-TAYLOR.md](CERT-TAYLOR.md). The first program and its two runs still rely on it.

# CERT-IV: interval-arithmetic certificate for NOTE6 (4.1), n = 3, l = 1

Written by Claude Opus 5.6, 28 Dec 2026. **This is CERT-IVb: a full copy of CERT-IV.md (frozen at the text the final review read) with the fixes of the final cross-family review (GPT Sol, AI review, not peer review: n = 3 HOLDS under the stated arithmetic assumptions). Changes are summarised in PROVENANCE.md and were checked by a fresh Claude reviewer (same family, AI review, not peer review) on 28 Dec 2026: all HOLD; a second GPT Sol check later that day agreed. No Lean.
The full run has been made twice and printed CERTIFIED both times (section 4). The result rests on the TRUST ASSUMPTION of section 5.**
Code for the recorded runs, before the assertion guard in [verify](verify/README.md): `cert_torus_iv.py`, sha256 f153b4cfdb15ca2396b43fe53bd71bb48a6f40c62305d95f47de89316d2683d9. Tests: `test_iv.py`. Line numbers refer to that version.

## 1. What a CERTIFIED output proves, and what it does not

The code printed `CERTIFIED (interval arithmetic)` (section 4). Given the TRUST ASSUMPTION and the trust list in section 5, this proves:

> For the true nodes 0 < a < b of T (n = 3) and the true M = m_{1,3} = 1+p, inequality **(4.1) of NOTE6 holds with strict `<`** at every (h1,h2,h3) in (bd D)^3 with sum abs(h_k - hbar) > 0.1.

0.1 is the tube of Thm 1' (`--tube` changes it; the program refuses a width for which it cannot verify (3.6)).

It does **not** prove: anything inside the tube (Thm 1' does that); Thm 2, Thm 1', Lemma 1 or Lemma 3 of NOTE6, which are separate written proofs (reviewed by Claude and, on the frozen text, by GPT Sol; AI reviews, not peer review); anything for n >= 4 or l >= 2;
Conjecture 1. Together with those results it gives only **l = 1, n = 3**:

> **(n = 3, CONDITIONAL on NOTE6 Lemmas 1, 3, Thms 1', 2 and on this certificate under the TRUST ASSUMPTION of section 5.)** M_1(h) <= m_{1,3} for every h in D^3, D = {abs(z) <= 1, Re z > 0}, the right half-disc, which is Protasov's domain (arXiv:2209.12250v1, s.2 and Definition 1). So M_{1,3} = m_{1,3}.
> The same bound holds on the closure Dbar^3, Dbar = {abs(z) <= 1, Re z >= 0}, **the domain of the n = 3 extension** (with P_h the bounded functions in the span): the weights c_i(h) of NOTE6 are continuous on Dbar^3 and U <= M there by NOTE6 Thm 2.

The certificate works on (bd D)^3, which includes the imaginary segment i[-1,1]; that part lies in Dbar but not in D. The overall label stays **partial theorem**: large n is NOTE5b Thm P, with n_0 = exp(10^13) from NOTE7b, and 4 <= n < exp(10^13) is OPEN. A failure of (4.1) would not be a counterexample. `smoke` and `TIME LIMIT` outputs prove nothing.

## 2. The box argument (exact mathematics, before rounding)

Write D for the determinant of (4.1), g_0 = A1 B3 - A3 B1 - h1 D, g_1 = B3, g_2 = A3 (signs are irrelevant), A_j = f_a[h1..hj], B_j = f_b[h1..hj]. (4.1) is sum abs(g_i) < M abs(D).

- **Coordinates.** sigma in [-2,2]: h = e^{i pi sigma/2} on [-1,1], h = -i(2+sigma) on [-2,-1], h = i(2-sigma) on [1,2]. This covers bd D. Boxes are products of closed cells with half-width r = 2^-j and centre a multiple of r. No box crosses a corner sigma = +-1.
- **Symmetry.** (4.1) is symmetric in h, so only boxes meeting sigma_1 <= sigma_2 <= sigma_3 are kept.
- **Linear part.** With offsets e_k = sigma_k - centre, F(e) = sum abs(lin g_i(e)) - M Re(ph lin D(e)) is convex in e, so its maximum is at one of the 8 vertices. Any fixed ph with abs(ph) <= 1 is allowed, because Re(ph D) <= abs(D).
- **Remainder (NOTE6 (4.2), re-derived here).** Along a segment from the centre each h_k moves with arc-length speed <= rho and second derivative <= rho^2, rho = largest arc-length half-width. With Z = sum h_k y_k, y_k >= 0, sum y_k = s: abs(Z') <= rho s, abs(Z'') <= rho^2 s,
  so I_h has second derivative <= rho^2 (s^2+s) e^{-ms}, m = min Re h on the box. For E[Y e^{-Z}], Y = (U*HU)_00, abs(Y) <= 1, abs(Y') <= rho, abs(Y'') <= rho^2, the bound is rho^2 (s^2+3s+1) e^{-ms}. The Taylor remainder is half of this. By NOTE6 Lemma 1,
  up to sign D = V0 I_h(t), g_i = V0 w_i I_h(t^(i)), g_0 = V0 (lambda I_h(t) + E[Y e^{-Z}]), V0 = ab(b-a)/2, w_a = b/(a(b-a)), w_b = a/(b(b-a)), lambda = 1/a+1/b. Total:
  (rho^2/2) V0 { [(S^2+S)(M+lambda)+S^2+3S+1] e^{-mS} + w_a(b^2+b)e^{-mb} + w_b(a^2+a)e^{-ma} }, S = a+b.
- **Tube.** 3 abs(h_k-hbar) = abs(2h_k-h_i-h_j), and moving inside the box changes sum abs(h_k-hbar) by at most (4/3) sum rho_k. A box is skipped only if the bound for the whole box is <= the tube width.
- **Series.** f_x[z_1..z_r] = sum_{m>=r-1} (-x)^m/m! H_{m-r+1}(z), cut after m = K = 36. As abs(z) <= 1, abs(H_{m-r+1}) <= C(m,r-1), so the tail is at most x^(r-1)/(r-1)! (x^J/J!)/(1-x/(J+1)), J = K+2-r.

## 3. Rounding rules

| Rule | Statement | Why valid | Where |
|---|---|---|---|
| R1 | After each `+ - *` and `sqrt` on doubles, step one double outward (`dn`, `up`) | IEEE 754: these operations are correctly rounded to nearest, so the exact value lies between the two neighbours of the result, subnormals and overflow included. No division, power or transcendental function is used on doubles. Nearest rounding, no flush to zero and no extra precision are asserted at each start | `dn`,`up` l.21; `I` l.24; `fp_selfcheck` l.53 |
| R2 | Interval product = min/max of the four rounded end products, then one step outward; complex products from real ones | `nextafter` is monotone, so stepping after min/max bounds every one of the four exact products | `I.__mul__` l.30; `C.__mul__` l.42 |
| R3 | abs(z): largest/smallest absolute values of re and im, then R1 at each square, sum and root | negation, min and max are exact | `mag`,`mig` l.33; `abs_up` l.44; `abs_lo` l.47 |
| R4 | Every sum is a loop or a chain of single additions, each rounded outward. No np.sum, dot, einsum, tensordot, matmul, prod or det in any enclosure (python `sum` occurs once, in `ratio`, which is printed only) | induction on R1 | `Hs` l.202; `dd` l.207; `evaluate` l.212; `remainder` l.241; `in_tube` l.250; `bound` l.261 |
| R5 | mpmath.iv number to doubles: convert each end, then move outward until an **exact** comparison confirms it | integers compared exactly; does not depend on mpmath's rounding | `to_I` l.68 |
| R6 | exp, cos, sin, pi only through mpmath.iv at 50 digits (169 bits), then widened by 2^-120 (relative and absolute). numpy's versions are never used | **TRUST ASSUMPTION, not proved** (section 5): the exact value lies within 2^-120 (1+m) of the interval mpmath.iv returns, m = its largest absolute value. At 169 bits this allows an internal error of about 2^49 units in the last place | `pad` l.82; `ivexp`.. l.88; `hpoint` l.175; `decay` l.187 |
| R7 | All constants (pi/2, M, coefficients (-x)^m/m!, tails, V0, w, lambda, S, tube) are formed in mpmath.iv from the node enclosures and rounded by R5. Decimals enter as strings (`iv.mpf('0.1')`). Other double literals (.5, 2^-k, integers) are exact | iv `+ - * /` use exact integer arithmetic with directed rounding | `Setup` l.147; `tube_ok` l.140 |
| R8 | Nodes: Krawczyk test in mpmath.iv. X = box of radius 1e-32 about an approximate root, K(X) inside int X gives exactly one zero in X, and it lies in K(X). Also checked: 0 < a < b, positive leading coefficient, inside the box of NOTE6 Lemma 3. The **enclosures** of a, b, M are carried through everything | Krawczyk's theorem; the 2x2 system p_a = p_b, q_a = q_b and the derivatives p_a' = a q_a', p_b' = b q_b' of NOTE6 Lemma 3. This removes the rounded-node caveat (NOTE6 review fix 4) | `node_maps` l.99; `nodes` l.106 |
| R9 | Box closed only if the upper end of max over vertices + remainder is `< 0`. nan and inf never pass. abs(ph) <= 1 is checked with R1 | section 2; the slack 1e-9 of cert_torus.py is gone | `bound` l.261; `process` l.283 |
| R10 | Tube skip only if the rounded-up bound for the whole box is <= the rounded-down 3*width; (3.6) with q <= 1/2 and 2+delta-e^delta > 0 is checked in mpmath.iv at that width. The error terms of (3.6) increase with Sigma, so smaller Sigma is covered | section 2 | `in_tube` l.250; `tube_ok` l.140 |
| R11 | Box centres, half-widths, halving and the ordering test are exact | dyadic numbers with under 40 bits; r = 2^-j and "c is a multiple of r" are asserted for every box | `initial` l.298; `children` l.304; `process` l.283 |

Centre values serve only to choose ph and to print U/M. If a centre provably violates (4.1) the program stops with "(4.1) FAILS". Every level asserts tube + certified + split = boxes.

## 4. Running it

`python cert_torus_iv.py run --limit 540` prints every level, stops itself at the limit and saves its state after each level and at the limit; `--resume` continues. The state file stores a hash of the code and the tube width and is refused if either differs. It must come from an earlier run on the same machine: a resumed certificate also relies on that file being untouched, so a single uninterrupted run is better evidence.

### Status: RUN TWICE, CERTIFIED BOTH TIMES (COMPUTED, interval arithmetic, under the trust assumption of section 5)

| | Receipt 1 | Receipt 2 |
|---|---|---|
| Log | `verify/cert_run_1.txt` | `verify/cert_run_2.txt` |
| Machine | one compute machine (recorded in the working log, not in the log text) | the same |
| Start (UTC, 28 Dec 2026) | 16:33:52 | 16:35:56 |
| mpmath | 1.4.1 | 1.3.0 |
| python, numpy | 3.14.4, 2.5.5 | 3.14.4, 2.5.5 |
| sha256 of cert_torus_iv.py | f153b4cfdb15ca2396b43fe53bd71bb48a6f40c62305d95f47de89316d2683d9 | the same |
| Boxes certified | 60854 | 60854 |
| Boxes in the tube | 460 | 460 |
| Boxes split | 9430 | 9430 |
| Largest certified bound | -2.308e-06 | -2.308e-06 |
| Time, exit code | 7.7 s, 0 | 7.7 s, 0 |

Both printed `CERTIFIED (interval arithmetic): NOTE6 (4.1), n=3, l=1, strict on (bd D)^3 outside sum|h_k-hbar| <= 0.1`, with the same counts at every level and the same printed node enclosures. Both ran uninterrupted on the same machine, with the same numpy: they differ only in the mpmath release.

Tests: `test_iv.py` parts `basic`, `nodes` and `analytic` PASSED, 0 failures (test log not included here); the cross-family reviewer reports that test_iv.py also passed on a second machine under mpmath 1.3.0 (working log, 17:50Z). Tests are evidence, not proof.

## 5. What is trusted, and gaps

- **TRUST ASSUMPTION (not proved, and not guaranteed by mpmath).** For every call of mpmath.iv exp, sin, cos and pi made by the program (50 digits, 169 bits), the exact value lies in the returned interval after both ends are moved outward by 2^-120 (1+m), m = the larger absolute value of the two ends (`pad`, l.82).
  The mpmath documentation says that its support for interval arithmetic "is still experimental, and many functions do not yet properly support intervals" (mpmath.org/doc/current/contexts.html, read 28 Dec 2026), and it gives no error bound of this size.
  Support is only empirical: two releases (1.3.0 and 1.4.1) give the same result, and `test_iv.py` found no failure in 2000 inputs each for exp, cos and sin and one for pi. An error common to both releases would not show up this way. If the assumption fails, the certificate proves nothing.
- Also trusted: IEEE behaviour of the CPU and numpy's elementwise + - * sqrt nextafter min max; mpmath's basic interval arithmetic (+ - * / and decimal conversion).
- Used from NOTE6 (written proofs, not re-proved by the program): Lemma 1 with HCIZ (used for the remainder), Lemma 3's identification of the zero (a,b) with T's nodes, and M = 1+p.
- Review: Claude (same family as the author) HOLDS; GPT Sol (different family, on the frozen text) HOLDS under the stated arithmetic assumptions; it did not check mpmath's internals. Both are AI reviews, not peer review.
- To remove the assumption: replace the four transcendental calls by a library with proved error bounds, or by explicit Taylor series with remainder in iv + - * / only. Not done in this program; done later, with series in whole numbers, in [CERT-TAYLOR.md](CERT-TAYLOR.md).
