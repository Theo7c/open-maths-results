# The n = 3 certificate without the assumption on mpmath's exp, sin, cos and pi

> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed. Partial theorem for l = 1 only; 4 <= n < exp(10^13) and every l >= 2 are not settled here.

Written by Claude Opus 5.6, 29 December 2026. No Lean, no human check, no novelty claim. Reviewed by GPT Sol (codex `gpt-6.2-sol`, medium effort), read-only, one run on 29 December 2026: mathematics and code HOLD, wording holds with fixes. The fixes were applied and not re-read. The reviewer repeated the full run with the same result; it did not run the Arb cross-check, inspect mpmath 1.4.1, or re-prove NOTE6. AI review is not peer review.

[CERT-IVb.md](CERT-IVb.md) proves inequality (4.1) of NOTE6 for n = 3 by computer, but only under a TRUST ASSUMPTION (its section 5): that mpmath's interval versions of exp, sin, cos and pi are accurate to a stated margin. The program [verify/cert_torus_taylor.py](verify/cert_torus_taylor.py) does not use those four functions. It computes them from series, in whole numbers, with the error bounds proved below. **So this version does not need the assumption about those four functions.** The first program and its two runs still do. Section 4 lists what is still trusted.

Everything else is unchanged: [verify/cert_torus_taylor.py](verify/cert_torus_taylor.py) is [verify/cert_torus_iv.py](verify/cert_torus_iv.py) with rule R6 (`pad`, `ivexp`, `ivcos`, `ivsin`, `ivpi`) replaced by rule R6' and three header lines edited. So sections 1 to 3 of CERT-IVb.md apply, except R6, with this reading: a single uninterrupted run that prints `CERTIFIED (interval arithmetic)`, with Python's assertions switched on (no `-O`), proves the statement in its section 1, given the trust list in section 4 below. A run continued with `--resume` also relies on an untouched state file.

## 1. Rule R6'

Let W = 400 and u = 2^-W. A pair of integers (lo, hi) stands for the statement lo u <= value <= hi u. Python integers are exact. Every lower end is rounded with floor (`//`, `>>`) and every upper end with ceiling (`cdiv`), so each step below keeps the statement true. All quantities that are multiplied or divided are >= 0.

- **Input (`fixed`).** An endpoint x is an exact binary fraction (-1)^s m 2^e. The pair encloses abs(x); it is exact if e >= -W. Infinities and nan are refused.
- **Output (`exact`).** The pair becomes an mpmath interval with exactly those two ends; an assertion compares them as integers.

**exp.** Take y = abs(x)/2^k with k such that the upper end of y is at most 1/2 (asserted). The terms t_n = y^n/n! satisfy t_n = t_{n-1} y/n, so floor and ceiling of this recursion enclose them. Write T for the integer upper end of t_n, so t_n <= T u. The loop stops at the first n >= 1 with T <= 1. The terms left out satisfy t_{n+j} <= t_n 2^-j, so together they are at most t_n <= T u, and T is added to the upper integer; the lower end needs nothing because all terms are >= 0. Squaring k times gives e^abs(x) (all numbers positive, so squaring keeps the order). For x < 0 the reciprocal is taken, with the ends exchanged. As e^x increases, an interval [a, b] gives [lower end at a, upper end at b].

**cos and sin.** The input must lie in [-2, 2] and must not contain numbers of both signs (both asserted; the program has no other inputs). Let abs(x) run over [l, h]. For every such x, abs(x)^n/n! lies between l^n/n! and h^n/n!, which are enclosed by the same recursion. Terms with a plus sign add (lower, upper) and terms with a minus sign subtract (upper, lower), so the pair encloses the Taylor polynomial at every x in the interval. The loop stops when n >= 8 and the integer upper end of h^n/n! is at most 1. If n is this first power that was not used, the polynomial has all terms of degree < n, and Taylor's theorem with Lagrange remainder gives an error of at most abs(x)^n/n!, because every derivative of sin and cos is at most 1 in absolute value. The upper end of h^n/n! is subtracted below and added above. For sin of negative numbers the signs are exchanged.

**pi.** Machin's formula pi = 16 arctan(1/5) - 4 arctan(1/239). For q > 1, arctan(1/q) = sum (-1)^n/((2n+1) q^(2n+1)) is alternating with decreasing terms, so stopping leaves an error of at most the first term left out. The loop stops when the rounded-up term is at most u, and one such unit is subtracted below and added above.

## 2. Runs

| | Run 1 | Run 2 |
|---|---|---|
| Log | [verify/taylor_run_1.txt](verify/taylor_run_1.txt) | [verify/taylor_run_2.txt](verify/taylor_run_2.txt) |
| Start (UTC, 29 December 2026) | 10:05:34 | 10:08:47 |
| python, numpy, mpmath | 3.12.5, 2.3.5, 1.3.0 | 3.12.5, 2.3.5, 1.4.1 |
| sha256 for these runs, before the [assertion guard](verify/README.md) | c5c910fe2e597351b26b183ae66eba6196aee6e6d43822a6f55906383c2c7972 | the same |
| Boxes certified, in the tube, split | 60854, 460, 9430 | the same |
| Largest certified bound | -2.308e-06 | the same |
| Time, exit code | 25.5 s, 0 | 24.9 s, 0 |

Both ran uninterrupted, on one machine that is not the one used for the runs in CERT-IVb.md, and printed `CERTIFIED (interval arithmetic)`. The counts at every level, the printed node enclosures and the printed bound equal those of the two earlier runs of cert_torus_iv.py.

## 3. Cross-check (evidence, not proof)

[verify/test_taylor.py](verify/test_taylor.py) compares the four functions with Arb (through python-flint 0.9.0), a separate library for rigorous interval arithmetic, at 1400 bits. Log: [verify/taylor_test_log.txt](verify/taylor_test_log.txt). It checks that each result contains Arb's value and is not wider than expected.

- 24053 checks on random and special inputs: no failure.
- All 569 calls that the certificate makes in a full run (140 exp, 236 cos, 192 sin, 1 pi): no failure.
- 16 planted errors were all caught, and 4 inputs outside the allowed domain were all refused.

## 4. What is still trusted

- Python's integers; IEEE behaviour of the CPU and numpy's elementwise + - * sqrt nextafter min max, as in CERT-IVb.md.
- mpmath's basic interval arithmetic: + - * /, negation and decimal conversion, all rounded outward; that it stores and reads given endpoints unchanged; its exact comparisons; and its conversion of doubles to exact numbers. mpmath calls its interval support experimental. The program still uses mpmath's ordinary exp to find an approximate node and a matrix for the Krawczyk test (R8); errors there cannot make the test pass wrongly.
- The written proofs used from NOTE6 (Lemmas 1 and 3, Theorems 1' and 2), checked by AI models only.

With these, M_{1,3} = m_{1,3}. Nothing here concerns 4 <= n < exp(10^13) or l >= 2, which stay open.
