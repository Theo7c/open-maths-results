# Lean: Widom factors of polynomial preimages of a segment tend to 2

AI-written. The statements were compared with both versions of the source by another AI model (GPT 6.2 Sol, 31 December 2026); no human has checked that they match the mathematics. Not peer reviewed. Nothing here is a claim of novelty. Lean 4.34.1, Mathlib commit d13f23b723. Code Apache 2.0, text CC BY 4.0. Research coordinated by Theo7c; credit for the problem and the earlier work is in the main README.

## What is proved

The whole of "What is claimed" in the main README, in [WidomTree/Main.lean](WidomTree/Main.lean). `preim P a b` is the set of `z` with `P(z)` on the segment from `a` to `b`.

Conjecture 1 of arXiv:2312.12992, as published:

```lean
theorem shabat {P : ℂ[X]} (hP : P.Monic) (hN : 1 ≤ P.natDegree)
    (hc : ∀ c : ℂ, P.derivative.eval c = 0 → P.eval c = -2 ∨ P.eval c = 2) :
    Tendsto (fun n => widom n (preim P (-2) 2)) atTop (𝓝 2)
```

Every monic polynomial whose critical values all lie in [-2,2]:

```lean
theorem widom_preim {P : ℂ[X]} (hP : P.Monic) (hN : 1 ≤ P.natDegree)
    (hc : ∀ c : ℂ, P.derivative.eval c = 0 → P.eval c ∈ segment ℝ (-2 : ℂ) 2) :
    Tendsto (fun n => widom n (preim P (-2) 2)) atTop (𝓝 2)
```

Under the same hypotheses, the two statements of the written theorem:

- `logCap_preim`: `logCap (preim P (-2) 2) = 1`.
- `chebNorm_preim`: `Tendsto (fun n => RUBIN55.chebNorm n (preim P (-2) 2)) atTop (𝓝 2)`.

A general segment, which includes the journal version (Conjecture 7.1):

```lean
theorem widom_segment {P : ℂ[X]} (hN : 1 ≤ P.natDegree) {a b : ℂ} (hab : a ≠ b)
    (hc : ∀ c : ℂ, P.derivative.eval c = 0 → P.eval c ∈ segment ℝ a b) :
    Tendsto (fun n => widom n (preim P a b)) atTop (𝓝 2)
```

The hypotheses are not empty: the file applies `shabat` to `z³ - 2` (a star with three arms, one critical value) and to `z³ - 3z` (critical values -2 and 2), and shows that the preimages are never empty. The condition "degree at least 1" is the intended setting of polynomial preimages: a constant polynomial does have a critical value under the source's derivative definition, but its preimage is empty or the whole plane. The default build checks every module listed in modules.txt.

## The definitions (WidomJulia/Defs.lean and RUBIN55/Final.lean)

- `logCap E`: the supremum of `exp(-I(m))` over Borel probability measures `m` on `E`, where `I(m)` is the double integral of `log(1/|z-w|)` with values in `[-∞, +∞]`. This is the usual logarithmic capacity.
- `RUBIN55.chebNorm n E`: the least sup norm on `E` of a monic polynomial of degree `n`.
- `widom n E`: `chebNorm n E / logCap E ^ n`. Values are in `[0, ∞]`; the capacity is exactly 1 for a monic `P` and the segment [-2,2], so there the quotient is an ordinary number.

These two files and `RUBIN55/Cap.lean`, `RUBIN55/CapUpper.lean` are copied unchanged from the Lean proof about Julia sets in the same collection. `WidomTree/Affine.lean` holds lemmas from that proof.

## Differences from the written proof

The route is different, because Mathlib has no Riemann mapping of an exterior domain, Faber polynomials or boundary behaviour of conformal maps in usable form. Nothing is cited.

- **The exterior map** is replaced by a function on the closed unit disc without finitely many points of the circle. It solves `v^N P(x/v) = 1 + v^(2N)` and is found by lifting along a covering map (`Cover.lean`, `Dat.lean`). Injectivity and the corners at the vertices are not needed.
- **Upper bound** (`Cut.lean`, `Interp.lean`, `Upper.lean`): the trial polynomials are sums of `z^i T_e(P(z))`, with `T_e(t + 1/t) = t^e + t^(-e)`. The coefficients come from Lagrange interpolation at the `N` solutions over one point, after a cut-off near the exceptional points. There are no Faber polynomials and no Kovari-Pommerenke formula, so sections 3.3 to 3.6 of the written proof are not checked by Lean.
- **Lower bound** (`Circ.lean`, `Lower.lean`): same idea as section 2 (almost every point of E is reached from two points of the circle whose product is constant on pieces, and an odd-frequency kernel is averaged). The pieces are measurable sets instead of arcs.
- **Capacity** (`CapE.lean`): at most 1 by monic polynomials of every degree with one common bound; at least 1 by the image of the uniform measure on the circle.

No error was found in the statements. The written proof's own upper-bound argument was not formalised, so Lean confirms the result and not that text line by line.

## What is not proved

- Any rate of convergence or asymptotics of the Chebyshev polynomials.
- The remark in section 6 about sets with the S-property (a heuristic there).
- Any statement about novelty or priority. The chapter by Alpan named in the main README is still unread; this is a gap in the search for earlier work.

## Checking it

`MATHLIB_PACKAGES=<packages folder of a built Mathlib> RECHECK=1 ./build.sh` compiles every file and replays every module in Lean's kernel with leanchecker. The saved output of a clean run is [replay-log.txt](replay-log.txt). Every theorem named above depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `native_decide` or added axiom.
