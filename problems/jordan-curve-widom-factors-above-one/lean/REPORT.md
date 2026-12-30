# Lean: Julia sets whose Widom factors stay above 1

AI-written. No human has checked that the Lean statements match the mathematics. Not peer reviewed. Nothing here is a claim of novelty. Lean 4.34.1, Mathlib commit d13f23b723. Code Apache 2.0, text CC BY 4.0. Research coordinated by Theo7c; credit for the problem and the earlier work is in the main README.

## What is proved

The whole of "What is claimed" in the main README, as one theorem, `WidomJulia.claim` in [WidomJulia/Main.lean](WidomJulia/Main.lean):

```lean
theorem claim :
    (∀ c : ℂ, 0 < ‖c‖ → ‖c‖ ≤ 0.096 →
      (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = julia (X ^ 2 + C c)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n →
        ENNReal.ofReal (1 + ε) ≤ widom n (julia (X ^ 2 + C c))) ∧
    (∀ P : ℂ[X], 2 ≤ P.natDegree → Disjoint (closure (postcrit P)) (julia P) →
      IsConnected (julia P) → (∀ (a : ℂ) (r : ℝ), julia P ≠ Metric.sphere a r) →
      1 < ⨅ (n : ℕ) (_ : 1 ≤ n), widom n (julia P))
```

Also proved:

- `quadratic` (Bound.lean), Theorem 2 of the written proof with its constant: for `c = μ/2 - μ²/4` and `0 < |μ| < √3/8` the Julia set is a Jordan curve of capacity 1, and `W_n² ≥ 1 + (|μ|²/6)(√3/8 - |μ|)²` for every `n ≥ 1`.
- `quadratic_c` (Quad.lean): the same curves in terms of `c`, `0 < |c| ≤ 0.096`, with capacity 1.
- `hyperbolic` (Hyper.lean): the second part with an explicit `ε` in place of the infimum.
- `liminf_quadratic` (Main.lean): `liminf W_n > 1` for the quadratic curves, the wording of the published question.

## The definitions (WidomJulia/Defs.lean and Lift.lean)

- `filled P`: points with bounded forward orbit under `P`. `julia P`: its boundary. For polynomials of degree at least two this is the usual Julia set.
- `logCap E`: the supremum of `exp(-I(m))` over Borel probability measures `m` on `E`, where `I(m)` is the double integral of `log(1/|z-w|)` with values in `[-∞, +∞]`. This is the usual logarithmic capacity. `cap_eq_logCap` proves that on bounded sets it equals the cut-off capacity used in the earlier Lean proof.
- `widom n E`: the least sup norm on `E` of a monic polynomial of degree `n`, divided by `logCap E ^ n`.
- `postcrit P`: the forward orbits of the critical values. `P` is called hyperbolic when the closure of `postcrit P` does not meet `julia P`. This is one of the standard equivalent definitions and the one the written proof uses. The equivalence with uniform expansion on the Julia set is not in Lean.
- Values are in `[0, ∞]`. The quotient is the usual real number because a polynomial Julia set has positive, finite logarithmic capacity (a classical fact; for the quadratic curves Lean shows the capacity is exactly 1). With capacity 0 the quotient would be infinite, so it is positivity that gives the statement its usual meaning. For the hyperbolic part the proof only needs capacity at most 1 after scaling, so the capacity being exactly 1 there is not stated.

The hypotheses are not empty: `hyperbolic_example` shows that `z² + c` meets all four conditions of the second part for every `0 < |c| ≤ 0.096`.

## Differences from the written proof

- Nothing is cited. Mathlib has no Grunsky inequality, lambda-lemma, Böttcher map, Montel theorem or exterior Riemann map in usable form, so what is needed is proved here.
- Quadratic part: the Grunsky inequality is used only in the form needed, from an area argument in the earlier Lean files (`RUBIN55`). The curve comes from a contraction argument and not from the lambda-lemma. The Schwarz-Pick step and the constant are as written.
- Hyperbolic part: same plan (blow-up, limit, continuation across an arc, rigidity). The exterior map is built from logarithms along the connected Julia set and then pulled in from infinity; this also shows that no critical point escapes. The proof does not use that the Julia set is locally connected or that the exterior map extends continuously to the circle: it works at interior points near the boundary and uses Harnack's inequality for the boundary value.
- No error was found in the statements of Theorems 2 and 3.

## What is not proved

- Theorem 1 of the written proof for an arbitrary continuum. It is not part of "What is claimed"; it would need the exterior Riemann map of a general continuum.
- The corollary for every `c ≠ 0` in the main cardioid is not stated separately.
- That a circle has `W_n = 1` for all `n` (a remark in Theorem 3).
- Any statement about novelty or priority.

## Checking it

`MATHLIB_PACKAGES=<packages folder of a built Mathlib> RECHECK=1 ./build.sh` compiles every file and replays every module in Lean's kernel with leanchecker. The saved output of a clean run is [replay-log.txt](replay-log.txt). Every theorem named above depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `native_decide` or added axiom.

The folder `RUBIN55/` is the earlier Lean proof of the published question, unchanged.
