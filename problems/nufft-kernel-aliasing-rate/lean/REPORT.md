# Lean proof: what it proves and what it does not

*Written by an AI model (Claude Opus 5.6). Not peer reviewed.* Lean 4.34.1, Mathlib commit d13f23b723.

## Result

Both claims of [the written proof](../proof.md) about Conjecture 15 of A. H. Barnett
([arXiv:2001.09405v2](https://arxiv.org/abs/2001.09405v2)) are proved in full: the explicit bound for
σ = 2, and the disproof for every σ > 1. No outside theorem is assumed. The Lean proof uses a
**different and more elementary construction** than the written proof (see below).

## Definitions (`Nufft/Defs.lean`)

- `ft ψ ξ` is `∫ ψ(x) e^{iξx} dx`, the paper's convention.
- `aliasErr A ψ n` is the error (18) with `k` ranging over `A`: the supremum over `k ∈ A`, `x ∈ ℝ` of
  `|∑_{m≠0} ψ̂(k+mn) e^{i(k+mn)x}|`, divided by the infimum over `k ∈ A` of `|ψ̂(k)|`, in `[0, ∞]`.
- `realBand N` is all real `k` with `|k| ≤ N/2`; `intBand N` is the integers among them.
- `IsKernel ψ L`: `ψ` is integrable, of bounded variation on ℝ, and zero outside `[-L, L]`.
- `IsProper A ψ n`: the aliased series converges absolutely for `k ∈ A`, and the denominator is
  positive. So no junk value (a divergent sum, `0/0`) is ever counted as a small error.
- `rates A N σ`: the numbers `c` such that for all large `w` some proper kernel supported in
  `[-πw/n, πw/n]`, `n = σN`, has error at most `C e^{-cw}`. The conjecture says that the supremum
  of this set is `π√(1 - 1/σ)`.

## Statements (`Nufft/Main.lean`)

```lean
theorem theorem1 : ∃ g : ℝ, 0.7299 ≤ g ∧ g ≤ 0.783 ∧ ∀ N : ℝ, 0 < N → ∀ w : ℝ, 1 ≤ w →
    ∃ ψ : ℝ → ℝ, IsKernel ψ (Real.pi * w / (2 * N)) ∧ Continuous ψ ∧ (∀ x, ψ (-x) = ψ x) ∧
      IsProper (realBand N) ψ (2 * N) ∧
      aliasErr (realBand N) ψ (2 * N) ≤ ENNReal.ofReal (440 * Real.exp (-(Real.pi * g * w)))

theorem rate_two_lt : Real.sqrt (1 - 1/2) < 0.7299

theorem theorem2 {σ : ℝ} (hσ : 1 < σ) : ∃ g C : ℝ, Real.sqrt (1 - 1/σ) < g ∧
    ∀ N : ℝ, 0 < N → ∀ w : ℝ, 1 ≤ w →
    ∃ ψ : ℝ → ℝ, IsKernel ψ (Real.pi * w / (σ * N)) ∧ Continuous ψ ∧ (∀ x, ψ (-x) = ψ x) ∧
      IsProper (realBand N) ψ (σ * N) ∧
      aliasErr (realBand N) ψ (σ * N) ≤ ENNReal.ofReal (C * Real.exp (-(Real.pi * g * w)))

theorem better_rate {σ : ℝ} (hσ : 1 < σ) : ∃ c : ℝ, Real.pi * Real.sqrt (1 - 1/σ) < c ∧
    ∀ N : ℝ, 0 < N → c ∈ rates (realBand N) N σ ∧ c ∈ rates (intBand N) N σ

theorem conjecture15_false {σ N : ℝ} (hσ : 1 < σ) (hN : 0 < N) :
    ¬ IsLUB (rates (realBand N) N σ) (Real.pi * Real.sqrt (1 - 1/σ))

theorem conjecture15_false_int {σ N : ℝ} (hσ : 1 < σ) (hN : 0 < N) :
    ¬ IsLUB (rates (intBand N) N σ) (Real.pi * Real.sqrt (1 - 1/σ))
```

The trivial case that the public page keeps separate is in `Nufft/Trivial.lean`:

```lean
theorem trivial_case {N w : ℝ} {n : ℕ} (hN : 0 < N) (hn : 2 ≤ n) (hNn : N < n) (hw : n ≤ w) :
    ∃ ψ : ℝ → ℝ, IsKernel ψ (Real.pi * w / n) ∧ Continuous ψ ∧ IsProper (intBand N) ψ n ∧
      aliasErr (intBand N) ψ n = 0
```

## Differences from the written proof

No error was found in the written proof; its Parts A, B and C were not themselves formalised. The
Lean proof reaches the same statements this way:

1. **One function is enough.** Suppose `f` is entire, `|f(t²)| ≤ C e^{πθ|Im t|}`, `f` is real on
   the real line, `|f| ≤ 1` on `[(1-b)², (1+b)²]` and on `[(2-b)², ∞)`, and `f ≥ cosh κ` on
   `[0, b²]`, where `b = 1/(2σ)`. With `T_j` the Chebyshev polynomial and `S(t) = (sin(πt/3)/(πt/3))³`,
   the kernels with transform `T_j(f(t²)) S(t)`, `t = ξ/n`, `j = ⌊(w-1)/θ⌋`, reach the rate `κ/θ`
   with an explicit constant (`Construct.lean`).
2. **Every σ > 1** (`General.lean`). Take `θ` so large that `cos(πθ√(s-(1-b)²))` has two consecutive
   zeros `z < z'` in the unused gap, and multiply it by `1 - ε(s-m)/((s-z)(s-z'))` with
   `b² < m < (1-b)²` and `ε` small. The factor is in `[-1,1]` on the aliased bands and above 1 on the
   wanted band, so the rate is strictly larger than `π√(1-1/σ)`.
3. **σ = 2** (`Two.lean`). Take `cos(πθ√(s-0.68))` with `θ = 0.785` and move its first two zeros to
   `0.92` and `4.54`. The bounds follow from the cosine product (proved in `CosProd.lean`),
   log-concavity between zeros, and the values at five points, using `3.1415 < π < 3.1416`.

So no conformal map, Schwarz reflection or Phragmén-Lindelöf principle is needed. The direction of
Paley-Wiener that is used is proved in `PaleyWiener.lean` by moving the line of integration.

Smaller differences:

- The Lean value is `g = 0.7299` exactly. The written `g` is a different number, defined by an integral.
- The decay factor is a cube, not a square, so the kernels are Lipschitz.
- For the trivial case the kernel is `(1 + cos x)^D` on `[-π, π]`, not a sum of exponentials; it is
  also continuous.

## What is not proved

- The best possible rate. Nothing is claimed about it, in Lean or on paper.
- Barnett's result that `π√(1 - 1/σ)` can be approached. It is not needed for the disproof.
- That the set `rates` is the paper's meaning. This is a reading of its wording. The kernels
  counted here must also have an absolutely convergent aliased series and a nonzero denominator; this
  only makes the class smaller, so exceeding the conjectured supremum inside it is the stronger statement.

## Files

| File | Content |
|---|---|
| `Defs` | transform, error (18), kernels, rates |
| `CosSqrt`, `CosProd` | the entire function `cos √z`; its product formula |
| `PaleyWiener` | support of the transform; from `F` to the kernel |
| `Sinc` | the decay factor and the bound for the shifted sum |
| `Construct` | from one function `f` to kernels for every `w ≥ 1` |
| `Quotient` | moving two zeros |
| `General`, `Two` | the functions `f` for every σ > 1 and for σ = 2 |
| `Trivial` | the trivial case |
| `Main`, `Audit` | the statements above; axiom printout and non-vacuity checks |

## Checking it

`MATHLIB_PACKAGES=<packages folder of a built Mathlib> RECHECK=1 ./build.sh` compiles every file,
prints the axioms of each theorem, and replays each file in the kernel with `leanchecker`. The recorded
run is in [replay-log.txt](replay-log.txt).
