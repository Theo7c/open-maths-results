# Lean proof: what it proves and what it does not

*Written by an AI model (Claude Opus 5.6). Not peer reviewed.* Lean 4.34.1, Mathlib commit d13f23b723.

## Result

The disproof is complete for the usual first Robin eigenvalue, the infimum over the Sobolev space `H¹(Ω)` with weak
derivatives and boundary traces. For every nonzero `α < α* = 2π(j'₁,₁)²` (21.28 < α\* < 21.32) an explicit kind
of thin triangle beats the disc, so the conjecture of Freitas and Laugesen fails at every such `α`, in
both arXiv formulations (scale-invariant, and for given area). An earlier version used `C¹` trial functions only;
that these give the same eigenvalue is now proved, for every bounded open convex set.

This covers the counterexamples and inequalities in section 1.1 and Theorems 1 and 2 of [the written proof](../disproof.md). Where existence is needed Lean gives a thin triangle; above the threshold it gives D(α) ≤ α/2, not the strict inequality written there. **It does not cover
Theorem 3 or Corollary 4** (see below). The case `α < 0` is not claimed as new.

Each domain's eigenvalue is finite (standard Robin theory on bounded Lipschitz domains; Lean does not need a separate attainment theorem). The infimum is taken in the extended reals: for `α < 0` the infimum **over domains** is −∞ because thin triangles make it unbounded.

## Statements

Definitions (`ROBIN/Sobolev.lean`). `Dom Ω`: `Ω` is an open, convex, bounded, nonempty plane set.
`AdmH Ω u`: `u ∈ H¹(Ω)` and `∫_Ω u² > 0`.

```lean
def IsWeakDeriv (Ω) (u : ℂ → ℝ) (g : ℂ → ℂ →L[ℝ] ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ v : ℂ,
    ∫ z in Ω, u z * fderiv ℝ φ z v = -∫ z in Ω, g z v * φ z

energyH Ω β u = (∫ z in Ω, ‖weakDeriv Ω u z‖ ^ 2) + β * ∫ z in frontier Ω, trace Ω u z ^ 2 ∂μH[1]
lambda1 Ω β   = ⨅ u : {u // AdmH Ω u}, energyH Ω β u / ∫ z in Ω, u z ^ 2        -- in EReal
FH Ω α        = area Ω * lambda1 Ω (α / perimeter Ω)
mH α          = ⨅ Ω : {Ω // Dom Ω}, FH Ω α

def ConjectureAt (α : ℝ) : Prop :=                                -- arXiv:1905.07658, Conjecture D
  ∀ (c : ℂ) (R : ℝ), 0 < R → ∀ Ω, Dom Ω → FH (ball c R) α ≤ FH Ω α

def ConjectureAreaAt (α : ℝ) : Prop :=                            -- arXiv:1811.05573v2, Section 1
  ∀ (c : ℂ) (R : ℝ), 0 < R → ∀ Ω, Dom Ω → area Ω = area (ball c R) →
    lambda1 (ball c R) (α / perimeter (ball c R)) ≤ lambda1 Ω (α / perimeter Ω)
```

The trace is the `L²(∂Ω)` limit of the boundary values of smooth functions converging to `u` in `H¹(Ω)`.

Final theorems (`ROBIN/Final.lean`; `tri h` is the open triangle with vertices `0`, `1 ± hi`):

```lean
theorem conjecture_false : ¬ (∀ α, ConjectureAt α) ∧ ¬ (∀ α, ConjectureAreaAt α)

theorem conjecture_false_H1 {j α : ℝ} (hj : IsFirstPosZero (deriv J1) j) (h0 : α ≠ 0)
    (h1 : α < 2 * π * j ^ 2) : ¬ ConjectureAt α ∧ ¬ ConjectureAreaAt α

theorem triangle_beats_disc_H1 {j α : ℝ} (hj : IsFirstPosZero (deriv J1) j) (h0 : α ≠ 0)
    (h1 : α < 2 * π * j ^ 2) :
    ∃ h : ℝ, 0 < h ∧ Dom (tri h) ∧ FH (tri h) α < FH (ball 0 1) α

theorem counterexample_one :
    FH (tri (1/100)) 1 ≤ ((0.70 : ℝ) : EReal) ∧ ((0.92 : ℝ) : EReal) < FH (ball 0 1) 1

theorem section11_H1 {α : ℝ} (h0 : 0 < α) (h1 : α < 4 * π / 3) :
    ∃ h : ℝ, 0 < h ∧ Dom (tri h) ∧ FH (tri h) α < FH (ball 0 1) α

theorem theorem1_H1 {α : ℝ} (hα : α < 0) : mH α = ⊥ ∧ Dom (tri (|α| / (12 + 4 * |α|))) ∧
    FH (tri (|α| / (12 + 4 * |α|))) α < FH (ball 0 1) α

theorem theorem2_H1 {j α : ℝ} (hj : IsFirstPosZero (deriv J1) j) (h0 : 0 < α) :
    (∀ c : ℝ, α / 2 < c → ∃ h : ℝ, 0 < h ∧ Dom (tri h) ∧ FH (tri h) α < (c : EReal)) ∧
    mH α ≤ ((α / 2 : ℝ) : EReal) ∧
    (((α / 2 : ℝ) : EReal) < FH (ball 0 1) α ↔ α < 2 * π * j ^ 2) ∧
    (α < 2 * π * j ^ 2 → ∃ h : ℝ, 0 < h ∧ Dom (tri h) ∧ FH (tri h) α < FH (ball 0 1) α)

theorem exists_j : ∃ j : ℝ, IsFirstPosZero (deriv J1) j
theorem alphaStar_bounds {j : ℝ} (hj : IsFirstPosZero (deriv J1) j) : 21.28 < 2*π*j^2 ∧ 2*π*j^2 < 21.32
```

The step that was missing (for any `Ω` with `Dom Ω`):

```lean
theorem smooth_dense      -- smooth functions on the plane are dense in H¹(Ω)          (Dense.lean)
theorem trace_ineq        -- ‖φ‖_{L²(∂Ω)} ≤ C (‖φ‖_{L²(Ω)} + ‖∇φ‖_{L²(Ω)}) for φ ∈ C¹  (BoundaryTrace.lean)
theorem weakDeriv_ae_eq   -- the weak derivative is unique                             (Equal.lean)
theorem exists_trace      -- every H¹ function has a trace
theorem IsTrace.ae_eq     -- the trace is unique
theorem IsTrace.tendsto   -- it does not depend on the approximating sequence
theorem FH_eq_FE (hΩ : Dom Ω) (α : ℝ) : FH Ω α = FE Ω α     -- H¹ value = C¹ value
```

Density: dilate about an interior point, then mollify. Trace inequality: the boundary is parametrised by the angle about
an interior point, and that map is Lipschitz.

## The definitions are not empty

- `admH_one`: nonzero constants are admissible on every domain.
- `FH_zero`, `conjecture_zero`: at `α = 0` every domain has value 0, so there the conjecture holds.
- `counterexample_one` gives finite numerical bounds on both sides.
- `c1_weakDeriv`, `c1_trace`: for `C¹` functions the weak derivative and trace are the usual ones.
- `FH_disc`: all discs have the same value.

## Differences from the written proof

- Theorem 1 uses another cut-off function, and J₁ is defined by its power series, as in the earlier version.
- "Domain" means open set. Perimeter and boundary integrals use one-dimensional Hausdorff measure.
- The eigenvalue is the infimum of the Rayleigh quotient, the definition used in the written proof. That the infimum is
  attained, or solves the boundary value problem, is not proved.
- No error was found in the parts of the written proof covered here.

## What is not proved

- **Theorem 3**: for `0 < α ≤ 1/25` the infimum is exactly `α/2` and no convex domain attains it. The written proof cites the
  Payne–Weinberger inequality with its sharp constant, which Mathlib does not have.
- **Corollary 4**, which depends on Theorem 3.
- The remark that the disc's value is strictly below `α/2` for `α > α*` (Lean proves "at most").
- Anything for `α ≥ α*` about whether the disc is a minimiser, and anything about earlier work.

The disproof does not use any of these.

## Files

`Alpha1`, `Defs`, `Triangle`, `Disc`, `Negative`, `Positive`, `Bessel`, `DiscBessel`, `Theorem2`, `Main` are the earlier `C¹`
version, unchanged. `Sobolev`, `Affine`, `Density`, `Dense`, `BoundaryTrace`, `Equal`, `Scale`, `Final` are new.

## Checking it

`MATHLIB_PACKAGES=<packages folder of a built Mathlib> CLEAN=1 RECHECK=1 ./build.sh` compiles every file, prints the
axioms of the final theorems, and replays each file in the kernel with `leanchecker`. The recorded run is in
[replay-log.txt](replay-log.txt).
