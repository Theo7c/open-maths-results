# Lean proof: what it proves and what it does not

*Written by an AI model (Claude Opus 5.6). No human has checked it.* Lean 4.34.1, Mathlib commit d13f23b723.

## Result

**Both conjectures of arXiv:2211.15110v2, read literally, are disproved in Lean**, over the Sobolev space `H¹(Ω)` with weak
derivatives and boundary traces.

- **Conjecture 1**: false for one explicit circular sector, of radius 1 and angle 32/27. It has `κ₁ = μ₂`, and the limit is below 8.3,
  while the conjecture asks for at least `P²/(2|Ω|) = 8.560…`.
- **Conjecture 2**: false for the 2 × 1 rectangle. This follows from the source's own result on rectangles and is not a finding
  of this project.

**The written note claims more than this.** See "What is not proved".

## Conjecture 1

The source, as quoted in [the written proof](../proof.md): *Let Ω be a convex domain in R² such that κ₁ = μ₂. Then
lim_{c→μ₂} c ∫_{∂Ω} u_c ≥ ½ P²/|Ω|, with equality holding if and only if Ω is a disk or a regular polygon with k sides, k ≥ 4.*
Here `-Δu_c = c u_c` in Ω and `∂_ν u_c = -1` on the boundary.

```lean
gradH Ω u z  = (toDual ℝ ℂ).symm (weakDeriv Ω u z)                 -- weak gradient
dirH Ω u v   = ∫ z in Ω, inner ℝ (gradH Ω u z) (gradH Ω v z)
mass Ω u v   = ∫ z in Ω, u z * v z
bdryH Ω u    = ∫ z in frontier Ω, trace Ω u z ∂μH[1]               -- boundary integral, by arclength
muTwoH Ω     = sInf {q | ∃ u, MemH1 Ω u ∧ ∫ z in Ω, u z = 0 ∧ 0 < mass Ω u u ∧ q = dirH Ω u u / mass Ω u u}
kappaH Ω     = sInf {q | ∃ u, MemH1 Ω u ∧ bdryH Ω u = 0 ∧ 0 < mass Ω u u ∧ q = dirH Ω u u / mass Ω u u}
IsSolH Ω c u = MemH1 Ω u ∧ ∀ p, MemH1 Ω p → dirH Ω u p - c * mass Ω u p = -bdryH Ω p

def Conjecture1 : Prop := ∀ Ω : Set ℂ, IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → Ω.Nonempty →
  kappaH Ω = muTwoH Ω → ∀ (u : ℝ → ℂ → ℝ) (L : ℝ),
    (∀ᶠ c in 𝓝[≠] muTwoH Ω, IsSolH Ω c (u c)) →
    Tendsto (fun c => c * bdryH Ω (u c)) (𝓝[≠] muTwoH Ω) (𝓝 L) →
    1/2 * (perimeter Ω ^ 2 / area Ω) ≤ L

theorem not_conjecture1 : ¬ Conjecture1                             -- NEUMANN/Conj1.lean

-- S = {r e^{iθ} : 0 < r < 1, |θ| < 16/27}
theorem sector_counterexample :
    IsOpen S ∧ Convex ℝ S ∧ Bornology.IsBounded S ∧ S.Nonempty ∧
    perimeter S = 86/27 ∧ area S = 16/27 ∧
    kappaH S = muTwoH S ∧ 361/25 ≤ muTwoH S ∧ muTwoH S < 29/2 ∧
    (∀ c : ℝ, 0 < c → c < 29/2 → ∃ u, IsSolH S c u) ∧
    ∃ L : ℝ, 0 ≤ L ∧ L < 83/10 ∧ 856/100 < 1/2 * (perimeter S ^ 2 / area S) ∧
      ∀ l : Filter ℝ, l ≤ 𝓝 (muTwoH S) → ∀ u : ℝ → ℂ → ℝ, (∀ᶠ c in l, IsSolH S c (u c)) →
        Tendsto (fun c => c * bdryH S (u c)) l (𝓝 L)
```

**Is this only loose wording?** No. The sector is an ordinary convex Lipschitz domain, of a type the source itself treats. The failure
is by a definite margin, and it is the inequality that fails, not just the list of equality cases.
`Conjecture1` contains only the inequality; the full conjecture implies it, so it is false too.

**Nothing is empty.** `sector_counterexample` proves that solutions exist for every `0 < c < 14.5`, on both sides of `μ₂`, and that the
limit exists and is the same whichever solutions are chosen and from whichever side `c` tends to `μ₂`.

A separate floating-point calculation (not part of the proof) gives `μ₂ ≈ 14.4784` and a limit of about 2.919, inside the proved bounds.

## Conjecture 2

The source: *Let Ω be a symmetric domain with a line of symmetry. Suppose that μ₂ has only even modes. Then κ₁ < μ₂.*

```lean
IsModeH Ω c u = MemH1 Ω u ∧ 0 < mass Ω u u ∧ ∀ p, MemH1 Ω p → dirH Ω u p = c * mass Ω u p

def Conjecture2H : Prop := ∀ Ω : Set ℂ, IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → Ω.Nonempty →
  (∀ z, starRingEnd ℂ z ∈ Ω ↔ z ∈ Ω) → (∃ u, IsModeH Ω (muTwoH Ω) u) →
  (∀ u, IsModeH Ω (muTwoH Ω) u → ∀ᵐ z ∂volume.restrict Ω, u (starRingEnd ℂ z) = u z) →
  kappaH Ω < muTwoH Ω

theorem not_conjecture2H : ¬ Conjecture2H                           -- NEUMANN/Conj2.lean
```

Here loose wording does matter. The rectangle has two mirror lines, and the authors may have meant domains with exactly one.
The written proof treats that case (Theorem 4); Lean does not.

## Differences from the written proof

- **Another sector.** The angle is 32/27 = 1.185…, not 1.19, so that the area and perimeter are rational.
- **No Bessel functions and no interval arithmetic.** Bounds come from polynomials with rational coefficients, checked
  inside Lean (`Cert.lean`). [`sector_certificates.py`](../verify/sector_certificates.py) shows how such polynomials were found; Lean does not
  rely on it.
- **No intermediate value argument.** One named sector is enough for the disproof.
- `μ₂` and `κ₁` are infima of the Rayleigh quotient. That they are attained is not proved.
- "Domain" means open set. Perimeter and boundary integrals use one-dimensional Hausdorff measure.
- No error was found in the parts of the written proof covered here.

## What is not proved

- **Theorem 1 in full**: that the limit takes every value in [0, 9.7], so that no positive constant can replace ½.
- **The Corollary**: that some sector gives equality exactly.
- **Theorem 2**: the numbers for the angle 1.19.
- **Theorem 3**: smooth, strictly convex counterexamples.
- **Theorem 4**: Conjecture 2 for domains with exactly one mirror line.
- Anything about earlier work, or about the wording in the printed journal article.

## Files and credit

- `NEUMANN/Defs`, `Algebra`, `AlgKey`, `AlgSol`, `System`, `Wirt`, `Poinc`, `Rint`, `Green`, `Main`: the earlier partial version, unchanged
  (`C¹` functions: `lemma1`, `lemma2`, `lemma3`, `rectangle`, `not_conjecture2`).
- `ROBIN/`: density of smooth functions in `H¹`, and boundary traces, for bounded open convex sets. Taken from the Lean package of
  the Robin eigenvalue note in the same collection. The only change is one import line in `Sobolev.lean`.
- New: `H1` (infima over `H¹` equal those over `C¹`; completeness), `Conj2`, `Cert`, `Radial`, `Arc`, `Sector`, `Fiber`, `Bounds`
  (lower bounds for functions odd and even in `θ`), `Trial` (test functions), `AlgMin`, `SectorC1`, `SectorH1` (existence of `u_c`), `Conj1`.

Lean files: Apache License 2.0. This text: CC BY 4.0. Research coordinated by Theo7c; the proofs are AI-generated.

## Checking it

`MATHLIB_PACKAGES=<packages folder of a built Mathlib> CLEAN=1 RECHECK=1 ./build.sh` compiles every file, prints the axioms of the
final theorems (only `propext`, `Classical.choice`, `Quot.sound`), and replays each file in the kernel with `leanchecker`. The recorded
run is in [replay-log.txt](replay-log.txt).
