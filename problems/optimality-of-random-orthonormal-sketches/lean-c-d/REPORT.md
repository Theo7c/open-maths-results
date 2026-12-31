# Lean check: exactly when Conjecture 7.1(c) holds, and part (d), over ℝ and ℂ

**Status: with the existing [packages](https://github.com/Theo7c/open-maths-results/tree/main/problems/optimality-of-random-orthonormal-sketches) for (a) and (b), every mathematical claim in the summary of the public page about Epperly–Webber, arXiv:2605.19096v2, Conjecture 7.1 now has a Lean proof over both fields: (a) and (b) true, the exact list of sizes for (c), and a better method than generalised Nyström.** One stronger theorem in the written proof, the dimension-free version of (d), is still paper-only. The Lean code was written by Claude. No human has checked it. Lean says nothing about novelty.

## Statements proved

The exact list for part (c):

```lean
theorem nystrom_iff (𝕜 : Type) [RCLike 𝕜] {n l r q : ℕ} (hq : q + alpha 𝕜 < l) (hlr : l ≤ r)
    (hrn : r ≤ n) : NystromOptimalAt.{0} 𝕜 n l r q ↔ (r = l ∨ (q = 0 ∧ 2 * r ≤ n))

theorem nystrom_false (𝕜 : Type) [RCLike 𝕜] {n l r q : ℕ} (hq : q + alpha 𝕜 < l) (hlr : l < r)
    (hrn : r ≤ n) (h : 0 < q ∨ n < 2 * r) : ¬ NystromOptimalAt.{0} 𝕜 n l r q
```

Part (d), a method better than generalised Nyström approximation:

```lean
theorem genNys_not_optimal (𝕜 : Type) [RCLike 𝕜] {d n k l r q : ℕ} (hq : q + alpha 𝕜 < l)
    (hl : l + alpha 𝕜 < k) (hk : k ≤ d) (hlr : l < r) (hrd : r ≤ d) (hrn : r ≤ n) :
    ∃ (Θ : Type) (_ : MeasurableSpace Θ) (P : Measure Θ) (_ : IsProbabilityMeasure P)
      (Ω : Θ → Matrix (Fin n) (Fin l) 𝕜) (Ψ : Θ → Matrix (Fin d) (Fin k) 𝕜),
      Measurable Ω ∧ Measurable Ψ ∧ (∀ θ, (Ω θ).rank = l) ∧ (∀ θ, (Ψ θ).rank = k) ∧
      Measurable (fun x : Matrix (Fin d) (Fin k) 𝕜 × Matrix (Fin d) (Fin l) 𝕜 ×
        Matrix (Fin k) (Fin n) 𝕜 => gnp x.1 x.2.1 x.2.2) ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        worst P r q (fun θ A => gnp (Ψ θ) (A * Ω θ) ((Ψ θ)ᴴ * A)) ≠ ⊤ ∧
        ∀ (Θ' : Type) [MeasurableSpace Θ'] (P' : Measure Θ') [IsProbabilityMeasure P']
          (Ω' : Θ' → Matrix (Fin n) (Fin l) 𝕜) (Ψ' : Θ' → Matrix (Fin d) (Fin k) 𝕜),
          Measurable Ω' → Measurable Ψ' → (∀ᵐ θ ∂P', (Ω' θ).rank = l) →
          (∀ᵐ θ ∂P', (Ψ' θ).rank = k) →
          worst P r q (fun θ A => gnp (Ψ θ) (A * Ω θ) ((Ψ θ)ᴴ * A)) ≤
              ENNReal.ofReal ρ * worst P' r q (fun θ => genNys (Ω' θ) (Ψ' θ)) ∧
          worst P r q (fun θ A => gnp (Ψ θ) (A * Ω θ) ((Ψ θ)ᴴ * A)) <
            worst P' r q (fun θ => genNys (Ω' θ) (Ψ' θ))
```

`worst P r q F` is the largest mean squared Frobenius error of `F` over all d × n matrices of rank r, divided by the squared error of the best rank-q approximation. `genNys` is A Ω (Ψ\*AΩ)⁺ Ψ\*A with the Moore–Penrose pseudoinverse (`pinv_spec` proves the four Penrose equations). `gnp Ψ Y Z`, with Y = AΩ and Z = Ψ\*A, is the better method: generalised Nyström followed by the projection onto {X : Ψ\*X = Z} (`gnp_eq`). It sees only the two sketches and Ψ. The description as generalised Nyström plus projection holds for the winning left embedding, which has orthonormal columns, on the almost sure event that the core has full column rank for a rank-r input; for a general Ψ the same formula need not be that projection. On arbitrary inputs the code uses a total formula with an inverse Gram matrix. The statement compares it with generalised Nyström under **any** full-rank random embeddings, also dependent ones.

The earlier results, unchanged:

```lean
theorem not_nystromOptimalAt (𝕜 : Type) [RCLike 𝕜] (q k : ℕ) (h : q + alpha 𝕜 < k) :
    ¬ NystromOptimalAt.{0} 𝕜 (k + 1) k (k + 1) q        -- n = k+1, ℓ = k, r = k+1

theorem fails_for_every_q (𝕜 : Type) [RCLike 𝕜] (q : ℕ) :
    ∃ n l r : ℕ, q + alpha 𝕜 < l ∧ l ≤ r ∧ r ≤ n ∧ ¬ NystromOptimalAt.{0} 𝕜 n l r q

theorem partC : ¬ NystromOptimal.{0} ℝ ∧ ¬ NystromOptimal.{0} ℂ
theorem partC_pos : ¬ NystromOptimalPos.{0} ℝ ∧ ¬ NystromOptimalPos.{0} ℂ   -- q ≥ 1 only
```

`RCLike 𝕜` means ℝ or ℂ. `NystromOptimalAt 𝕜 n l r q` is part (c) for one choice of sizes: every full-rank random embedding, every measurable algorithm. `NystromOptimal` is (c) for all sizes with q + α < ℓ ≤ r ≤ n. `NystromOptimalPos` is the same with q ≥ 1, in case ℕ starts at 1. The definitions in [SketchReal/Defs.lean](SketchReal/Defs.lean) match the shared definitions of the earlier packages (ignoring namespaces and comments), so the results fit together.

The smallest real cases are (n, ℓ, r, q) = (3, 2, 3, 0), constant 1/3, and (4, 3, 4, 1), constant 2/3. The earlier Lean had only two complex examples, (2, 1, 2, 0) and (3, 2, 3, 1). Both are in the family `not_nystromOptimalAt`, so they are proved again here.

## How the proof relates to the written ones

**The family r = n = ℓ + 1** follows [proof-l-equals-n-minus-1.md](../proof-l-equals-n-minus-1.md), as before.

**The rest follows [proof.md](../proof.md)**, with the same methods and these changes. None of them comes from an error; no error was found in proof.md.

- *True cases of (c).* The same argument. Where the written proof conditions on the sketch, Lean averages over the unitary matrices that fix the sketched directions.
- *False cases of (c).* The same corrections: near the extreme inputs, a rank-one term when q ≥ 1 and a projection when q = 0. The embedding is Gaussian, not orthonormal; the conjecture allows any full-rank random embedding. The written proof finds the extreme inputs by a limit argument (Lemma 1 and the perturbation principle). Lean uses explicit bounds: a direct estimate for inputs away from the extreme ones, and a continuous cut-off in place of the event 𝓔.
- *Part (d).* The same method and gain as Theorem D1. Lean needs only ℓ < r, not r ≥ k. The written proof cites the source's Theorem 4.2(b) for the best generalised Nyström can do; Lean proves the comparison directly, by averaging over random rotations, for every pair of full-rank embeddings.

## Not proved in Lean

- **The dimension-free version of (d)** (Theorem D2 in proof.md): that the improvement can be bounded independently of d and n. The factor ρ here depends on the dimensions. The summary on the public page does not claim more than this, but proof.md does.
- The exact error formulas in Theorem D1 for every rotation-invariant Ω, as separate statements.
- Algorithms that are not measurable. The source does not mention measurability.
- How large the gap is when (c) fails, or what the best constant is. The written proof does not claim this either.
- That these statements are the ones the source means. That is a matter of reading it (the TeX of v2 was compared by the author of this Lean code, an AI, on 30 December 2026). The source states (d) as an informal belief; the theorem is one precise reading.

## Checks in the files

[SketchReal/Audit.lean](SketchReal/Audit.lean) restates the real case (3, 2, 3, 0) with the numbers written out, shows that admissible sizes and matrices exist, and proves that the error divided by is positive for every admissible matrix (`tailNuc_pos`), so no quotient is degenerate (the audit is for full-rank inputs).

For the exact list it writes the real statement out in full, without `NystromOptimalAt`, and gives concrete sizes on both sides: over ℝ, (n, ℓ, r, q) = (6, 2, 3, 0) and (5, 3, 3, 1) hold, (5, 2, 3, 0) and (100, 3, 4, 1) fail; over ℂ, (4, 1, 2, 0) holds and (3, 1, 2, 0) fails. For part (d) it applies the theorem to the real sizes (d, n, k, ℓ, r, q) = (4, 3, 4, 2, 3, 0).

## Run it

Lean 4.34.1 and a built Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`:

    RECHECK=1 MATHLIB_PACKAGES=<packages folder of that Mathlib> ./build.sh

**Results, 30 December 2026.** Log: [replay-log.txt](replay-log.txt).

| Check | Result |
|---|---|
| Clean build of all 31 modules | passed |
| Replay of all 31 modules in Lean's kernel (`leanchecker`) | passed |
| Axioms used by every theorem named in this file | only `propext`, `Classical.choice`, `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Independent comparison of the statement with the paper | not done yet for this package |

## Credit

`Defs`, `Gauss1`, `Gauss2` and `Meas` come from the `SKETCHC` package of Theo7c/open-maths-results. `Nuc`, `Tail`, `Nys`, `Err` and `Expect` generalise its files from complex 3 × 3 matrices to every size over ℝ and ℂ. `Mat`, `GaussM`, `Haar` and `Proj` come from its `SKETCH` package. Code Apache 2.0, text CC BY 4.0, as there. Conjecture: E. N. Epperly and R. J. Webber.
