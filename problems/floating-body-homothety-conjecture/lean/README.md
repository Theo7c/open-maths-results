# Lean verification: floating-body homothety, centrally symmetric plane

**Partial result.** The registry problem `floating-body-homothety-conjecture` asks for every dimension. This proves dimension 2 only.

## Statement

```lean
theorem B303 : ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∃ c : EuclideanSpace ℝ (Fin 2), ∀ y ∈ K, (2 : ℝ) • c - y ∈ K) →
    (∃ t : ENNReal, 0 < t ∧ t < volume K / 2 ∧
      ∃ lam : ℝ, 0 < lam ∧ ∃ x : EuclideanSpace ℝ (Fin 2),
        floatingBody K t = (fun y => x + lam • y) '' K) →
    ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      K = f '' Metric.closedBall 0 1
```

In words: if a centrally symmetric convex body in the plane is a translated and scaled copy of one of its own convex floating bodies, then it is an ellipse. Central symmetry is a hypothesis, as in the registry. No smoothness or mirror symmetry is assumed. `Verify.lean` also makes Lean confirm that the registry's theorem is the family `forall n, RegistryAt n`, and that `B303` proves `RegistryAt 2`.

## Relation to the paper note

The Lean proof follows the [paper argument](../proof.md) in outline (midpoints of chords, no corners, a quadratic form constant on the boundary) but by a route without derivatives. So it confirms the theorem, not every line of the manuscript.

## AI assistance

Statement and plan: Claude Opus 5.6. Route check on paper: GPT 6.2 Sol. Lean proofs: Claude Sonnet 5.6, with one repair by Claude Opus 5.6. Edi, an OpenAI assistant, separately compared the statement file with the registry byte for byte and the claims here with the Lean statements. That is a check of statement and scope, not a review of the proof. Lean's kernel checks the proofs. No human mathematician has checked this. **No novelty or priority is claimed.**

## Match with the registry

- `OMAStatements/S_floating_body_homothety_conjecture.lean` is the [registry's statement file](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/floating-body-homothety-conjecture.lean), byte for byte, as of commit `3013c014e8c3` (26 December 2026). Statement contributed by @cenyejinxi, Apache-2.0.
- The definitions are imported from that file, not copied. The registry's own theorem there is a `sorry` placeholder. The proof does not use it; the axiom lists show this.

## Check it

From this folder, with elan installed and enough disk for Mathlib:

    lake exe cache get
    lake build
    lake env lean Verify.lean

**Result, 26 December 2026:** Lean v4.33.1 with the Mathlib revision pinned in the lockfile. `lake build` completed 8,708 jobs, reusing pinned Mathlib artifacts and freshly building the local files; `Verify.lean` then passed. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, not `sorryAx`. See the [build log](build.log). Peak memory was about 7.1 GB.

| File | SHA-256 |
|---|---|
| `B303Plane.lean` | `bbf16fd6f8d2e068c76c9734335898e504f287344737fba5be3c681954fac9c6` |
| `OMAStatements/S_floating_body_homothety_conjecture.lean` | `49773a0a016e6ee13d091442104c83ae2921670e36ea53f41aabcf59ff57918b` |
| `Verify.lean` | `117d44fbff42a1dd9d4e2d40730c1109a4c7d44743c6fbc005fa78763e1b31c7` |
| `lake-manifest.json` | `e373739e2824e488aeb01f2f0d8bc7f96ab7d92f9609f5e94ea7fc4fa296a6b8` |
| `lakefile.toml` | `66c11c1bd7eb784b73256baef2b0e333fdedfb1ebacf1f5591d4aebb069dbdbf` |
| `lean-toolchain` | `3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71` |

AI-assisted code here is under Apache-2.0; see [licence](../../../LICENSE.md) and [notice](../../../NOTICE.md).
