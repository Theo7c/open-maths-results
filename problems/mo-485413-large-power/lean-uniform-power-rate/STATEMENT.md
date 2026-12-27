# The theorem

```lean
theorem B301.uniform_power_rate : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
    law d {v | ∃ s : ℕ, 2 ≤ s ∧ (matA v ^ s).trace < ∑ i, ∑ j, (matA v ^ s) i j ^ 2}
      ≤ ENNReal.ofReal (C / d)
```

There are no other hypotheses. `src/Verify.lean` restates this in full and proves it from the package's theorem.

**In words.** Let v₁,…,v_d be independent uniform unit vectors in ℝ^d and A = (I − v_d v_dᵀ)⋯(I − v₁v₁ᵀ). There is one constant C such that for every dimension d ≥ 1, with probability at least 1 − C/d, the same sample satisfies tr A^s ≥ ‖A^s‖\_F² for **every** integer s ≥ 2.

**The definitions** are the registry's, unchanged, in `src/OMAStatements/S_mo_485413_large_power.lean`:

| Name | Meaning |
|---|---|
| `UnitSphere d` | unit sphere of `EuclideanSpace ℝ (Fin d)` |
| `law d` | product of `d` copies of the normalised surface measure |
| `matA v` | the product of the projections I − v_i v_iᵀ, last vector leftmost |
| `failProb d s` | probability of tr A^s < ‖A^s‖\_F² for one `s` (used in the corollaries only) |

**Corollaries in the same file.** `B301.failProb_le`: the same C bounds `failProb d s` for each s ≥ 2. `B301.registry_main`: the registry's iterated limit is 0. That was already proved in the registry by other authors, and we claim no credit for it.

## What it does not say

- **Upper bound only.** No lower bound is proved in this package. That the order 1/d cannot be improved follows on paper from the separate [`lean-sharp-rate`](https://github.com/Theo7c/open-maths-results/tree/main/problems/mo-485413-large-power/lean-sharp-rate) package, which uses an older Lean (v4.33.1) and Mathlib. The two have not been combined in one Lean development, so "exact order 1/d for all powers at once" is **not** a single Lean theorem.
- **C is not explicit, and it is enormous.** The C built in the proof is larger than 6·10⁴⁷, and part of it comes from thresholds with no stated value. A probability is at most 1, so the bound is empty for every d ≤ C, that is, in any dimension that could occur in practice. Only the order 1/d carries information.
- Nothing is said about s = 1.
