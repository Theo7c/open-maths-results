# LEAN-CCEXT report (30 Dec 2026)

**Result: complete.** The CC-EXT theorem is proved in Lean 4 with the exact exponent in PROOF.md, for arbitrary positive real distances. No hypothesis was added and the statement was not weakened. Written by one AI worker (Claude Opus 5.6). AI release review by a different model family (GPT Sol, gpt-6.2-sol): PASS WITH FIXES, documentation only ([../reviews/release-review.md](../reviews/release-review.md)). No human peer review. No novelty claimed.

## Theorems
| Lean name | Content |
|---|---|
| `CCExt.main : MainStatement` | For every k ≥ 1 there is n₀ such that every metric space on a finite type with n ≥ n₀ points and at most k distinct non-zero distances has at least n^(1 + 1/(20·9^k)) distinct lines |
| `CCExt.exists_gamma` | The same in the form of STATEMENT.md: some γ > 0 and n₀ exist for each k |
| `CCExt.chen_chvatal_large` | STATEMENT.md's consequence: a universal line, or at least n lines, for all n ≥ n₀ |
| `CCExt.nonvacuous` | For every k ≥ 1 and n > k there is an n-point space with exactly k distances, so the hypotheses can be met at every large size |

## Statement correspondence ([Statement.lean](CCExt/Statement.lean))
| STATEMENT.md | Lean |
|---|---|
| metric space on n points | `[MetricSpace V] [Fintype V]`, n = `Fintype.card V` |
| line(uv) | `line u v`: the set of x with x = u, x = v, or one of the three triangle equalities for u, v, x |
| distinct lines | `lines V`: set of point sets `line a b` with a ≠ b, counted by `Set.ncard` (V is finite, so this is the true count) |
| at most k non-zero distances | `(distances V).ncard ≤ k`; the set is finite, so `ncard` is the true count |
| n^(1+γ_k) | real power, `gamma k = 1/(20*9^k)` |

- n₀ depends only on k (and formally on the type universe). It is not computed.
- [Audit.lean](CCExt/Audit.lean) checks the statement with every project definition written out, using `CCExt.main`, so it can be read without the other files.
- **formal-conjectures:** at commit e6db13a I searched file names and used GitHub code search for "Chvátal" and "Chen Chvátal metric line universal". I found no Chen–Chvátal statement on lines in metric spaces, so there was nothing to compare with. `Paper/Chvatal.lean` there is a different conjecture (intersecting families). A search can miss a differently worded entry.

## Map to PROOF.md
| PROOF.md | Lean |
|---|---|
| Lemma 1 | `lemma1`, `Family.trichotomy` |
| Lemma 2 (i)–(iv) | `red_not_between`, `purple_between`, `no_green`, `uniform` |
| Lemma 3, 2a purple | `purple_A`, `purple_B_core`, `purple_B`, `purple_private` |
| Lemma 3, 2b red | `neg_eq`, `four`, `red_A`, `red_B_core`, `red_B`, `red_private` |
| Lemma 3, count | `private_of_AB`, `count_of_private`, `lemma3` |
| Corollaries 4, 5 | `cor4`, `exists_cover`, `cor5` |
| Lemma 6 | `large_classes`, `lemma6` |
| Section 4 | `stop`, `sphere`, `asymp`, `descent`, `main` |

**Differences from the written proof** (same route, no gap found in it):
- Lines are always lines of the whole space, so the "Subspaces" step is not needed.
- Pairs are ordered. In Lemma 6, large classes are counted directly instead of through "rich" lines. Constants differ (for example 4·10⁶ in `stop`); they only affect n₀.
- The k = 1 case is not treated separately. The descent is an induction on the number of smaller distances.

## Checks
All COMPUTED on this computer, 30 Dec 2026, Lean 4.34.1. Log: [release-replay.txt](../reviews/release-replay.txt).
- **Clean build** from an empty build folder: all 8 modules compile, no errors, about 70 seconds. Deprecation and linter warnings only.
- **Axioms:** `main`, `exists_gamma`, `chen_chvatal_large` and `nonvacuous` each use exactly `propext`, `Classical.choice`, `Quot.sound`.
- **Kernel recheck:** Lean's `leanchecker` replayed all 8 modules without error. A first attempt in one process was stopped by the 3 GB memory cap (exit 137), so it was run one module at a time on the same compiled files.
- **Source scan:** no `sorry`, `native_decide`, added axiom, `unsafe` or `implemented_by`.

## How to replay
Lean 4.34.1 and a built Mathlib at commit d13f23b723b8a846827a245b89c10fc7d3f11612:

    MATHLIB_PACKAGES=/path/to/packages RECHECK=1 ./build.sh

Mathlib's compiled files are trusted as found; only this project's modules are rechecked.
