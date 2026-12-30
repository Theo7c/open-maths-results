# LEAN-NODIAM report (30 Dec 2026)

**Result: complete.** The theorem is proved in Lean 4 with the exact constants of STATEMENT.md in the folder above, together with consequences (a) and (b). No hypothesis was added and the statement was not weakened. No gap was found in the steps followed; steps 4 and 5 were proved by a different count (see "Differences"), so their written form was not itself checked. Written by one AI worker (Claude Opus 5.6). AI reviews only; no human peer review. No novelty claimed.

## Theorems ([Main.lean](NoDiam/Main.lean))
| Lean name | Content |
|---|---|
| `NoDiam.main : MainStatement` | For k ≥ 1, a metric space on n ≥ 2k·3^k points with at most k distinct non-zero distances and μ lines has max(μ, k²) ≥ n^(12/11) / (67 k^(2/11) 3^(12k/11)) |
| `NoDiam.consequence_a : ConsequenceA` | For each k ≥ 1 there is n₀ such that n ≥ n₀ gives μ ≥ c_k n^(12/11), with c_k = 1/(67 k^(2/11) 3^(12k/11)) > 0 |
| `NoDiam.consequence_b : ConsequenceB` | n ≥ 67^11 k² 3^(12k) gives μ > n |
| `NoDiam.nonvacuity : NonVacuity` | For every k ≥ 1 there are spaces with exactly k distances and arbitrarily many points (at least 2k·3^k), so the hypotheses can be met |

## Statement correspondence ([Statement.lean](NoDiam/Statement.lean))
| STATEMENT.md | Lean |
|---|---|
| metric space on n points | `[MetricSpace V] [Fintype V]`, n = `Fintype.card V` |
| line(uv) | `CCExt.line u v`: x = u, x = v, or equality in one of the three triangle inequalities for u, v, x |
| μ, the number of lines | `(CCExt.lines V).ncard`: distinct point sets `line a b` with a ≠ b (V is finite, so this is the true count) |
| at most k non-zero distances | `(CCExt.distances V).ncard ≤ k`; the set is finite, so `ncard` is the true count |
| the powers 12/11, 2/11, 12k/11 | real powers of real numbers |

- The definitions are those of CC-EXT; [CCExt/](CCExt) holds unchanged copies of five modules of the earlier bounded-distance proof. `CCExt.MainStatement` and γ_k in the copied `CCExt/Statement.lean` belong to that older theorem and are not used here.
- [Audit.lean](NoDiam/Audit.lean) restates the main theorem, (a) and (b) with every project definition written out, and prints the axioms.
- In (a), n₀ depends only on k. The proof uses max(2k·3^k, ⌈k²/c_k⌉ + 1).

## Map to PROOF.md
| PROOF.md | Lean |
|---|---|
| Lemma 3 of CC-EXT | `CCExt.lemma3` (proved in Lean, not assumed) |
| (1) | `matchBound` |
| Step 1 | `h`, `sphere`, `descent` |
| Step 2 | `far_sum` |
| Step 3 | `large_card` |
| Steps 4 and 5 | `cls_meet`, `uni_upper`, `uni_lower`, `count` |
| (2) and the reductions | `core` |
| Roots, theorem, consequences | `key_bound`, `main`, `consequence_a`, `consequence_b` |

**Differences from the written proof**
- Lines are always lines of the whole space, and pairs are ordered.
- **Steps 4 and 5 are done differently.** Classes are not cut into pieces and no set Z of bad points is removed. Each triple (b, c, c') gets weight 1/(|class| − 1), and the estimate is averaged over all keys (b, K) with Cauchy–Schwarz. The key claim (every point of the union is far from c or c') is the same. So this checks the theorem, not the written steps 4 and 5 line by line.
- The averaging loses less, so the same argument would give a constant smaller than 67. The stated constant was kept.

## Not checked
- Only consequences (a) and (b) are formalised.
- Mathlib's own compiled files were trusted as found; only this project's modules were rechecked.
- Novelty and prior work are outside this task.

## Checks
All COMPUTED on one computer, 30 Dec 2026, Lean 4.34.1. Log: [records/replay.txt](records/replay.txt).
- **Clean build** from an empty build folder: all 10 modules compile without errors, about 70 seconds. Linter and deprecation warnings only.
- **Axioms:** `main`, `consequence_a`, `consequence_b` and `nonvacuity` each use exactly `propext`, `Classical.choice`, `Quot.sound`.
- **Kernel recheck:** `leanchecker` replayed all 10 modules, one module per process, without error.
- **Source scan:** no `sorry`, `admit`, `native_decide`, added axiom, `unsafe` or `implemented_by`.
- The five copied `CCExt` files are byte-identical to the earlier bounded-distance proof.

## How to replay
Needs Lean 4.34.1 and a built Mathlib at commit d13f23b723. [build.sh](build.sh) stops if `MATHLIB_PACKAGES` is not set.

    rm -rf .lake/build
    MATHLIB_PACKAGES=<packages folder of the built Mathlib> RECHECK=1 ./build.sh

Mathlib was used read-only and not rebuilt. Checksums: [SHA256SUMS](../SHA256SUMS) (from the folder above: `sha256sum -c SHA256SUMS`).

