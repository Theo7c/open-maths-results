# Removing the WIP mark

**This is an AI check. No person has checked these results, and it says nothing about whether they are new.**

A row in the [front-page table](../README.md) loses **WIP** only when:

1. the whole claim in the row is stated and proved in Lean, with no `sorry`, custom axiom, `native_decide` or hypothesis that assumes the result;
2. a model from a different family to the author's has checked the final formal statement against the cited source, with no repair outstanding;
3. the saved build record matches the current Lean files; and
4. nothing about correctness, or about what is being claimed, is left unresolved.

## Row 58, 30 December 2026

New Lean proof of the Section 4 failure added, so both claimed failures are in Lean. GPT 6.2 Sol (medium) read the journal text, rebuilt and replayed both libraries and passed them with wording fixes, since made and not re-read ([review](../problems/pinkus-matrix-interpolation/reviews/review-gpt-sol.md)). Lean files are unchanged since that review and were rebuilt once more for the [build record](../problems/pinkus-matrix-interpolation/lean/check.log). Checked statements: `pinkus_conjecture_false`, `pinkus_stp_conjecture_false`, `stp_fails_two_vectors`, `stp_fails_two_rows`. The wider written classifications are not fully in Lean and are not part of the row.

## Row 50, 30 December 2026

New Lean proof added. GPT 6.2 Sol (medium) read the source paper, rebuilt and replayed it and passed it with wording fixes, since made and not re-read ([review](../problems/delaunay-complexity-spread-higher-dimensions/reviews/review-gpt-sol.md)). Lean files are unchanged since that review and were rebuilt once more for the [build record](../problems/delaunay-complexity-spread-higher-dimensions/lean/check.log). Checked statements: `not_ericksonConjecture`, `every_dim`, `dim_four`, `dim_four_explicit`, `dim_four_dense`.

## Batch 1, 30 December 2026

Reviewer: GPT 6.2 Sol (OpenAI), reading the pages, the named Lean statements with their definitions, and the saved build logs, at repository commit `fd582fe`. It reported that all ten logs show successful builds and kernel replay, with file lists and hashes matching that commit, and only Lean's standard axioms. It did not rerun Lean. Source editions are those linked in the table.

| Row | Lean statement checked | Source check | Change made |
| --: | :-- | :-- | :-- |
| 7 | `theorem1` | Paper read directly | none |
| 16 | statements in [the Lean folder](../problems/puiseux-monoid-algebras-atomic/lean/README.md) | Both sources read directly | claim reworded |
| 17 | `equivalences` | Publisher's abstract; the detailed definition of property (B) relies on this repository's quotation | none |
| 18 | `theoremA_full` | Both sources read directly | limit reworded |
| 20 | both bounds in [the Lean folder](../problems/treewidth-strong-versus-cartesian-products/lean/README.md) | Both sources read directly | scope narrowed to finite, non-empty graphs |
| 22 | `main` | Author-hosted manuscript read directly; the range q>1 is our reading | none |
| 23 | `mainTheorem` | Source read directly | none |
| 25 | `gam_full` | Source read directly | none |
| 29 | `forestStatement` | Original question read directly; the 2025 successor relies on this repository's account | "For forests H" added |
| 31 | `full` | Source read directly | none |

## Batch 2, 30 December 2026

Same reviewer and method, at commit `994de2e`. It reported that the saved build hashes match every current Lean file for these rows and that the logs show successful builds, kernel replay and only standard axioms for the claimed results. It did not rerun Lean. It read every source below directly.

| Row | Lean statements checked | Change made |
| --: | :-- | :-- |
| 32 | `TFD4.conjecture3` | claim reworded |
| 33 | `MSM.msm_full` | claim reworded |
| 34 | `WIT32.exact` | none |
| 35 | `BERGQ16.question16`, `not_embeds_of_subsingleton` | none |
| 37 | `BIWB7.exists_biorderable_weaklyBranch_full`, `FGBIWB.exists_three_generators`, `FGBIWB.exists_fg_biorderable_weaklyBranch` | none |
| 38 | `CUBIT16.main`, `CUBIT16.question_1_9` | none |
| 39 | `RADO.rado_conjecture` | none |
| 40 | `MINCOMP.statement`, `MINCOMP.sourceQuestion` | none |
| 41 | `LPMEAN.main` | none |

Row 19 was held back here for lack of a saved build record. One was added the same day ([build record](../problems/salce-zanardo-idempotent-bezout/lean/check.log): compile and kernel replay passed, standard axioms only), and the mark was then removed. The statement checked was `salce_zanardo_false`, against the source read directly.

## Batch 3, 30 December 2026

Same reviewer and method, at commit `0ea9ec7`. It reported that all 92 Lean files matched their saved hashes and that all ten records show successful builds, kernel replay and only standard axioms. It did not rerun Lean. It read every source below directly.

| Row | Lean statements checked | Change made |
| --: | :-- | :-- |
| 42 | `BAND67.main`, `BAND67.not_axiomatizable_among_magmas` | "inclusive" added to the claim |
| 43 | `UNION2F.partA`, `UNION2F.partB`, `UNION2F.residuallyFinite` | disjointness stated in the claim |
| 44 | `LCPERF.mainTheorem`, `LCPERF.notPerfect` | none |
| 45 | `SHEST42.theoremA` | none |
| 46 | `SII11.theorem2` | none |
| 47 | `DPM.counterexample`, `DPM.not_erdos2` | prior-work note reworded |
| 51 | `BERG21.corollary21`, `BERG21.explicitCounterexample` | none |
| 52 | `UNIONSG.theorem1`, `UNIONSG.theorem5`, `UNIONSG.question51` | Question 5.3 removed from the source cell (written corollary only) |
| 59 | `TORNIL.main` | none |
| 60 | `ABSCEN.completely_realisable` | none |

## Batch 4, 30 December 2026

Same reviewer and method, at commit `8421de5`. It reported that every Lean file matched its recorded checksum and read every source below directly. It did not rerun Lean. Row 69 had no saved build record; one was added the same day ([build record](../problems/three-stage-euclidean-not-two-stage/lean/check.log): compile and kernel replay passed, standard axioms only), which was the only thing the reviewer asked for. Rows 9, 10 and 72 remain partial claims.

| Row | Lean statements checked | Change made |
| --: | :-- | :-- |
| 9 | `NoDiam.main`, `consequence_a`, `consequence_b`, `nonvacuity` | none |
| 10 | `dist_one_two_three`, `card_le_ncard_metricLines` | "at every size" made precise |
| 65 | `UTC.conjecture_2_16`, `UTC.dim_bound` | none |
| 66 | `H2ALG.main_A`, `H2ALG.main_B` | claim reworded |
| 67 | `UFDN.main`, `UFDN.quasiTwo` | claim reworded |
| 68 | `IDFD.mainTheorem` | claim reworded |
| 69 | `k_stage_answer` | build record added |
| 70 | `GQ65.main`, `GQ65.main_field` | claim reworded |
| 71 | `SYMB47A.fullStatement`, `SYMB47.theoremB`, `SYMB47.question46Fails` | claim reworded; counterexample record linked |
| 72 | `CSUBDIR.theoremB`, `CSUBDIR.question1No` | claim reworded |

## Row 28, 30 December 2026

New Lean proof of both stated bounds and of the disproof of the conjecture (arXiv v2), by a different construction from the written proof. GPT 6.2 Sol (medium) compared the definitions with the paper, rebuilt and replayed the modules and passed it with wording fixes, since made and not re-read ([review](../problems/nufft-kernel-aliasing-rate/reviews/review-gpt-sol.md)). The journal version was not checked.

## Row 26, 30 December 2026

The Lean proof now covers both statements under "What is claimed", including the Julia sets (`WidomJulia.claim`). GPT 6.2 Sol (medium) compared the statements with the claim and the survey, rebuilt and replayed all 41 modules and passed it with wording fixes, since made and not re-read ([review](../problems/jordan-curve-widom-factors-above-one/reviews/review-gpt-sol.md)). Some earlier papers remain unread; that concerns priority, not correctness.

## Row 76, 30 December 2026

GPT 6.2 Sol (medium) compared `SSEBand.band_statement` and its definitions with the claim and the catalogue question, rebuilt and replayed the modules and passed it with one wording fix, since made and not re-read ([review](../problems/similar-2x2-implies-sse/reviews/review-gpt-sol-lean-band.md)). The package was rebuilt after the fix (`lean-band/check.log`).

## Row 3, 30-31 December 2026

The Lean proof now covers the whole claim (`TCHSH.conjecture1`), including the step from the operator inequality to the conjecture. GPT 6.2 Sol (medium) compared the statements with the published paper, rebuilt and replayed the modules and passed it with wording fixes, since made and not re-read ([review](../problems/tilted-chsh-robust-self-testing/reviews/review-gpt-sol.md)). All 162 modules were compiled from scratch and replayed again before publication ([record](../problems/tilted-chsh-robust-self-testing/lean/check.log)).

## Row 58, 31 December 2026

The whole claim in the row is now in Lean: (a) and (b) (`SKETCH.partA`, `SKETCH.partB`) and the exact cases of (c) over both fields (`SketchReal.nystrom_iff`, `nystrom_false`). GPT 6.2 Sol (medium) compared the statements with the paper, rebuilt and replayed the new modules and passed them with wording fixes, since made and not re-read ([review](../problems/optimality-of-random-orthonormal-sketches/reviews/review-gpt-sol.md)). Both Lean packages for these were rebuilt and replayed before publication ([record](../problems/optimality-of-random-orthonormal-sketches/lean-c-d/check.log)). The dimension-free form of the extra generalised Nyström statement is a written proof only and is not in the row.

## Row 11, 31 December 2026

Lean now proves the disproof for the usual H¹ eigenvalue (`RobinDisc.conjecture_false_H1`, `theorem1_H1`, `theorem2_H1`). GPT 6.2 Sol (medium) compared the statements with both arXiv formulations, rebuilt and replayed the modules and passed them with wording fixes, since made and not re-read ([review](../problems/robin-disc-conjecture/reviews/review-gpt-sol.md)). All 18 modules were rebuilt and replayed again before publication ([record](../problems/robin-disc-conjecture/lean/check.log)). Theorem 3 and Corollary 4 are written proofs and are not part of the row.

## Row 56, 31 December 2026

Lean now covers every global Dedekind domain, including function fields (`DENSQ2.main_b`, `main_b_ff`). GPT 6.2 Sol (medium) compared the statements with arXiv version 6, rebuilt and replayed the modules and passed them with wording fixes, since made and not re-read ([review](../problems/openly-eulerian-sets-density-zero/reviews/review-gpt-sol.md)). All 19 modules were rebuilt and replayed again before publication ([record](../problems/openly-eulerian-sets-density-zero/lean/check.log)).

## Row 27, 31 December 2026

Lean now proves the claim, including both published versions of the conjecture (`WidomTree.shabat`, `widom_segment`, `widom_preim`). GPT 6.2 Sol (medium) compared the statements with both versions of the source, rebuilt and replayed the modules and passed them with wording fixes, since made and not re-read ([review](../problems/widom-factors-shabat-preimages/reviews/review-gpt-sol.md)). All 14 modules were rebuilt and replayed again before publication ([record](../problems/widom-factors-shabat-preimages/lean/check.log)). An unread 2026 chapter concerns priority, not correctness.

## Row 64, 31 December 2026

The row claims only the average-degree half, and all of it is now proved in Lean (`CIS.connected_inseparable_of_average_degree`, with the edge bound and sharpness). GPT 6.2 Sol (medium) compared the statements with the sources, rebuilt and replayed the modules and passed them with wording fixes, since made and not re-read ([review](../problems/connected-inseparable-sets-average-degree/reviews/review-gpt-sol.md)). All six modules were rebuilt and replayed again before publication ([record](../problems/connected-inseparable-sets-average-degree/lean/check.log)). The row stays "Partial claim": the minimum-degree question is open in general.

## Row 57, 31 December 2026

Lean now proves the negative answers, the criteria (Theorems A, B, C and Corollary B1), the stated answers for E1 to E6 in explicit ring models and the low-dimensional cases. GPT 6.2 Sol (medium) compared the statements with the source, rebuilt and replayed the modules and passed them with fixes, since made and not re-read ([review](../problems/trace-canonical-module-annihilator-ext/reviews/review-gpt-sol.md)). All 38 modules were rebuilt and replayed again before publication ([record](../problems/trace-canonical-module-annihilator-ext/lean/check.log)). The identification of the models with the named rings is written, not Lean; the row's claim is about the existence of the counterexamples, which the models themselves give.

## Row 21, 31 December 2026

The row claims the order of magnitude. Lean proves 0.0126 n ≤ bdim(B_n) ≤ n and Θ(n). The sharper bound ⌈5n/6⌉ is the source paper's and is marked cited; the claim does not depend on it. GPT 6.2 Sol (medium) compared the statements with the source, rebuilt and replayed the modules and passed them with fixes, since made and not re-read ([review](../problems/boolean-dimension-boolean-lattice/reviews/review-gpt-sol.md)). All modules were rebuilt and replayed again before publication ([record](../problems/boolean-dimension-boolean-lattice/lean/check.log)).

## Row 6, 31 December 2026

Lean proves the upper bound, the uniform-traffic lower bound and the three exponents for optimal policies (`SwitchQ.switch_queue_scaling`). GPT 6.2 Sol (medium) compared the definitions and statements with the journal text, rebuilt and replayed the modules and passed them with wording fixes, since made and not re-read ([review](../problems/switch-queue-scaling/reviews/review-gpt-sol.md)). All 20 modules were rebuilt and replayed again before publication ([record](../problems/switch-queue-scaling/lean/check.log)). The MaxWeight conjecture is outside the claim.

## Row 12, 31 December 2026

The row claims only that both conjectures fail as worded in arXiv v2. Lean proves this (`Neumann.not_conjecture1`, `Neumann.not_conjecture2H`, standard three axioms). GPT 6.2 Sol (medium) compared the statements with arXiv v2, rebuilt and replayed the modules and passed them with wording fixes, since made and not re-read ([review](../problems/constant-neumann-data-2211-15110/reviews/review-gpt-sol.md)). All 31 modules were rebuilt and replayed again before publication ([record](../problems/constant-neumann-data-2211-15110/lean/check.log)). The note's Theorems 1 to 4 stay on paper and are not claimed in the row. The printed journal wording is unchecked.

## Row 15, 31 December 2026 (stays work in progress)

The row claims every finite number of planes through a common line. Lean proves exactly three planes (`ThreePlanes.hull_three_planes`, standard three axioms). GPT 6.2 Sol (medium) compared the statements with the source question, rebuilt and replayed the modules and passed them with wording fixes, since made and not re-read ([review](../problems/directional-hulls-planes-through-a-line/reviews/review-gpt-sol.md)). All 13 modules were rebuilt and replayed again before publication ([record](../problems/directional-hulls-planes-through-a-line/lean/check.log)). Because the general case is not in Lean, the row is not cleared.
