# Provenance and verification status

First written 25 December 2026; updated 28 December 2026.

## How the notes were made

Most arguments and text were produced by Claude, an AI model made by Anthropic, under the research coordination of Theo7c. There are exceptions, such as the simultaneous power rate proof and the cubic example, both by GPT-6.3 Astra; each entry below or its problem provenance says who did what. Reviewers included models from other families, such as Gemini and GPT. AI review is not human peer review.

## Random projection products

| Check | By | Result | Limit |
|---|---|---|---|
| Original proof | Gemini | passed, no gap | - |
| Passages added in the full manuscript | Gemini | passed, no required repair | - |
| Wording, citation and related-work edits made afterwards | Claude, then Gemini 4 Neon independent release-diff review | PASS; theorem assumptions and arguments unchanged | targeted diff review, not a new end-to-end proof |
| Numerical spot-checks of some identities | Claude | consistent | not a proof |
| Literature search | Claude | no earlier proof found | many neighbouring papers read only in part; Muirhead's book not opened |

**Lean update (26 December 2026):** a complete proof of the exact iterated-limsup registry statement was accepted by Lean; a clean standalone build by the same AI workflow reproduced it with 8,708 jobs and only the three standard axioms. See the [verification package](problems/mo-485413-large-power/lean/README.md). The exponent 1/4 rate in the original limit note is not formally verified; the separate explicit-rate package verifies the 1/2 and 1/3 bounds. The first public copy differs from the last private draft only in its status line. Its complete published proof bytes were independently rechecked on 25 December 2026; the proof is unchanged here.

**Rate note (26 December 2026):** the separate [rate note](problems/mo-485413-large-power/rate.md) was written by Claude and independently reviewed by Gemini 4 Neon, which required five intermediate constants to be rounded up; that was done. Its bounds C2 and C3 were afterwards [verified in Lean](problems/mo-485413-large-power/lean-rate/README.md). Details are in its [provenance page](problems/mo-485413-large-power/RATE-PROVENANCE.md).

**Sharp rate note (26 December 2026):** the separate [sharp rate note](problems/mo-485413-large-power/sharp-rate.md) was written by Claude and independently reviewed by Gemini 4 Neon, which required no repair. Its Theorem 1 and Corollary were afterwards [verified in Lean](problems/mo-485413-large-power/lean-sharp-rate/README.md). Details are in its [provenance page](problems/mo-485413-large-power/SHARP-RATE-PROVENANCE.md).

**Uniform-in-the-power note (26 December 2026):** the separate [note](problems/mo-485413-large-power/uniform-power.md) was written by Claude and independently reviewed by Gemini 4 Neon, which found no mathematical defect. It is not verified in Lean. Details are in its [provenance page](problems/mo-485413-large-power/UNIFORM-POWER-PROVENANCE.md).

**Simultaneous power rate note (27 December 2026):** GPT-6.3 Astra (medium) wrote the proof in the separate [note](problems/mo-485413-large-power/uniform-power-rate.md). Claude Opus 5.6 (medium) reviewed the mathematics. GPT-6.3 Astra (medium) audited the inputs and prior work. Claude Opus 5.6 (low) expanded the public text, which GPT-6.3 Astra (medium) reviewed and clarified. No human review. The upper bound was afterwards [verified in Lean](problems/mo-485413-large-power/lean-uniform-power-rate/README.md) by proofs written by Claude, with a source audit by GPT-6.3 Astra (medium). See the [review details and limits](problems/mo-485413-large-power/UNIFORM-POWER-RATE-PROVENANCE.md).

## Ritz-value sine bound, k = 3

| Check | By | Result | Limit |
|---|---|---|---|
| Whole source argument | Gemini | no mathematical gap; five wording clarifications | - |
| This write-up: added clarifications, connecting text, citations | Claude, then Gemini 4 Neon independent release-diff review | PASS; no mathematical errors or missing caveats | targeted review of first release, not another full proof review |
| Search for earlier work | Claude | no public proof or refutation of k = 3 found | Zhu 2012 Chapters 6–7 read in part; remaining chapters keyword-searched, several citing works not read |

The first public copy differs from the last private draft only in its status and author lines, one sentence about the then-unread dissertation, and three phrases in section 4. Its complete released mathematical argument passed an independent Gemini 4 Neon diff review. The preceding revision updated only the Zhu thesis literature paragraph and bibliography; the proof section was unchanged in that revision.

**Correction (25 December 2026):** GPT 6.3 Astra independently reviewed the k=3 argument and found a false supporting assertion about domination of the positive spectral part in section 3.1. The theorem and later argument stand with the replacement dimension argument: the difference is nonpositive on the kernel of its positive-semidefinite summand, whose codimension is at most m. The authoring master separately checked this repair. This correction was a paper review, not human or Lean verification.

**Lean update (26 December 2026):** the exact k = 3 specialization, for all ambient dimensions and all m <= 3, was accepted by Lean. A clean standalone build by the same AI workflow reproduced it with 8,707 jobs and only the three standard axioms; the original registry definitions were matched by reflexivity. See the [verification package](problems/g-knyazev-argentati-sine/lean/README.md). The unrestricted conjecture is still open.

**One-sign-change note (26 December 2026):** the separate [note](problems/g-knyazev-argentati-sine/one-sign-change.md) for every k was written by Claude. Gemini reviewed an earlier version, and Edi, an OpenAI assistant, reviewed the full manuscript; neither found a gap in its main theorem. Its full-sum case (m = k) was afterwards [verified in Lean](problems/g-knyazev-argentati-sine/lean-one-sign-change/README.md), and so was its corollary for m = 1 and m = 2, [by a different argument](problems/g-knyazev-argentati-sine/lean-top-two/README.md); the rest is not Lean-verified. It does not prove the conjecture. Details are in its [provenance page](problems/g-knyazev-argentati-sine/ONE-SIGN-CHANGE-PROVENANCE.md).

**Three-changes note (26 December 2026):** the separate [note](problems/g-knyazev-argentati-sine/three-changes.md) was written by Claude and independently reviewed by Gemini 4 Neon, first as a proof note and then as the released text; no repair was required. The bound it gives for m <= 3 was afterwards verified in Lean, first [for k <= 4](problems/g-knyazev-argentati-sine/lean-three-changes-k4/README.md) and then [for every k](problems/g-knyazev-argentati-sine/lean-three-changes/README.md). It does not prove the conjecture. Details are in its [provenance page](problems/g-knyazev-argentati-sine/THREE-CHANGES-PROVENANCE.md).

## Directed 4-cycles, part size 8

See the [problem-specific provenance](problems/brualdi-shen-directed-four-cycle-decomposition/PROVENANCE.md) for the separate Gemini and GPT reviews, certificate checks, independent verifier and exact reproduction runs. The 2002 originating paper was read in full; further sources were searched as documented in the [prior-art note](problems/brualdi-shen-directed-four-cycle-decomposition/PRIOR-ART.md). The partial size-8 theorem is now formally verified in Lean (26 December 2026); see the standalone package and exact build log.

## Floating-body homothety, centrally symmetric plane

The original Claude proof, a Gemini review and separate Lemma 2 check, and a full independent GPT 6.3 Astra manuscript review are documented in the [problem provenance](problems/floating-body-homothety-conjecture/PROVENANCE.md). Meyer–Reisner (1991) was checked from the full indexed article text. The final non-proof endpoint remark was corrected before release; no proof steps changed. The theorem was afterwards [verified in Lean](problems/floating-body-homothety-conjecture/lean/README.md). This is a partial result, not human-peer-reviewed and not established as novel.

**Three-dimensional range note (26 December 2026):** the separate [note](problems/floating-body-homothety-conjecture/three-dimensional-range.md) was written by Claude and independently reviewed by Gemini 4 Neon, which found it correct after four small program repairs. They were made and all 27 blocks run again. GPT 6.3 Astra independently reviewed the added volume range and found it correct. It is not verified in Lean. Details are in the [problem provenance](problems/floating-body-homothety-conjecture/PROVENANCE.md#three-dimensional-range-note).

**Three-dimensional wider range note (26 December 2026):** the separate [note](problems/floating-body-homothety-conjecture/three-dimensional-wider-range.md) was written by Claude and independently reviewed by GPT 6.3 Astra, which found it correct after a small repair of one rounding case. The repair was made and every check run again. It is not verified in Lean. Details are in the [problem provenance](problems/floating-body-homothety-conjecture/PROVENANCE.md#three-dimensional-wider-range-note).

## Strong shift equivalence: one trace-4 pair

See the [problem provenance](problems/similar-2x2-implies-sse/PROVENANCE.md) for the Claude certificate, independent exact replay by Edi, Gemini review and prior-art limitations. The certificate is not Lean-verified and no novelty or priority is claimed.

## Strong shift equivalence, band 3t < -det <= 4t

The working notes behind this band result were written by Claude. GPT 6.2 Sol (OpenAI) reviewed them independently (HOLDS WITH FIX, with four supplied fixes), and Claude folded the fixes into one text. A second independent GPT 6.2 Sol review of that text returned READY AFTER LISTED FIXES; its replacement texts were applied verbatim and not re-reviewed. The census for traces up to 21 is an exact machine check. Standalone check scripts are included, written after the reviews and not reviewed; ten census values rest on the cited Jeandel theorem. The theorem was [verified in Lean](problems/similar-2x2-implies-sse/lean-band/README.md) on 28 December 2026 by Claude Opus 5.6, with no cited input assumed; GPT 6.2 Sol [reviewed the Lean statement and proof](problems/similar-2x2-implies-sse/reviews/review-gpt-sol-lean-band.md) on 30 December. It is not human-peer-reviewed and not established as novel. Details are in the [problem provenance](problems/similar-2x2-implies-sse/BAND-3T-4T-PROVENANCE.md) and the bounded [prior-art note](problems/similar-2x2-implies-sse/BAND-3T-4T-PRIOR-ART.md).

## Discrete Lane–Emden equation, two solutions

The proof was written by Claude as one section of a longer working manuscript. GPT 6.2 Sol (OpenAI) reviewed it twice: the first review found a false step, which was repaired; the second passed the repairs with one added restriction. Gemini 4 Neon (Google) then reviewed the standalone text and found no mathematical gap; its four exposition and citation fixes were applied and not re-reviewed. It is not Lean-verified, not human-peer-reviewed and not established as novel. Details are in the [problem provenance](problems/discrete-lane-emden-critical-exponent-zd/PROVENANCE.md) and the bounded [prior-art note](problems/discrete-lane-emden-critical-exponent-zd/PRIOR-ART.md).

## Directed 4-cycles, part size 10

AI-written, reviewed by AI only. The [note](problems/brualdi-shen-directed-four-cycle-decomposition/ten-rows.md) is computer-assisted. Its [Lean package](problems/brualdi-shen-directed-four-cycle-decomposition/ten-rows/lean-d8/README.md) uses `native_decide`, so it trusts Lean's compiler as well as its kernel.

## Floating bodies in dimension 3: one step in Lean

The [two-cap package](problems/floating-body-homothety-conjecture/lean-twocap/README.md) checks one step under stated hypotheses, also with `native_decide`. It is not a verified theorem about floating bodies. See its [provenance](problems/floating-body-homothety-conjecture/lean-twocap/PROVENANCE.md).

## Caputo potential from one spectrum, order 9/5

Written by Claude Opus 5.6, with Claude Sonnet 5.6 as co-author. Reviewed by OpenAI GPT and Google Gemini models, and by Claude Opus 5.6, whose review is not independent. The 19 statements are checked in Lean with the three standard axioms. Claude Opus 5.6 tidied the Lean proof on 28 December 2026, and OpenAI GPT Astra reviewed the changes; the pull request still has the first version. AIM has not reviewed it. Details are in [VERIFICATION.md](problems/caputo-one-spectrum-order-nine-fifths/VERIFICATION.md) and in [the pull request to AIM](https://github.com/MColbrook/AIM/pull/322).

## Mojallal Question 6.3: zero-forcing forts

The explicit 43-vertex counterexample was found and written by Claude Opus 5.6, with packaging by Sonnet 5.6. GPT independently checked the certificate and the Lean statement against the original source; GPT and Gemini checked the release wording and credit. The [core Lean proof](problems/mojallal-2026-q63-zero-forcing-forts/lean/ZF63Main.lean) uses only the three standard axioms, no native compiler trust. See [provenance and limits](problems/mojallal-2026-q63-zero-forcing-forts/PROVENANCE.md) and the package README for the bounded prior-art search and attribution. No human verification or novelty claim.

## Robin eigenvalue and the disc; constant Neumann data

Both notes were written by Claude Opus 5.6 and reviewed by Gemini and GPT 6.3 Astra models. Passages changed after the GPT review were rechecked only by Claude Sonnet 5.6, the same family as the author. For the Robin note, section 1.1 and Theorems 1 and 2 are [checked in Lean](problems/robin-disc-conjecture/lean/REPORT.md) for the H¹ eigenvalue (30 December, reviewed by GPT 6.2 Sol); Theorem 3 and Corollary 4 are not. For the Neumann note, [Lean](problems/constant-neumann-data-2211-15110/lean/REPORT.md) proves both literal disproofs (31 December, statements compared by GPT 6.2 Sol); Theorems 1 to 4 are not in Lean. No human verification or novelty claim. See the [Robin provenance](problems/robin-disc-conjecture/PROVENANCE.md) and the [Neumann provenance](problems/constant-neumann-data-2211-15110/PROVENANCE.md).

## Work in progress: biorderable weakly branch group

Written by Claude models. Reviewed by GPT 6.3 Astra, GPT 6.2 Sol, Kimi K3.1 Pro and GLM-5.4. The existence theorem, and that the group is neither finitely generated nor branch, are [proved in Lean](problems/biorderable-weakly-branch-group/lean/README.md), and Gemini Helium compared the formal statements with the paper. No human verification or novelty claim. See its [provenance](problems/biorderable-weakly-branch-group/PROVENANCE.md).

The [finitely generated example](problems/finitely-generated-biorderable-weakly-branch-group/README.md) was written by Claude Opus 5.6 and reviewed by Claude Opus 5.6 (same model, not independent) and Gemini Helium. It is [proved in Lean](problems/finitely-generated-biorderable-weakly-branch-group/lean/README.md), and Gemini Helium compared the formal statement with the written one. No human verification or novelty claim. See its [provenance](problems/finitely-generated-biorderable-weakly-branch-group/PROVENANCE.md).

## Work in progress: four notes of 28 December 2026

No human verification or novelty claim for any of them. All four are proved in Lean, by Claude: the [cubic](problems/newly-reducible-cubic-three-factors/lean/README.md), [stable norms](problems/goldberg-stable-norms-real-matrices/lean/README.md), [graph colouring](problems/pt-diamond-free-additive-chromatic-bound/lean/README.md) and [witness families](problems/uniform-witness-families-boundary-case/lean/README.md). Gemini Helium compared the formal statements with the written ones.

| Note | Written by | Reviewed by |
|---|---|---|
| [Cubic with a three-factor second iterate](problems/newly-reducible-cubic-three-factors/PROVENANCE.md) | GPT 6.3 Astra (example), Claude (proof) | Gemini 4 Neon, Kimi K3.1 Pro |
| [Stable norms on real matrices](problems/goldberg-stable-norms-real-matrices/PROVENANCE.md) | Claude | GPT 6.2 Sol, Gemini Helium, Kimi K3.1 Pro |
| [Colouring graphs with no long path or diamond](problems/pt-diamond-free-additive-chromatic-bound/PROVENANCE.md) | Claude | GPT 6.3 Astra, Kimi K3.1 Pro |
| [Uniform witness families, d = 2s − 1](problems/uniform-witness-families-boundary-case/PROVENANCE.md) | Claude | GPT 6.3 Astra, GLM-5.4 |

## Work in progress: two further notes of 28 December 2026

No human verification or novelty claim for either of them. The conjecture in the second note is also [proved in Lean](problems/minimal-degrees-unitriangular-supercharacters/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statement with the source. The answer in the first note is also [proved in Lean](problems/embedding-algebras-two-generating-subalgebras/lean/README.md), by Claude, with the main case done another way; the same two models compared that statement with the source.

| Note | Written by | Reviewed by |
|---|---|---|
| [Algebras generated by two given ones](problems/embedding-algebras-two-generating-subalgebras/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol |
| [Character degrees of unitriangular groups](problems/minimal-degrees-unitriangular-supercharacters/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (an earlier version of the text) |

## Work in progress: triangle-free graphs, 28 December 2026

No human verification or novelty claim. The conjecture is also [proved in Lean](problems/bipartite-diameter-four-triangle-free/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statement with the journal paper. The case of radius at most 2 was already known.

| Note | Written by | Reviewed by |
|---|---|---|
| [Bipartite graphs of diameter at most 4 in triangle-free graphs](problems/bipartite-diameter-four-triangle-free/PROVENANCE.md) | Claude | Claude, GPT 6.2 Sol (an earlier version of the text, then its later changes) |

## Work in progress: flag matroids, 28 December 2026

No human verification or novelty claim. The conjecture is also [proved in Lean](problems/flag-matroid-rank-sums-rado/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statement with the source.

| Note | Written by | Reviewed by |
|---|---|---|
| [Rado valuations from flag matroid rank sums](problems/flag-matroid-rank-sums-rado/PROVENANCE.md) | Claude | Gemini 4 Neon, Claude, GPT 6.2 Sol |

## Work in progress: directional hulls for planes through a line, 28 December 2026

[Proofs](problems/directional-hulls-planes-through-a-line/PROVENANCE.md) by Claude; reviewed by GPT 6.2 Sol and Gemini Helium. No human verification, Lean proof or novelty claim.

## Work in progress: near optimal colouring and linear forests, 28 December 2026

[Proofs](problems/near-optimal-colouring-linear-forests/PROVENANCE.md) and [Lean proof](problems/near-optimal-colouring-linear-forests/lean/README.md) by Claude. The written proofs were reviewed by GPT 6.3 Astra, Gemini 4 Neon (in part) and Gemini Helium. Gemini Helium and a separate Claude reviewer compared the formal statement with the published question. Lean covers all forests H. No human verification or novelty claim.

## Work in progress: additive complements, 28 December 2026

No human verification or novelty claim. The result is also [proved in Lean](problems/minimal-complement-no-co-minimal-pair/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statements with the source. That the set has a minimal complement was already known.

| Note | Written by | Reviewed by |
|---|---|---|
| [A minimal complement in no co-minimal pair](problems/minimal-complement-no-co-minimal-pair/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol |

## Work in progress: power means, 28 December 2026

No human verification or novelty claim. The inequality is also [proved in Lean](problems/power-mean-weak-log-majorization/lean/README.md), by Claude, with a different argument from the written proof. Claude and Gemini Helium compared the formal statement with the question. S. Kim announced the resulting convergence, without a proof, in 2023.

| Note | Written by | Reviewed by |
|---|---|---|
| [Power means under weak log-majorization](problems/power-mean-weak-log-majorization/PROVENANCE.md) | Claude | GPT 6.2 Sol (an earlier version of the text), Gemini Helium |

## Tilted CHSH robust self-testing, 28 December 2026

[Proof and programs](problems/tilted-chsh-robust-self-testing/PROVENANCE.md) by Claude; reviewed by Gemini Helium, with a check of novelty and wording by GPT 6.2 Sol. The full calculation was [rerun on a second computer](problems/tilted-chsh-robust-self-testing/checks/RERUN.md) with the same programs, which is a reproduction and not an independent implementation. The operator inequality is also [proved in Lean](problems/tilted-chsh-robust-self-testing/lean/README.md), by Claude; GPT 6.3 Astra compared the formal statement with the source. On 30 December the step from it to Conjecture 1 was also proved in Lean, by Claude, and GPT 6.2 Sol reviewed the [full statements and proof](problems/tilted-chsh-robust-self-testing/reviews/review-gpt-sol.md). No human verification or novelty claim.

## Work in progress: nonelementary inclusive variety of bands, 28 December 2026

[Proof](problems/nonelementary-inclusive-variety-of-bands/PROVENANCE.md) and [Lean proof](problems/nonelementary-inclusive-variety-of-bands/lean/README.md) by Claude; reviewed by GPT 6.3 Astra and Gemini Helium, which also compared the formal statement with the written one. No human verification or novelty claim.

## Work in progress: atomic algebras of exponential Puiseux monoids, 28 December 2026

[Proof](problems/puiseux-monoid-algebras-atomic/PROVENANCE.md) and [Lean proof](problems/puiseux-monoid-algebras-atomic/lean/README.md) by Claude; reviewed by GPT 6.3 Astra, Gemini 4 Neon and DeepSeek V4.1 Flash; Gemini Helium compared the formal statements with the written ones. No human verification or novelty claim.

## Work in progress: unions of free semigroups, 28 December 2026

No human verification or novelty claim. Both answers are also [proved in Lean](problems/unions-of-two-free-semigroups-rank-two/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statements with the source.

| Note | Written by | Reviewed by |
|---|---|---|
| [Unions of two free semigroups of rank 2](problems/unions-of-two-free-semigroups-rank-two/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (before one sentence was made more explicit) |

## Work in progress: forbidden backedge graphs in tournaments, 28 December 2026

[Proof](problems/backedge-graphs-minimal-tournaments/PROVENANCE.md) and [Lean proof](problems/backedge-graphs-minimal-tournaments/lean/README.md) by Claude. The written proof was reviewed by Gemini, GPT and DeepSeek V4.1 Flash. Gemini Helium and a separate Claude reviewer compared the full formal statement with the published conjecture. No human verification or novelty claim.

## Work in progress: topologies on the full transformation monoid, 28 December 2026

[Proof](problems/no-perfect-locally-compact-transformation-monoid/PROVENANCE.md) and [Lean proof](problems/no-perfect-locally-compact-transformation-monoid/lean/README.md) by Claude; reviewed by Gemini 4 Neon and DeepSeek V4.1 Flash; Gemini Helium compared the formal statement with the written one. No human verification or novelty claim.

## Work in progress: Jordan algebras containing H₂(F), 28 December 2026

[Proof](problems/h2-algebras-special-and-types/PROVENANCE.md) and [Lean proof](problems/h2-algebras-special-and-types/lean/README.md) by Claude; reviewed by Gemini 4 Neon and DeepSeek V4.1 Flash; Gemini Helium compared the formal statement with the written one. No human verification or novelty claim.

## Work in progress: varieties of anticommutative algebras, 28 December 2026

[Proof](problems/anticommutative-varieties-nilpotent-free-algebra/PROVENANCE.md) and [Lean proof](problems/anticommutative-varieties-nilpotent-free-algebra/lean/README.md) by Claude; reviewed by Gemini 4 Neon and DeepSeek V4.1 Flash; Gemini Helium compared the formal statement with the written one. No human verification or novelty claim.

## Work in progress: unique factorisation at one length, 28 December 2026

[Proof](problems/quasi-n-factorial-not-ufd/PROVENANCE.md) and [Lean proof](problems/quasi-n-factorial-not-ufd/lean/README.md) by Claude; reviewed by GPT 6.3 Astra and DeepSeek V4.1 Flash; Gemini Helium compared the formal statement with the written one. No human verification or novelty claim.

## Work in progress: strong inner inverses, 28 December 2026

[Proof](problems/strong-inner-inverses-bergman-q11-q12/PROVENANCE.md) and [Lean proof](problems/strong-inner-inverses-bergman-q11-q12/lean/README.md) by Claude; reviewed by GPT 6.3 Astra, Gemini 4 Neon and DeepSeek V4.1 Flash; Gemini Helium compared the formal statement with the written one. No human verification or novelty claim.

## Work in progress: DP-colouring, 28 December 2026

No human verification or novelty claim. The answer is also [proved in Lean](problems/dp-colouring-multiplication-counterexample/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statements with the source. For a ≥ 11568 the answer already follows from a method of Hu and Li.

| Note | Written by | Reviewed by |
|---|---|---|
| [Doubling the numbers in DP-colouring](problems/dp-colouring-multiplication-counterexample/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (before some wording changes) |

## Work in progress: maximal common divisors in IDF-domains, 28 December 2026

[Proof](problems/idf-domain-d-property-not-mcd-finite/PROVENANCE.md) and [Lean proof](problems/idf-domain-d-property-not-mcd-finite/lean/README.md) by Claude; reviewed by GPT 6.3 Astra and DeepSeek V4.1 Flash; Gemini Helium compared the formal statement with the written one. No human verification or novelty claim.

## Work in progress: Gabriel quivers of graded algebras, 28 December 2026

[Proof](problems/graded-algebras-gabriel-quivers/PROVENANCE.md) and [Lean proof](problems/graded-algebras-gabriel-quivers/lean/README.md) by Claude; reviewed by GPT 6.3 Astra and DeepSeek V4.1 Flash; Gemini Helium compared the formal statement with the written one. No human verification or novelty claim.

## Work in progress: initial degrees of symbolic powers, 28 December 2026

[Proof](problems/symbolic-powers-initial-degrees/PROVENANCE.md) and Lean proofs of [the bound](problems/symbolic-powers-initial-degrees/lean-theorem-a/README.md) and [the counterexamples](problems/symbolic-powers-initial-degrees/lean/README.md) by Claude; the written proof was reviewed by GPT 6.3 Astra and DeepSeek V4.1 Flash; Gemini Helium compared the formal statements with the written ones. No human verification or novelty claim.

## Work in progress: recovering the conductances of cylindrical networks, 28 December 2026

[Proof](problems/cylindrical-networks-conductance-recovery/PROVENANCE.md) by Claude; reviewed by Gemini Helium and DeepSeek V4.1 Flash. No human verification, Lean proof or novelty claim.

## Work in progress: images of bilinear maps of linearly compact spaces, 28 December 2026

[Proof](problems/bilinear-images-linearly-compact-spaces/PROVENANCE.md) and [Lean proof](problems/bilinear-images-linearly-compact-spaces/lean/README.md) by Claude; reviewed by Gemini 4 Neon and DeepSeek V4.1 Flash; Gemini Helium compared the formal statement with the written one. No human verification or novelty claim.

## Work in progress: treewidth of graph products, 28 December 2026

No human verification or novelty claim. Both bounds are also [proved in Lean](problems/treewidth-strong-versus-cartesian-products/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statements with the source. Kaul's preprint records an earlier bound, by Neel Kaul, with a factor that depends on G.

| Note | Written by | Reviewed by |
|---|---|---|
| [Treewidth of strong and Cartesian products](problems/treewidth-strong-versus-cartesian-products/PROVENANCE.md) | Claude | Claude (same model as the author), GPT 6.2 Sol (also re-checked the later changes to the argument) |

## Work in progress: Boolean dimension, 28 December 2026

No human verification or novelty claim. The lower bound and the order of magnitude are also [proved in Lean](problems/boolean-dimension-boolean-lattice/lean/README.md), by Claude; Claude and Gemini Helium, and later GPT 6.2 Sol, compared the formal statements with the source. The main method is that of Chattopadhyay, Lovett and Vinyals (2019).

| Note | Written by | Reviewed by |
|---|---|---|
| [The Boolean dimension of the Boolean lattice](problems/boolean-dimension-boolean-lattice/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (before small wording fixes); the Lean extension reviewed by GPT 6.2 Sol on 31 December |

## Work in progress: unions of commutative semigroups, 28 December 2026

No human verification or novelty claim. Both answers are also [proved in Lean](problems/unions-of-commutative-semigroups/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statements with the source. When every part is a copy of the free monogenic semigroup, the answers were already known.

| Note | Written by | Reviewed by |
|---|---|---|
| [Unions of commutative semigroups](problems/unions-of-commutative-semigroups/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol |

## Work in progress: subdirect products of semigroups, 28 December 2026

No human verification or novelty claim. Both answers are also [proved in Lean](problems/subdirect-products-finite-semigroups/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statements with the source. The questions, and the theorem for ℤ × S, are due to Clayton, Reilly and Ruškuc.

| Note | Written by | Reviewed by |
|---|---|---|
| [Subdirect products with a finite semigroup](problems/subdirect-products-finite-semigroups/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (also checked the changes made after its review, except the status line) |

## Work in progress: bishuffle algebras, 28 December 2026

No human verification, Lean proof or novelty claim. The conjecture and the cases k = 0 and l = 0 are due to Khoroshkin.

| Note | Written by | Reviewed by |
|---|---|---|
| [Symmetric bishuffle algebras are Noetherian](problems/bishuffle-algebras-noetherian/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (before four wording changes) |

## Work in progress: modified Sherman–Morrison algorithm, 28 December 2026

No human verification or novelty claim. The main result is also [proved in Lean](problems/modified-sherman-morrison-instability/lean/README.md), by Claude; Gemini Helium compared the formal statement with the source, and Claude an earlier version of it. The algorithm goes back to Govaerts (1991); its error bounds and the question are due to Hashemi and Nakatsukasa. The first versions of the supporting Theorems A to C were written by Gemini.

| Note | Written by | Reviewed by |
|---|---|---|
| [Modified Sherman-Morrison algorithm: instability examples](problems/modified-sherman-morrison-instability/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (before some wording changes) |

## Work in progress: Tsallis entropy, 28 December 2026

No human verification or novelty claim. The claim is also [proved in Lean](problems/tsallis-partial-subadditivity/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statement with the question. The case q = 2 is due to Ileri and Demir, and T = I to Audenaert.

| Note | Written by | Reviewed by |
|---|---|---|
| [Partial subadditivity of quantum Tsallis entropy](problems/tsallis-partial-subadditivity/PROVENANCE.md) | Claude | Claude (same family), Gemini (first file only), GPT 6.2 Sol (also checked the later wording changes) |

## Work in progress: Protasov's conjecture, 28 December 2026

No human verification, Lean proof or novelty claim. The conjecture and the case of real exponents are due to Protasov.

| Note | Written by | Reviewed by |
|---|---|---|
| [Exponential sums with complex exponents: first derivative](problems/protasov-markov-bernstein-first-derivative/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (also checked the fixes made after its first review) |

## Work in progress: flat overrings of Krull domains, 28 December 2026

No human verification or novelty claim. The counterexample is also [proved in Lean](problems/krull-domain-flat-overrings-class-group/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statement with the source. The question for all Krull domains is Zafrullah's; Epstein and Shapiro raised the converse earlier. Klawa and others proved the converse in special cases.

| Note | Written by | Reviewed by |
|---|---|---|
| [Flat overrings of Krull domains](problems/krull-domain-flat-overrings-class-group/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (also checked the later changes, before four wording fixes) |

## Work in progress: trail decompositions of tournaments, 28 December 2026

No human verification, Lean proof or novelty claim. The question, and the exceptions used for the lower bound, are due to Beshirov, Damnjanović, Ranđelović, Shaw and Tang.

| Note | Written by | Reviewed by |
|---|---|---|
| [Splitting tournaments into directed trails](problems/near-regular-tournament-trail-decompositions/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (before three wording changes) |

## Work in progress: three-point planes in gammoids, 28 December 2026

No human verification or novelty claim. The theorem is also [proved in Lean](problems/three-point-planes-rank-4-gammoids/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statement with the source. The conjecture is due to Geelen, Gerards and Whittle; Lemma 1 was already published by Chen and Li, and Lemma 2 follows from work of Lenchner and Brönnimann.

| Note | Written by | Reviewed by |
|---|---|---|
| [Three-point planes in rank-4 gammoids](problems/three-point-planes-rank-4-gammoids/PROVENANCE.md) | Claude | Claude (same family), Gemini 4 Neon, GPT 6.2 Sol (before two passages were rewritten) |

## Density and Haar measure on Dedekind domains, 28 December 2026

[Proof](problems/openly-eulerian-sets-density-zero/PROVENANCE.md) and [Lean proof](problems/openly-eulerian-sets-density-zero/lean/README.md) by Claude; reviewed by GPT 6.3 Astra, Gemini 4 Neon and DeepSeek V4.1 Flash; Gemini Helium compared the formal statement with the written one. On 31 December Claude added function fields in Lean, and GPT 6.2 Sol [reviewed the whole package](problems/openly-eulerian-sets-density-zero/reviews/review-gpt-sol.md). No human verification or novelty claim.

## Work in progress: the trace of the canonical module and annihilators of Ext, 28 December 2026

[Proofs and computations](problems/trace-canonical-module-annihilator-ext/PROVENANCE.md) and [Lean proof](problems/trace-canonical-module-annihilator-ext/lean/REPORT.md) (answers, criteria and examples in explicit ring models), written by Claude; reviewed by Gemini 4 Neon, DeepSeek V4.1 Flash and, for the Lean statements, GPT 6.2 Sol. Claude Sonnet and Gemini Helium compared the first formal statement with the published question. No human verification or novelty claim.

## Optimality of random orthonormal sketches, 28 December 2026

[Proof](problems/optimality-of-random-orthonormal-sketches/PROVENANCE.md) and partial Lean proofs ([parts (a), (b) and a case of (c)](problems/optimality-of-random-orthonormal-sketches/lean/README.md); [a second case of (c)](problems/optimality-of-random-orthonormal-sketches/lean-c-q1/README.md)) by Claude; reviewed by GPT 6.2 Sol and DeepSeek V4.1 Flash; Gemini Helium compared the formal statement with the written one. On 30 December Claude proved the exact list for (c) and the fixed-size statement (d) [in Lean](problems/optimality-of-random-orthonormal-sketches/lean-c-d/REPORT.md), and GPT 6.2 Sol [reviewed it](problems/optimality-of-random-orthonormal-sketches/reviews/review-gpt-sol.md). No human verification or novelty claim.

## Two conjectures of Pinkus on interpolation by matrices, 28 December 2026

[Proofs](problems/pinkus-matrix-interpolation/PROVENANCE.md) by Gemini Helium, GPT 6.2 Sol and Claude, each part reviewed by a model of another family; [Lean proofs that both tests fail](problems/pinkus-matrix-interpolation/lean/REPORT.md) by Claude (second part added 30 December, [reviewed by GPT 6.2 Sol](problems/pinkus-matrix-interpolation/reviews/review-gpt-sol.md)); reviewed by DeepSeek V4.1 Flash; Gemini Helium compared the formal statement with the written one. No human verification or novelty claim.

## Work in progress: level sets of extremal Sobolev functions, 28 December 2026

No human verification, Lean proof or novelty claim.

| Note | Written by | Reviewed by |
|---|---|---|
| [Level sets of extremal Sobolev functions](problems/level-sets-extremal-sobolev-functions/PROVENANCE.md) | Claude | Claude (same family), Gemini Helium (before some wording fixes) |

## Work in progress: Lipschitzian matrices and property (B), 28 December 2026

[Proof](problems/lipschitzian-matrices-block-property/PROVENANCE.md) and [Lean proof](problems/lipschitzian-matrices-block-property/lean/README.md) by Claude; reviewed by GPT 6.2 Sol and Gemini Helium; Gemini Helium compared the formal statement with the written one. No human verification or novelty claim.

## Widom factors of Jordan curves, 28 December 2026

No human verification or novelty claim. Since 30 December Lean checks the whole public claim. The problem is Rubin's.

| Note | Written by | Reviewed by |
|---|---|---|
| [A Jordan curve whose Widom factors stay above 1](problems/jordan-curve-widom-factors-above-one/PROVENANCE.md) | Claude; also a [Lean proof](problems/jordan-curve-widom-factors-above-one/lean/REPORT.md) | Claude (same family), GPT 6.2 Sol (before two added details, which Claude checked); Claude Sonnet and Gemini Helium compared the first Lean statement with the source; GPT 6.2 Sol reviewed the extended Lean statements |

## Work in progress: nilpotent matrices as torsion plus nilpotent, 28 December 2026

No human verification or novelty claim. The full answer is also [proved in Lean](problems/nilpotent-as-torsion-plus-nilpotent/lean/README.md), by Claude; Claude and Gemini Helium compared the formal statement with the source. The question, and the cases k = 2 and positive characteristic, are due to Danchev, García and Gómez Lozano.

| Note | Written by | Reviewed by |
|---|---|---|
| [Nilpotent matrices as torsion plus nilpotent](problems/nilpotent-as-torsion-plus-nilpotent/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (before some wording changes) |

## Work in progress: finite abelian groups as absolute centers, 28 December 2026

No human verification or novelty claim. The theorem is also [proved in Lean](problems/finite-abelian-groups-absolute-centers/lean/README.md), by Claude, with a different construction; Claude and Gemini Helium compared the formal statement with the source. The conjecture and the cyclic case are due to Fasola and Tarnauceanu; Brescia announced condition (i).

| Note | Written by | Reviewed by |
|---|---|---|
| [Finite abelian groups as absolute centers](problems/finite-abelian-groups-absolute-centers/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (also checked the wording changes to the proof) |

## Work in progress: Widom factors of polynomial preimages, 28 December 2026

No human verification, Lean proof or novelty claim. The conjecture and its first cases are due to Christiansen, Eichinger and Rubin; one family of cases follows from Widom (1969).

| Note | Written by | Reviewed by |
|---|---|---|
| [Widom factors of Shabat polynomial preimages](problems/widom-factors-shabat-preimages/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (before wording fixes, which Claude checked); Lean proof by Claude, reviewed by GPT 6.2 Sol on 31 December |

## Aliasing rate of non-uniform FFT kernels, 29 December 2026

No human verification or novelty claim. Lean proof added 30 December (a different construction from the note). The conjecture and the error bound are due to Barnett.

| Note | Written by | Reviewed by |
|---|---|---|
| [Aliasing rate of non-uniform FFT kernels](problems/nufft-kernel-aliasing-rate/PROVENANCE.md) | Claude | Claude (same family), Gemini Helium (which could not open the source paper), Edi (OpenAI assistant; coordinator), GPT 6.2 Sol (Lean statements and both routes) |

## Work in progress: queue size in an input-queued switch, 29 December 2026

No human verification, Lean proof or novelty claim. The question and conjecture are due to Shah, Tsitsiklis and Zhong.

| Note | Written by | Reviewed by |
|---|---|---|
| [Queue size in an input-queued switch](problems/switch-queue-scaling/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol, Edi (OpenAI assistant; coordinator); Lean proof by Claude, reviewed by GPT 6.2 Sol on 31 December |

## Work in progress: subdirect products of infinite non-periodic semigroups, 29 December 2026

No human verification, Lean proof or novelty claim. The question is due to Clayton, Reilly and Ruškuc, and the last step follows their periodic example.

| Note | Written by | Reviewed by |
|---|---|---|
| [Few subdirect products of infinite non-periodic semigroups](problems/subdirect-products-non-periodic-semigroups/PROVENANCE.md) | Claude | Claude (same family), Gemini (an earlier version), GPT 6.2 Sol (before a one-line correction) |

## Work in progress: connected inseparable sets, 29 December 2026

No human verification, Lean proof or novelty claim. Most of the method is J. Devine's (arXiv:2612.22879v1).

| Note | Written by | Reviewed by |
|---|---|---|
| [Connected inseparable sets from average degree](problems/connected-inseparable-sets-average-degree/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (before two wording changes); Lean proof of the average-degree half by Claude, reviewed by GPT 6.2 Sol on 31 December |

## Work in progress: triangles and trapezoids, 29 December 2026

No human verification, Lean proof or novelty claim. The conjecture is due to Bogosel, Henrot and Michetti and stays open; only triangles and trapezoids are covered.

| Note | Written by | Reviewed by |
|---|---|---|
| [Neumann eigenvalue of triangles and trapezoids](problems/neumann-perimeter-triangles-trapezoids/PROVENANCE.md) | Claude | Claude (same family), GPT Sol |

## Work in progress: equivalent networks on a cylinder, 29 December 2026

No human verification, Lean proof or novelty claim. The conjecture is due to Lam and Pylyavskyy; most of the positive results need extra assumptions.

| Note | Written by | Reviewed by |
|---|---|---|
| [Equivalent networks on a cylinder](problems/cylindrical-networks-equivalence-and-strata/PROVENANCE.md) | Claude | Claude (same family), Gemini Helium (first note), GPT Sol (the other six) |

## Delaunay triangulations and spread, 29 December 2026

[Lean proof](problems/delaunay-complexity-spread-higher-dimensions/lean/REPORT.md) added 30 December by Claude Opus 5.6, [reviewed by GPT 6.2 Sol](problems/delaunay-complexity-spread-higher-dimensions/reviews/review-gpt-sol.md). No human verification or novelty claim. The conjecture is due to Erickson.

| Note | Written by | Reviewed by |
|---|---|---|
| [Delaunay triangulations and spread](problems/delaunay-complexity-spread-higher-dimensions/PROVENANCE.md) | Claude | Claude (same family), GPT Sol |

## Work in progress: evenly spread points and percolation, 29 December 2026

No human verification, Lean proof or novelty claim. The question is due to Błaszczyszyn and Yogeshwaran; the proof relies on a theorem of Dickson and Heydenreich that was not checked.

| Note | Written by | Reviewed by |
|---|---|---|
| [Evenly spread points and percolation](problems/sub-poisson-percolation-high-dimension/PROVENANCE.md) | Claude | Claude (same family), GPT 6.2 Sol (before wording changes) |

| Note | Written by | Reviewed by |
|---|---|---|
| [Clamped plates on positively curved manifolds](problems/clamped-plate-positive-ricci/README.md) | Claude | Claude (same family); GPT Sol outside reads, several of which failed before repairs ([history](problems/clamped-plate-positive-ricci/README.md#review-history)) |
| [Fourier zeros and the second eigenvalue](problems/fourier-zeros-second-eigenvalue-dimension-six/README.md) | Claude | Claude (same family), GPT Sol, then GPT 6.2 Sol on the release text (two wording fixes not re-read) |
| [More lines than points with few distances](problems/chen-chvatal-bounded-distances/README.md) | Claude | Claude (same family) and GPT Sol on the written proof; GPT 6.2 Sol on the Lean statement and proof (documentation fixes not re-read) |
| [More lines than points with few distances, exponent 12/11](problems/chen-chvatal-bounded-distances-exponent/README.md) | Claude | Claude (same family) on the written proof; GPT 6.2 Sol release review and recheck |
| [Metric lines with few distances, order n^(4/3)](problems/chen-chvatal-bounded-distances-sharp/README.md) | OpenAI GPT-6.3 Astra | Claude Opus 5.6 (other family) on the written proof, then on proof and Lean sources: pass. |
| [Touching balls just above twice the dimension](problems/erdos-1084-contacts-just-above-2d/PROVENANCE.md) | OpenAI GPT-6.3 Astra (written argument); Claude Opus 5.6 (Lean) | GPT 6.2 Sol on the exact statements, argument and Lean sources: pass. |
| [Three-stage but not two-stage Euclidean](problems/three-stage-euclidean-not-two-stage/README.md) | Claude | GPT 6.2 Sol on the whole Lean statement and proof (fixes not re-read) |
| [n-torsion clean rings](problems/n-torsion-clean-rings-two-questions/PROVENANCE.md) | Claude | GPT 6.2 Sol on the Lean statements and proof (fixes not re-read) |
| [Commutative 2-cocycles in characteristic 3](problems/commutative-2-cocycles-characteristic-three/PROVENANCE.md) | Claude | Gemini and GPT on the written proof; GPT 6.2 Sol on the Lean statements and proof (fixes not re-read) |
| [Lines when every distance is 1, 2 or 3](problems/chen-chvatal-distances-one-two-three/README.md) | Claude | GPT Sol (release review and recheck; last wording fix not re-read) |
| [Idempotent matrices and Bezout domains](problems/salce-zanardo-idempotent-bezout/README.md) | Claude | Gemini Helium (statement and build), then GPT 6.2 Sol on the whole statement and proof (wording fixes not re-read) |

## Human review and formal verification

No human mathematician has checked them. The random-projection registry limit, its explicit rate, its exact order 1/d and an all-powers upper bound of order 1/d, the partial size-8 directed-cycle theorem, the k = 3 Ritz sine bound, the full-sum one-sign-change Ritz bound, the Ritz bound for m <= 3, the planar floating-body theorem, the claimed AIM 397 counterexample, the strong shift equivalence band 3t < -det <= 4t, the exact Mojallal Q6.3 counterexample, the Robin disc counterexamples for α < 0 and 0 < α < α* (with C¹ trial functions), the existence of a biorderable weakly branch group and of one generated by three elements, the cubic with a three-factor second iterate, the characterisation of stable norms on real matrices, the additive colouring bound for graphs with no long induced path or diamond, the weak log-majorization inequality for Lim–Pálfia power means of negative order, the asymptotic count of bipartite graphs of diameter at most 4 in triangle-free graphs, the exact maximum for uniform witness families with d = 2s − 1 and n large, the independence from the positive weights of Rado valuations given by flag matroid rank sums, the set of integers that has and arises as a minimal complement but is in no co-minimal pair, the existence of a disjoint union of two free semigroups of rank 2 that is not finitely presented, the residual finiteness of all such unions, Lim's lower bound for the degrees of the irreducible constituents of supercharacters of UT_n(q) for every prime power q, the existence, for every a ≥ 3, of a graph that is (a,1)-DP-colourable but not (2a,2)-DP-colourable, the bounds tw(G ⊠ H) ≤ 16 tw(G □ H) and pw(G ⊠ H) ≤ 4 pw(G □ H) for finite non-empty graphs, the finite presentability and residual finiteness of finite unions of finitely generated commutative semigroups, the count of subdirect products of a finite semigroup with a finitely generated abelian group, the characterisation of the finite semigroups whose subdirect products with every finitely generated commutative semigroup are countable in number, the embedding of every nonzero algebra of limited dimension in one generated by copies of two given algebras, the existence, over every field, of a Krull domain with class group ℤ in which every flat overring is a localization, the existence, in every rank-4 gammoid on a finite graph, of a plane with exactly three points unless it is the union of two skew long lines, the failure of forward and backward stability of the modified Sherman–Morrison algorithm with Gaussian elimination with partial pivoting, the linear growth of the Boolean dimension of the lattice of subsets of an n-element set, the strict growth of the initial degree of the symbolic powers of a nonzero proper graded ideal within max(1, N − 1) steps over perfect fields, its failure in one step for N ≥ 3 in characteristic p > 0, the rank condition under which a nilpotent matrix over a field is the sum of a matrix of finite order and a nilpotent matrix of bounded index, the realisation of every finite abelian group and all its subgroups as the absolute centers of one finite group and its subgroups, and the existence of a nonelementary inclusive variety of bands have been formally verified in Lean, as has the atomicity of K[M_r] for every field K whenever M_r is atomic. The remaining paper results are unformalised unless a linked verification package says otherwise. Novelty is unknown.

## Third-party material

No third-party paper is reproduced. Earlier results are cited and summarised in our own words; one lemma's statement follows a cited preprint, with credit at the lemma.
