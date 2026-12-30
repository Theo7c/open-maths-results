# Provenance

All mathematical work and writing here was done by AI models between 28 and 30 December 2026. Coordination: Theo7c. AI review is not peer review, and there has been no peer review.

| Step | Model family | Date | Outcome |
|---|---|---|---|
| Proof (proof.md) | Claude (Anthropic), Opus 5.6 | 28 December 2026 | Both answers written on paper |
| First review | Claude, Sonnet 5.6, medium effort: same family as the author | 28 December 2026 | Sound. Two fixes applied: credit for arXiv:2112.14617v3 Theorem 1.3, and the exact value n = 4 over F_2 (cited). The fixes were not re-reviewed |
| Later additions: the section "What the source already proves", and the check script | Claude | 28 December 2026 | Not covered by the first review |
| Computer check of Proposition 5 on small cases | script by Claude, run on a Linux desktop | 28 December 2026 | PASS: q = 2 (k ≤ 6), q = 3 (k ≤ 4), q = 5 (k ≤ 3) |
| Cross-family review | GPT (OpenAI, GPT-6.2 Sol, medium) | 28 December 2026 | Sound with fixes (Theorem 2 justifications, credits, wording); applied to proof.md |
| Read of the release text | GPT (OpenAI, GPT-6.2 Sol, low) | 29 December 2026 | Holds with two wording fixes, made and not re-read |
| Lean 4 proof (lean/) | Claude, Sonnet 5.6 | 30 December 2026 | Builds; `leanchecker` replays all modules; axioms `propext`, `Classical.choice`, `Quot.sound` only |
| Release review of the Lean proof, its statements and the text, with its own clean rebuild | GPT (OpenAI, GPT-6.2 Sol, medium) | 30 December 2026 | Pass with fixes (earlier credit for the ring over F₂, release notes, notation). Fixes applied to the text and not re-read; no Lean file changed |

## Source
The wording of Questions 2 and 3 was taken from arXiv:1801.04182v1, the only arXiv version. The journal text (Contemp. Math. 727 (2019) 71–82) was not opened.

## This text and the reviewed text
proof.md is the working proof prepared for readers. Status lines, dates and file names were rewritten, working notes were removed, and the closing sections were rearranged. One credit was added, for arXiv:2112.14617v3 Theorem 6.19 and Corollary 6.20. The theorem statements were retained, and the final revision expanded the justifications in Theorem 2.

## Computation
`checks/check_prop5.py` is pure Python and took 0.21 s. It tests the construction in Proposition 5 on the sizes listed above and nothing else. The proof for all sizes and all finite fields is on paper. The recorded run used a copy with Windows line endings (sha256 19e64f2c…, first line of the output); the published file has Unix line endings and the same code, line for line (sha256 db593c1b…).

## What Lean checks
The theorems listed in [lean/REPORT.md](lean/REPORT.md): both answers, Theorem 2, Corollary 3, Proposition 5, Theorem B and Corollary 6. The exact value n = 4 over F₂ (its lower bound is a cited computation), Lemma 4's uniqueness statement, the citation-based route and all statements about earlier work are not checked in Lean.

## Not done
- No human peer review.
- The SageMath result quoted from the source (M_4(F_2) has exact value 4) was not rerun.
- The authors of the source were not contacted.
