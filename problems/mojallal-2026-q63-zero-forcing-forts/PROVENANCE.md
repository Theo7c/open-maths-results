# Provenance and verification status

28 December 2026.

## How the work was made
The graph, certificate, proofs, search code and Lean files were produced by Claude, an AI model made by Anthropic (Opus 5.6; packaging by Sonnet 5.6). The certificate strategy was also proposed publicly, without a solution, in trureturing issue 43849. Reviews by GPT and Gemini, AI models from other families. AI review is not human peer review.

| Check | By | Result | Limit |
|---|---|---|---|
| Written proof and certificate | GPT, own verifier | holds | AI review |
| Lean statement against the paper | GPT | definitions match; clean build and `leanchecker` passed | not compiled against Mathlib reals |
| This package | GPT, then Gemini | holds after wording and credit fixes | - |
| Literature search | Claude | no earlier answer to Question 6.3 found | some sources not read (see README) |
