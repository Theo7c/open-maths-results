# Lean formalisation: feasibility plan (not started)

No Lean code exists for either note, and no formalisation job has been run. The difficulty notes below are estimates from paper review, not from trying it. What Mathlib currently provides has not been checked.

## Step 0, before any work: resource and statement check

1. Fetch the current `statements/<id>.lean` from `lefttosolve2/open-math-agents` and compare it line by line with the note.
2. Recheck that the entry is still open and that no proof pull request exists.
3. Search Mathlib for each dependency listed below.
4. Set a time and compute budget, and decide whether to go on.

Acceptance there, per its contribution rules as read on 25 December 2026: one file `proofs/<id>.lean`, imports from Mathlib only, no `sorry`, no additional axioms; contributions are published under Apache 2.0.

## `mo-485413-large-power` (the note appears to match the whole listed statement)

Likely heavy dependencies:

- the joint density of the eigenvalues of a real Wishart matrix;
- an operator-norm tail bound for Gaussian matrices (an epsilon-net argument may replace the sharper cited bound);
- moments of a Haar-random orthogonal conjugation on traceless symmetric matrices;
- continuity of eigenvalues with multiplicity under perturbation.

Suggested order: deterministic criterion (Proposition 3), then the corollary from Theorem 1, then the probability lemmas. The probability lemmas are the main risk.

## `g-knyazev-argentati-sine` (k = 3 is only part of the listed statement)

A k = 3 formalisation would be a useful check but would **not** satisfy the catalogue entry. Needed: Courant-Fischer and interlacing, majorisation inequalities, inertia additivity, first-order eigenvalue perturbation, a Danskin-type derivative, convex separation, and a long case analysis. Suggested order: the transport and trace lemmas, then m = 1, 2, then the extremiser argument. Effort is likely large.
