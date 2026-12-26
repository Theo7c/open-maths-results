# Lean formalisation: feasibility and work in progress

A formally verified proof of the partial size-8 directed-cycle theorem is available; no full unrestricted catalogue solution is claimed. Private source drafts and feasibility checks are underway; this public plan is not a proof or a claim that the listed entry has been formally solved.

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

## `brualdi-shen-directed-four-cycle-decomposition` (part size 8 only)

Completed for size 8 on 26 December 2026: the zero-net matching construction, bounded-prefix ordering lemma, signed-permutation invariant and finite certificate checker are formally verified. See the [standalone Lean package](problems/brualdi-shen-directed-four-cycle-decomposition/lean/README.md). Use exact integer arithmetic and a kernel-checkable finite certificate. Any reduced certificate needs its own proof and verification; the paper note uses the original 960-case certificate. This cannot establish the unrestricted catalogue statement.

## `floating-body-homothety-conjecture` (centrally symmetric planar case)

Paper candidate only, independently AI-reviewed. The registry asks for every dimension. Feasibility review should map the planar floating-body definition and regularity prerequisites, cap-area/chord identities, smooth support parametrization and the osculating-form/Sard argument to Mathlib. No verified Lean proof is claimed.
