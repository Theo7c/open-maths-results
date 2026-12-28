# Lean formalisation: feasibility and work in progress

The random-projection iterated-limsup registry statement, an explicit rate for it and its exact order 1/d, the partial size-8 directed-cycle theorem, the k = 3 Ritz sine bound, the full-sum Ritz bound for at most one sign change, the Ritz bound for up to three changes, and the planar floating-body theorem have been formally verified in Lean. Other work remains partial or at the paper level; the plan does not itself establish a proof.

## Step 0, before any work: resource and statement check

1. Fetch the current `statements/<id>.lean` from `lefttosolve2/open-math-agents` and compare it line by line with the note.
2. Recheck that the entry is still open and that no proof pull request exists.
3. Search Mathlib for each dependency listed below.
4. Set a time and compute budget, and decide whether to go on.

Acceptance there, per its contribution rules as read on 25 December 2026: one file `proofs/<id>.lean`, imports from Mathlib only, no `sorry`, no additional axioms; contributions are published under Apache 2.0.

## `mo-485413-large-power` (the note appears to match the whole listed statement)

**Completed 26 December 2026:** the exact registry limit statement is verified in the [standalone package](problems/mo-485413-large-power/lean/README.md), rebuilt in a clean folder by the same AI workflow. The original planning notes below are historical; the formalisation takes a simpler route and does not verify the quantitative rate.

Likely heavy dependencies:

- the joint density of the eigenvalues of a real Wishart matrix;
- an operator-norm tail bound for Gaussian matrices (an epsilon-net argument may replace the sharper cited bound);
- moments of a Haar-random orthogonal conjugation on traceless symmetric matrices;
- continuity of eigenvalues with multiplicity under perturbation.

Suggested order: deterministic criterion (Proposition 3), then the corollary from Theorem 1, then the probability lemmas. The probability lemmas are the main risk.

## `g-knyazev-argentati-sine` (k = 3 is only part of the listed statement)

**Completed 26 December 2026:** the k = 3 specialization has been verified in the [standalone Lean package](problems/g-knyazev-argentati-sine/lean/README.md), rebuilt in a clean folder by the same AI workflow, but does **not** satisfy the unrestricted catalogue entry. The original planning details below are historical. Needed: Courant-Fischer and interlacing, majorisation inequalities, inertia additivity, first-order eigenvalue perturbation, a Danskin-type derivative, convex separation, and a long case analysis. Suggested order: the transport and trace lemmas, then m = 1, 2, then the extremiser argument. Effort is likely large.

## `brualdi-shen-directed-four-cycle-decomposition` (part size 8 only)

Completed for size 8 on 26 December 2026: the zero-net matching construction, bounded-prefix ordering lemma, signed-permutation invariant and finite certificate checker are formally verified. See the [standalone Lean package](problems/brualdi-shen-directed-four-cycle-decomposition/lean/README.md). Use exact integer arithmetic and a kernel-checkable finite certificate. Any reduced certificate needs its own proof and verification; the paper note uses the original 960-case certificate. This cannot establish the unrestricted catalogue statement.

## `floating-body-homothety-conjecture` (centrally symmetric planar case)

**Completed 26 December 2026** for the plane: see the [Lean package](problems/floating-body-homothety-conjecture/lean/README.md). The proof avoids derivatives, so the regularity and Sard steps of the paper were not needed. The registry asks for every dimension; dimension 3 and above is not proved.
