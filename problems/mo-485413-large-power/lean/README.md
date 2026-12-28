# Lean verification: random projection products

The standalone project was rebuilt in a clean folder, by the same AI workflow, on 26 December 2026 with Lean v4.33.1 and the exact Mathlib revision in the lockfile. The 8,708-job build reused pinned dependency artifacts and freshly built the local statement and proof. The theorem OMA.solution has the exact type of the registered main for mo-485413-large-power (the iterated limsup), and its only axioms are propext, Classical.choice, and Quot.sound. The original registry statement retains its ordinary placeholder sorry; the checked solution does **not** depend on that placeholder or on sorryAx. This package does not contain a rate; an explicit rate is verified in a [separate package](../lean-rate/README.md).

From this folder, with elan installed and enough disk for Mathlib:

    lake exe cache get
    lake build B301Solution
    lake env lean Verify.lean

The exact [build log](build.log) records the successful build and axiom check. The source keeps its original draft header so that the bytes match the independently checked proof. The registry definitions and statement are copied byte-for-byte from [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-485413-large-power.lean), statement contributor [@cenyejinxi](https://github.com/lefttosolve2/open-math-agents/pull/347449), Apache-2.0. The remaining AI-assisted code is under Apache-2.0; see [licence](../../../LICENSE.md) and [notice](../../../NOTICE.md).

This is not human peer review, an outside party's rebuild, a claim of novelty or a submission to the catalogue. The catalogue's own submission checker has not yet been run.
