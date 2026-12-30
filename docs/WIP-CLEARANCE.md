# Removing the WIP mark

**This is an AI check. No person has checked these results, and it says nothing about whether they are new.**

A row in the [front-page table](../README.md) loses **WIP** only when:

1. the whole claim in the row is stated and proved in Lean, with no `sorry`, custom axiom, `native_decide` or hypothesis that assumes the result;
2. a model from a different family to the author's has checked the final formal statement against the cited source, with no repair outstanding;
3. the saved build record matches the current Lean files; and
4. nothing about correctness, or about what is being claimed, is left unresolved.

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
