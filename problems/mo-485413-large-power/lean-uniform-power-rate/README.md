# Lean verification: all powers at once, failure probability at most C/d

**Status: verified by Lean. The proof is AI-written and has had AI review only. No human mathematician has checked it. No novelty or priority is claimed.**

For products of d random projections in ℝ^d, one sample satisfies Bulatov's trace inequality for every power s ≥ 2 at once, except with probability at most C/d. This holds for every d ≥ 1. See [the exact statement](STATEMENT.md).

This is an addition to the registry problem [`mo-485413-large-power`](https://lefttosolve.com/p/mo-485413-large-power), which asks only for a limit. It is not a proof submitted to that registry.

## Limits

- Upper bound only.
- C is not explicit and is enormous (above 6·10⁴⁷), so the bound says nothing in practical dimensions.
- The matching lower bound of order 1/d is verified only in the [older package](https://github.com/Theo7c/open-maths-results/tree/main/problems/mo-485413-large-power/lean-sharp-rate) (Lean v4.33.1), not here.
- The theorem is that of section 0 of the [paper note](https://github.com/Theo7c/open-maths-results/blob/main/problems/mo-485413-large-power/uniform-power-rate.md), but **section 7 of the note is replaced by a different argument. The note's own section 7 is not verified.** Other steps also differ in places. Lean checks the theorem, not the note's text.

## Check it

You need Lean v4.34.1 (installed with elan), `flock`, and a built Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. The script downloads nothing. It checks the versions and file hashes, compiles all files into new folders, and fails on any non-standard axiom.

    PK=/path/to/project/.lake/packages bash check.sh

If you have no such Mathlib, `lake exe cache get` in this folder downloads one to `./.lake/packages`, which is the default `PK`.

**Result, 27 December 2026:** `check.sh` passed. All 90 files compiled from source, using only this folder and the prebuilt Mathlib, in 651 seconds including any waiting for the compile lock. All 173 axiom reports show only `propext`, `Classical.choice` and `Quot.sound`; the main theorem does not use `sorryAx`. See the [build log](build.log) and the [axiom receipts](AXIOMS.txt).

The script trusts the prebuilt Mathlib files. It confirms the Mathlib commit but does not rebuild Mathlib.

## Files

| File | Content |
|---|---|
| [STATEMENT.md](STATEMENT.md) | the theorem, its definitions and what it does not say |
| [PROVENANCE.md](PROVENANCE.md) | who made and checked what, AI disclosure, where Lean and the note differ |
| [PRIOR-ART.md](PRIOR-ART.md) | earlier work and what was searched |
| [SOURCES.md](SOURCES.md) | source path and hash of every Lean file, and which are ports |
| `src/` | the 89 Lean files the theorem needs, plus `Verify.lean` |
| `COMPILE-ORDER.sha256` | compile order and hashes |
| `MANIFEST.md`, `SHA256SUMS` | hashes of the package files |

The Lean files are exactly the ones that were checked, so some comments name working notes that are not published.

Lean code is under Apache-2.0 and text under CC BY 4.0; see [licence](LICENSE.md) and [notice](NOTICE.md).
