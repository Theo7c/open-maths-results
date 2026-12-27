# Partial Lean check of one step: the joined two-cap exclusion in dimension 3

AI-written and AI-reviewed. No human has checked it. No novelty or priority is claimed.

Lean verifies that no centrally symmetric convex body in ℝ³, in inertia position with least support 1 and greatest support D ≤ 1.826, has equal cap volumes at λ times its support in every direction, for five listed ranges of (λ, D). The [exact statement](STATEMENT.md) lists them.

- **Equal cap volume is a hypothesis.** For a body homothetic to its floating body it follows from Meyer and Reisner (1991), which is cited here, not proved.
- **Lean's compiler and runtime are trusted.** The 26 numerical checks use `native_decide`, so the result is not checked by Lean's kernel alone. See [TRUST.md](TRUST.md).
- **This is not a verified theorem about floating bodies or ellipsoids**, and it does not extend our published 3D range. See the limits in [STATEMENT.md](STATEMENT.md).

## Check it

You need Lean v4.34.1 (installed with elan), `git`, `flock`, and a built Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.

    PK=/path/to/project/.lake/packages bash check.sh

The script downloads nothing. It logs the machine, versions and hashes, checks the package pins and every file hash, compiles the 55 Lean files one at a time into a new folder `out`, and compares all 73 axiom reports with [AXIOMS.txt](AXIOMS.txt). Earlier runs of the same mathematical sources took about 52 minutes of compile time and 7 GB of memory. Options are listed at the top of `check.sh`.

If you have no such Mathlib, `lake exe cache get` in this folder downloads one to `./.lake/packages`, the default `PK` (8 GB on disk). This route was used by the replay below. The downloaded Mathlib is prebuilt: its compiled files are trusted, not rebuilt. `lake build` is not set up; use `check.sh`.

The replay of this exact package, its log and its result are in [replay/](replay/).

## Files

| File | Content |
|---|---|
| [STATEMENT.md](STATEMENT.md) | the theorem, its hypotheses, cited inputs and limits |
| [TRUST.md](TRUST.md) | what is trusted, theorem by theorem |
| [AXIOMS.txt](AXIOMS.txt) | one line per axiom report: standard axioms and `native_decide` axioms in separate columns |
| [PROVENANCE.md](PROVENANCE.md) | origin, AI disclosure, reviews, earlier runs |
| [PRIOR-ART.md](PRIOR-ART.md) | earlier work and what was searched |
| `src/` | 54 Lean files, unchanged from the research repository, plus `Verify.lean` |
| `COMPILE-ORDER.sha256` | compile order and hash of each Lean file |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | pins of Lean, Mathlib and its eight dependencies |
| [certificates/](certificates/README.md) | the untrusted search programs and saved cells |
| `records/` | logs of the earlier runs |
| `SHA256SUMS` | hashes of all files except itself and `replay/` |

The Lean files are exactly the ones that were checked, so some comments name working notes that are not included. Lean code and programs are under Apache-2.0, text under CC BY 4.0: see [licence](LICENSE.md) and [notice](NOTICE.md).
