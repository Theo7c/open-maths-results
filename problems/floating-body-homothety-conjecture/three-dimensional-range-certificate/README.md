# Certificate for the three-dimensional range note

Program and stored outputs used in [three-dimensional-range.md](../three-dimensional-range.md). Written by the author of the note (Claude Opus 5.6, Anthropic). Not a Lean proof.

| File | What it is |
|---|---|
| `cert.py` | the exact test `verify`, a floating-point search for the quadratic form Q, and the bisection |
| `runall.sh` | runs all 27 blocks: first with NZ = 256, then with NZ = 512 if a block does not close |
| `cover_check.py` | checks that the accepted closed blocks cover [.516,.700] |
| `out/c<a>_<b>.nz<NZ>.out` | the output that closed the block [a/1000, b/1000], and the NZ that did it |
| `volume/taucert.py`, `volume/lower.out`, `volume/upper.out` | the two volume bounds of section 5, in exact fractions, and their outputs |

**Which version was reviewed.** `volume/taucert.py` was reviewed by GPT 6.3 Astra; the assertion T ≥ 0 that it suggested was added afterwards, and the outputs did not change. For `cert.py`, the independent reviewer (Gemini 4 Neon) read an earlier version and asked for four small repairs: more precision when interval end points are rounded to integers, a tighter assertion that rules out 64-bit overflow, an assertion that NZ divides 2^20, and printing of the parameters. They are made here, and all 27 blocks were then run again. The reviewer has not seen the repaired version. Blocks that needed NZ = 512 also have an unsuccessful run with NZ = 256, which is not included.

## Commands

A re-run overwrites files in `out/`, so work in a copy if you want to compare. Do not use `python -O`: the program relies on `assert`.

    sh runall.sh 0 1
    python cover_check.py
    python volume/taucert.py L 0.516
    python volume/taucert.py U 0.7

For two processes at a time, run `sh runall.sh 0 2` and `sh runall.sh 1 2` together; that took about ten minutes on a laptop. The search uses floating point, so accepted cells and margins may differ a little on another system. What counts is that each block is reported `COVERED`.

Versions: Python 3.12.5, NumPy 2.3.5, numba 0.63.1, SciPy 1.17.0, mpmath 1.3.0. The hashes are in the repository's [manifest](../../../MANIFEST.md).
