# Certificate for the cube-symmetry note

Two programs used in [cube-symmetry.md](../cube-symmetry.md). They were written by GPT 6.3 Astra (OpenAI) as part of its independent review, and are unchanged since, apart from Windows line endings. Not a Lean proof.

| Command | Checks | Must hold | Result |
|---|---|---|---|
| `node star.js 50 62` and `node star.js 62 75` | inequality (★), section 3 | every ratio below 1000000 | largest 883452 and 904292 |
| `python check.py tau 30 72` | the two volume tests, section 4 | first number < 0 < second number | -.0397 and +.00198 |

**Reading the output.** `star.js` prints the number of table entries. Then, for each λ-cell [i/100,(i+1)/100], it prints an upper bound for the ratio in millionths and the index of the worst q-cell. It does not stop by itself if a ratio reaches 1000000, so compare the figures. `check.py` stops with an error if a test fails; do not run it with `python -O`. Its other mode was not used. [output.txt](output.txt) holds the output of a full run, without timings.

**Used for that run:** Node 26.15.0; Python 3.12.5 with NumPy 2.3.5 and Numba 0.63.1. Each command took up to about two and a half minutes on a busy laptop. The arithmetic assumptions are in section 3.3 of the note.
