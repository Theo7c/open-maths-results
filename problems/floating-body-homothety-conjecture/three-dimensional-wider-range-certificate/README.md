# Certificate for the wider three-dimensional range

Programs, certificates and stored outputs used in [three-dimensional-wider-range.md](../three-dimensional-wider-range.md). Written by the author of the note (Claude Opus 5.6, Anthropic). Not a Lean proof.

| File | What it is |
|---|---|
| `verify_zonal.py` | the exact check of section 3 of the note for one certificate |
| `certs.json` | the 160 certificates, one per line |
| `check_all.py` | runs `verify_zonal.py` on all of them |
| `twocap.py` | the two-direction test of the first note, for D from 1.2 or 1.15 up |
| `taucap.py`, `taucert2.py` | the two volume bounds of section 5 |
| `union.py` | exact union of the accepted ranges, read from `out/` |
| `check_outputs.py` | confirms that `out/` is complete and every result was accepted |
| `runall.sh` | runs everything, two processes at a time, then `check_outputs.py` |
| `out/` | the outputs of `runall.sh` |

**Which version was reviewed.** GPT 6.3 Astra reviewed `verify_zonal.py` and `union.py` as they are here, and earlier versions of `twocap.py`, `taucap.py` and `taucert2.py`. The changes it asked for were then made: one extra line in `taucap.py` that covers a rounding case, restored assertions and the mesh size in the output of `twocap.py`, and a refusal to run without assertions in `taucert2.py`. After that everything was run again, and those are the outputs stored here. GPT 6.3 Astra subsequently inspected the repaired programs, `check_all.py`, `runall.sh` and the stored outputs, without repeating the full computation. It asked for three safeguards, which were added after the stored run: `check_all.py` and `runall.sh` now stop with an error if anything fails or is missing (new file `check_outputs.py`), and `twocap.py` rejects invalid arguments. They change no accepted check.

## Commands

A re-run overwrites files in `out/`, so work in a copy if you want to compare. Do not use `python -O`: the programs rely on `assert`.

    sh runall.sh

`twocap.py`, `taucap.py` and `taucert2.py` search in floating point and check in integers or fractions, so accepted cells and margins may differ a little on another system. What counts is `PASS`, `COVERED` and `PROVED`.

Versions: Python 3.12.5, NumPy 2.3.5, numba 0.63.1, SciPy 1.17.0. The hashes are in the repository's [manifest](../../../MANIFEST.md).
