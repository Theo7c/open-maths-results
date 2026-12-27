# Certificate for the extended three-dimensional range

Programs, certificates and outputs for [three-dimensional-extended-range.md](../three-dimensional-extended-range.md). Written by the author of the note (Claude Opus 5.6, Anthropic). Not a Lean proof.

| File | What it is |
|---|---|
| `zonal.js` | exact check of the zonal test (Theorem Z of the wider-range note) for saved certificates |
| `certs_low.jsonl`, `certs_high.jsonl` | the 45 saved zonal certificates |
| `twocap2.js` | exact verifier for the sharpened two-cap test (T*) |
| `cover2.js`, `run_twocap.sh` | adaptive cover of the parameter cells (26 blocks) |
| `propose_q.js`, `lp.js`, `drive_zonal.js` | floating-point searches; their answers are not trusted |
| `exact.js` | exact fractions and outward-rounded tables |
| `union.js` | exact union of the accepted ranges, read from `out/` |
| `tau_low.py` | the volume bound of section 5 |
| `control.js` | floating-point sanity control, not part of the proof |
| `runall.sh` | runs all of the above and stops unless every check passes |
| `out/` | outputs of a run of `runall.sh` |

    sh runall.sh

The two-cap weights Q are not saved, so each run repeats the search for them (floating point, with a time limit per block); another system may accept different cells. Every acceptance is checked exactly. Run with Node 26.15.1 and Python 3.14.4.
