# Checks made on this copy (29 December 2026)

Done by the AI agent that assembled the folder. This is **not a review**: it checks that the folder runs on its own and reproduces stored results, not that the mathematics is right.

**Setup.** `release/` alone was copied to a new temporary directory and run there, one job at a time, each through a wrapper limiting it to 2 cores and 3 GB. Python 3.14.4, numpy 2.5.5, scipy 1.18.1, mpmath 1.3.0, python-flint 0.9.0, rustc 1.100.1 (musl target with rust-lld, as this machine has no C compiler).

## Files
- All 52 `.py` and `.rs` files and all stored box logs in code/ compared byte for byte with commit c248076: identical.
- Later change (29 December 2026): `ar-join.py`, `as-check.py`, `at-cap.py`, `d-all.py`, `m-all.py` and `reproduce.sh` now stop with an error on incomplete or failed runs, so the comparison above describes these files before that change.
- All 51 Python files compile. All 28 with a `__main__` guard import. The other 23 are libraries imported by them or scripts run as commands.
- Imports that do not resolve, all in modes not used here: aa-check.py (aa-map, kill_test, weights_test), as-check.py (an-ineq), y-check.py (t-scan).

## `./reproduce.sh joins`: 20 of 20 pass
| Check | Result |
|---|---|
| y-check join (n = 5) | R boxes cover [1.570, 1.985] |
| p-check (n = 5) | 78 boxes, no gaps, least margin 1.208 |
| w-check (n = 6) | 81 boxes, no gaps, least ratio 1.019 |
| aa-check join (n = 6) | complete, 44 cap boxes |
| ag-check join, n = 7 to 12 | JOIN OK for all six; least sweep margins .348 .255 .195 .174 .0834 .00231; worst two-cap ratio .9992 |
| which root is followed (joints6), n = 5 to 12 | "not proved first zero 0" for all |
| ar-join (n >= 13) | 66 boxes, no uncovered cell |
| as-check v | 969 leaves cover the region, no gap |

## `./reproduce.sh fast`: 35 of 35 exit 0
| Certificate | Result |
|---|---|
| b-n4, b-halfcap, rigour-small | pass (463 boxes and 26 exclusions; 3521 boxes; 104 parabolas) |
| d-all, n = 4 | complete, 245,742 boxes (half-note gives 245,520) |
| l-cert C1 (two halves), C1b, C2, C3 | 0 open; counts as in half-note |
| corner, 6 ranges at eps 1e-6 and 1.1e-6 | all pass; least margins 9.453 and 8.047 |
| n5-check cap; p-end; w-end | ALL OK; END OK; END OK (ratio 1.418) |
| u-cert, ten charts | all COMPLETE, box counts identical to records/u-cert.txt |

## `./reproduce.sh more`: 30 of 30 exit 0
| Certificate | Result |
|---|---|
| chart C, n = 4 to 20 | 0 open |
| at-cap, five runs | 160 + 117 + 400 + 349 + 60 = 1086 boxes, 0 open; least 1.0139 |
| ar-run, three runs (n >= 13) | 32 + 30 + 4 = 66 boxes closed; every OK line identical to the stored log |
| as-check r | all 170 + 799 leaves pass again at margin 1.5 |
| as-check n, x | controls "as expected"; exact values inside the bounds |
| m-all, n = 4 | ALL COMPLETE, 888,979 boxes (half-note gives 886,975) |

The box counts of d-all and m-all differ slightly from the notes.
- d-all: the cause is **unexplained**. Time splitting cannot explain it: the slabs are fixed (d-all.py), and d-box2.py prints COMPLETE only when nothing is left to check.
- m-all: it splits a part that runs out of time, which can change the count. It checks that the parts tile the whole range, so ALL COMPLETE from an empty log is sound.

## Single samples of the remaining generators, compared with the stored logs
| Program | Sample | Match |
|---|---|---|
| t-box | first of 10 ranges | 1 of 1 line |
| y-cstar | first of 10 | 1 of 1 |
| y-cap | first of 8 calls | 5 of 5 |
| aa-box; aa-cstar | first range of each | 1 of 1; 1 of 1 |
| aa-cap | first of 6 calls | 16 of 16 accepted boxes |
| aa-first | whole run | passes |
| rr p (n = 5 boxes) | 6 of 78 | same share and margin |
| rr w (n = 6 boxes) | 3 of 81 | 3 of 3 |
| ag-run | c:7 only | 11 of 11 |

(Times in the lines are ignored in these comparisons.)

## Not rerun on this copy
- d-all for n = 5 to 20; m-all for n = 5, 6.
- Most of the n = 5 and n = 6 generators (only the samples above); p-run itself (rr uses it).
- ag-run for everything except c:7: the n = 7 to 12 logs were joined, not regenerated.
- as-run (the adaptive search). Its stored leaves were all tested again instead.
- Symbolic checks, second codes and controls: not included in the folder.
- The last outside read of the certificates (records/outside-read-7.md) read commit a7658b73, not c248076; see README.md.
- Three outside reads of the edited texts were made (records/release-text-read.md, -2.md, -3.md). The third was a scoped re-check of the changes made after the second and verified the repair; it did not run certificate sweeps, first-root checks or numerical enclosures, or check cited theorems, the rest of the proof or novelty. The small fixes made after it are not covered by any read.
- For those changes the formulas in as-lib.py (loss, mean, excl, matrix) and corner-arb2.py were compared by reading with the rewritten statements, by the AI that wrote them: they agree. at-cap.py does not use these quantities. No program was changed or rerun for this.
