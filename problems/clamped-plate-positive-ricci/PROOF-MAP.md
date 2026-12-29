# Proof map and how to rerun

The statement is in [README.md](README.md). The main text is [proof/all-note.md](proof/all-note.md): section 1 the statement, section 2 the map and the joins, section 3 units, later sections the steps to general M, general open sets and equality.

## Map

| n | Volume fraction V | Text (in proof/) | Programs (in code/) | Logs the joins read |
|---|---|---|---|---|
| all n >= 4 | (0, 1/2] | half-note.md, ROUNDING.md | M0: d-all, d-chartC, d-box2, d-boxes (n = 4 to 20), l-cert (n >= 21). G2: m-all, m-chartC, m-box, m-ivl (n = 4, 5, 6), u-cert.rs (n >= 7). rigour-small | none |
| 4 | [1/2, 1) | n4-note.md, roundB-notes.md | b-n4-cert, b-halfcap-cert, b-ivl | none |
| 5 | [.5, .8146] | n5-note.md 7, 8; roundY, roundT, roundC | t-box, y-cstar, y-cap, y-check, n5-check | t-log, y-log-* |
| 5 | [.80595, 1) | n5-note.md 9, 10; roundP, roundO, roundL | p-run, p-cap, p-ball, p-rad, p-close, p-check, p-end, rr | p-log-1 to 3 |
| 6 | [.5, .8837] | roundAA | aa-box, aa-cstar, aa-cap, aa-first, aa-check | aa-log-6-* |
| 6 | [.86899, 1) | roundW | w-lib, w-run, w-check, w-end, rr, rig | w-log6-1 |
| 7 to 12 | [.5, .8758 to .9152] | roundAG | ag-box, ag-run, ag-check, joints6 (and aa-*) | ag-log-n-{T,c,k,f} |
| >= 13 | [.5, .9177] | roundAR, roundAO | ar-tm, ar-box, ar-cap, ar-run, ar-join, elem | ar-log-1 to 3 |
| >= 7 | [.86, .997], two caps | optimal-note, roundAL, roundAN, roundAK, roundAF, roundAB, roundAT, cks-note | at-cap | none |
| >= 7 | [.86, 1-1e-6] | roundAS | as-lib, rig, as-run, as-check, elem | as-leaves-1, -2 |
| >= 7 | [1-1e-6, 1) | roundAN 4, CORNER.md | corner-arb2 | none |
| sphere, near V = 1 | | roundI (Theorem I3) | none (by hand) | |

Cited theorems: [proof/sources-note.md](proof/sources-note.md). Further hand arguments used by the texts: roundD, roundG, roundM, roundT, roundU.

## Requirements

Python with numpy, scipy, mpmath and python-flint; sympy only for symbolic checks mentioned in the notes; Rust (rustc) for u-cert.rs. The runs recorded in CHECKS.md used Python 3.14.4, numpy 2.5.5, scipy 1.18.1, mpmath 1.3.0, python-flint 0.9.0, rustc 1.100.1 on x86-64 Linux. Some earlier runs used Python 3.12 and numpy 2.3.5. **Never use `python -O`**: the assertions are proof steps.

## Rerun

```
cd code
./reproduce.sh joins   # joins of the stored box logs and first-root brackets: about 5 to 6 minutes, one core
./reproduce.sh fast    # about 3 minutes
./reproduce.sh more    # about 5 minutes
```

`joins` does not run the other certificates: those are run by `fast`, `more` and the full commands below. The script works in a scratch copy. Read the outputs: a zero exit alone does not show that nothing stayed open.

### Full recomputation

Run in a scratch copy of code/. `OMP_NUM_THREADS=1`. Programs that write a log skip or append, so start from an empty log with that name.

| Part | Commands | Runtime |
|---|---|---|
| M0, n = 4 to 20 | `d-all.py n procs` | n = 4: 6 s here. n = 5 to 20: 15 to 133 s each with 4 processes (records/d-all-n5-20.txt) |
| M0, n >= 21 | `l-cert.py C1 100 0 .25`, `C1 100 .25 .5`, `C1b 100`, `C2 900`, `C3 40` | seconds |
| G2, n = 4, 5, 6 | `m-all.py n procs`, in an empty folder | 205 to 226 s each with 4 processes (records/m-all-*) |
| G2, n >= 7 | `rustc -O -C target-cpu=native -o u-cert u-cert.rs`, then `TH=2 ./u-cert c 7 7000 3000000` for c in SC SD VC VD ZA WA WB XA XB ZB | under 2 minutes, 2 threads |
| n = 4 | `b-n4-cert.py` (imports b-halfcap-cert.py, b-ivl.py) | seconds |
| n = 5, T(R) | `t-box.py a b m` for (a b m) = 1.0 1.05 50; 1.05 1.1 50; 1.1 1.18 40; 1.18 1.26 40; 1.26 1.34 40; 1.34 1.4 30; 1.4 1.44 40; 1.44 1.46 40; 1.46 1.48 40. t-log.txt = the lines starting `zR` | 3 to 5 s each |
| n = 5, c* | `y-cstar.py a b 40 300` for consecutive a, b in 1.0 1.0404 1.0808 1.1212 1.1616 1.202 1.2424 1.2828 1.3232 1.3636 1.404. y-log-c.txt = the `zR` lines | first range 4 s here; 10 ranges |
| n = 5, two caps | `y-cap.py 1000 i0 i1 step` for (1570 1595 5), (1595 1620 5) into y-log-a0; (1620 1670 10), (1670 1720 10), (1720 1770 10) into y-log-a; (1770 1840 10), (1840 1910 10), (1910 1985 10) into y-log-b; keep lines starting OK or OPEN | first call 6 s here; 8 calls |
| n = 5, cap part | `n5-check.py cap` | 8 s |
| n = 5, 78 boxes | `rr.py p i i+6 SRC` for i = 0, 6, ..., 72; SRC is a folder with the stored p-log files (only the box ends are read); keep lines starting O | 1043 s in total (seconds in the log) |
| n = 5, 6, ends | `p-end.py .03`, `w-end.py 6 .03` | about 1 s each |
| n = 6, T(R) | `AAN=6 aa-box.py` 'a b m' for 1.0 1.04 40; 1.04 1.08 40; 1.08 1.13 50; 1.13 1.18 50; 1.18 1.28 50; 1.28 1.34 40; 1.34 1.4 40; 1.4 1.44 40; 1.44 1.46 40; 1.46 1.48 80. aa-log-6-T.txt = `zR` lines | first range 4 s here; 10 ranges |
| n = 6, c* | `AAN=6 aa-cstar.py` for 1.0 1.13 65 300 -1.0; 1.13 1.21 40 300 -0.5; 1.21 1.25 40 300 0.0; 1.25 1.3 50 300 0.0; 1.3 1.35 50 300 1.5; 1.35 1.4 50 300 1.5; 1.4 1.44 40 600 1.5; 1.44 1.48 80 600 1.5. aa-log-6-c.txt = lines starting `n ` | first range 8 s here; 8 ranges |
| n = 6, two caps and first root | `AAN=6 aa-cap.py` for 128 144 1 128 .2 -1; 144 154 1 128 .2 -.5; 154 166 2 128 .15 0; 166 178 2 128 .15 1.5; 178 188 2 128 .15 1.5; 188 189 1 128 .15 1.5 (into aa-log-6-k1 to k5, the last two together in k5; keep OK, OPEN and `n ` lines). `AAN=6 aa-first.py` | first aa-cap call 12 s here, 6 calls; aa-first 1 s |
| n = 6, 81 boxes | `rr.py w i i+3 SRC` for i = 0, 3, ..., 78; keep lines starting O, as w-log6-1.txt | 454 s in total (seconds in the log) |
| n = 7 to 12 | `ag-run.py 7000 c:n T:n f:n k:n` (skips chunks already in the log) | about 14 minutes in all, two processes (c:7 alone 132 s here) |
| n >= 13 | `ar-run.py -1.312 -.6 8 0 .077 4 8 3000 ar-log-1.txt`; `-.6 0 7 0 .077 4 7 3000 ar-log-2.txt`; `-1.39 -1.312 1 0 .077 4 4 3000 ar-log-3.txt` | about 138 CPU seconds |
| two caps, optimal sets | `at-cap.py` with the five argument sets in reproduce.sh | 5 to 11 s each |
| optimal sets, 969 leaves | `as-check.py r as-leaves-1.txt`, `r as-leaves-2.txt` (all leaves again); `v as-leaves-1.txt as-leaves-2.txt` (cover); `n` (controls); `x` (exact values) | 57 s and 83 s for the two retests here |
| chart C | `d-chartC.py n n .05`, n = 4 to 20 | about 1 s each |
| corner | `corner-arb2.py k eps`, k = 0 to 5, eps = 1e-6 and 1.1e-6 | about 1 s each |

Joins after regenerating logs: the commands in the `joins` part of reproduce.sh.

Runtimes are from one desktop machine and are rough. "Unknown" means the logs do not give a figure.

## What is not included

- **Second codes, floating-point explorations, symbolic checks and reviewers' reports.** Several notes name them (for example half-check.py, n4-check.py, d-check2.py, *-sym.py, *-control.py, review folders). They are evidence about the work, not steps of the chain above.
- **Optional or second routes**, not used by the map: a second cover for n = 13 to 20, a second two-cap route for n >= 13, a second code for the n >= 13 boxes, an extra route for n = 7 to 12.
- Certificates of earlier, narrower statements (for example the two single fractions in roundO).
- Some modes of shipped check programs need files that are not included: the non-join modes of aa-check.py, ag-check.py and y-check.py, and the c and p modes of as-check.py. The modes used above do not.

## Labels in the texts and programs

`roundXX` names a round of the work. `R14`, `R35`, `R55` and similar, and paths like `review-round39/`, are numbers of internal reviews by AI models of the authors' own family; the reports are not included. "part AG", "part AH" and the like name pieces of the work. Commit numbers in tables refer to the private working history.

## Changes to programs

**No program was edited.** Every .py and .rs file is byte-for-byte the file of commit c248076. Three were moved from subfolders into code/: corner-20261229/corner-arb2.py, rerun-rigour/joints6.py, rerun-20261229/rr.py. New: reproduce.sh.

The texts in proof/ are edited copies of the working notes: status lines, history, failed attempts and second routes were removed, stale lines replaced by the current wording, and a few internal references rewritten. The mathematics was not changed, except in proof/roundAB-notes.md: it was added after the first read of the edited texts, and its sections 0 to 2 (a new write-out of lemmas from the working notes) were rewritten after the second read. They, and the lines in roundAF, roundAK and roundAN changed at the same time, were then covered by a scoped outside re-check (records/release-text-read-3.md), which did not check the cited theorems or the rest of the proof; the small fixes made after it have had no review.
