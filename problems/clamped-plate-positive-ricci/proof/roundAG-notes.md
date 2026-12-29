# fractions 1/2 to the join for n = 7 to 12

## Statement
**Candidate Theorem AG (computer-assisted, given the cited theorems of roundAA section 4).** For the n and fractions below, every smooth open Omega in S^n has Lambda(Omega) >= Lambda(cap of the same volume), equality only for a cap. By R25, sections 1 to 3 of roundAA use only Ric >= n-1, not the round sphere; the same steps are used here.

| n | certified fractions |
|---|---|
| 7 | .5 to .8758 |
| 8 | .5 to .8829 |
| 9 | .5 to .8876 |
| 10 | .5 to .8941 |
| 11 | .5 to .9029 |
| 12 | .5 to .9152 |

## 2. What is new against roundAA
**Sharper sweep (PROVED by hand; ag-box.py).** At n = 12, .915 the old sweep lost .11 of margin to cell size alone, more than the floating margin. Two changes:
- integral of phi = d log F2/dz over a cell of width h, midpoint m, for fixed zR: phi(x) = phi(m) + phi'(xi)(x-m), so the integral lies in h phi(m) +- (h^2/8)(max phi' - min phi'); phi(m) is enclosed over the slice by its value at the middle radius +- max|d phi/d zR| times the half width. The old code used h times the range of phi. The new enclosure is intersected with the old one.
- tolerances for a cell are parameters (finer cells near the top).
aa-box.py is not edited: ag-box.py takes slices() from it and makes four textual substitutions, each checked to occur exactly once. The table for t* is a floating choice; its validity is certified.
Everything else is unchanged: aa-cstar.py, aa-cap.py, aa-first.py with AAN = n.

## 3. Do the hand steps hold for general n? Where n enters (PROVED by hand, n >= 4)
| Step | n enters | Holds for |
|---|---|---|
| Recursion of the series | c_{j+1}/c_j = (j^2+(n-1)j+k)/((j+1)(2j+n)) | all n |
| Tail ratio .5(1+((n/2-2)j+K)/j^2) | cross-multiplied it needs only n/2-2 >= 0 and K >= 0 | n >= 4 |
| Tail of dc_j/dK | denominators >= 2j^2 | all n |
| K <= 4n, series length | asserted at run time (K/n <= 1.71 here) | asserted |
| Lemma T1, order of the weights | n not used | all n |
| Scaled forms E2, E3, E4, E0, D, M0 | n-1, n+1, n+2, 2n | exact at n = 7 to 12 (section 5) |
| KK = (D'+(n-1)CL)/F2; edge limit Q(0) = 0 | n-1 only; the edge limit has no n | all n |
| C1, (J) | (n-1)(1-cot^2 R)+c* | all n |
| Two-cap step (Riccati, strips) | weight sin^(n-1) only | all n |
| Volume series in aa-cap.py, odd n | binomials C(n/2-1, j), below 1 and decreasing in size for j > n/2 | all n |
| Crude bound for F'' near z = 0 in aa-cap.py | 4k^2; true size at most .024 of it | n = 6 to 12, computed |

## 4. Certificates (COMPUTER-PROVED)
| n | common end zR (fraction) | T(R): slices, cells, least margin of (ii) | c*: runs | caps: boxes, worst S ratio | seconds T, c, k |
|---|---|---|---|---|---|
| 7 | 1.42969 (0.8758) | 490, 43688, 0.348 | 12 | 52, 0.9886 | 147, 303, 154 |
| 8 | 1.41406 (0.8829) | 510, 51844, 0.255 | 13 | 51, 0.9948 | 163, 304, 153 |
| 9 | 1.39844 (0.8876) | 502, 53790, 0.195 | 12 | 50, 0.9982 | 160, 295, 153 |
| 10 | 1.38867 (0.8941) | 520, 65734, 0.174 | 11 | 57, 0.9992 | 174, 278, 171 |
| 11 | 1.38477 (0.9029) | 660, 89540, 0.0834 | 11 | 57, 0.999 | 245, 290, 177 |
| 12 | 1.38867 (0.9152) | 719, 131030, 0.00231 | 13 | 57, 0.9988 | 309, 340, 188 |
c*: superseded lines marked OPEN stay in the logs (edge cells too coarse); the join test uses only lines that pass. Bounds used: c* >= 1.2, 0, -1, then -2 (n <= 9) or -4 (n >= 10); p0 = .2 up to zR 1.25, then .15. K at the hemisphere is the first root (ag-log-n-f.txt), and K agrees at every join of two runs.
Cost: 4004 s of one core for the logged runs (67 min), superseded runs included; tests, controls and unlogged probes come on top. **This is over the task's limit of one hour:** the estimate was 50 to 60 minutes, and about 3 minutes went into nine c* runs marked OPEN (cells too coarse).

## 7. Corrections
- Section 3, last row: the crude bound is now a proof: F''_{+-k}/k^2 is convex in k and increasing in z, so k = 2 and k = 80 at the largest z suffice; Arb: at most .0231 (n = 6 to 12).
- Section 4: not every c* line marked OPEN is superseded; some are used because their printed bound is enough (n = 7 on zR 1.18 to 1.26, n = 10 on 1.295 to 1.34, n = 12).
- Section 6.2: the thin margins are an effect of adaptive cells (second code: sweep margin .099 at n = 12, two-cap ratio at most .980).
