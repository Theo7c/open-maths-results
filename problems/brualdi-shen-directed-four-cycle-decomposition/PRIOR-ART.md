# Prior art: K_{8,n}, n even

Searched 25 December 2026 by an AI reviewer (Claude); arXiv, Left to Solve and the Lean repository below were checked again at 23:18 UTC that day, with no change. **We found no earlier proof covering every even n. A search cannot prove novelty, and none is claimed.**

## What earlier work covers when one part has size 8

| Even n | Source | Status |
|---|---|---|
| 2, 4, 6 | Li and Wang, [arXiv 2612.27174](https://arxiv.org/abs/2612.27174) v2, Theorem 1.3: all K_{m,n} with m <= 6 or n >= 2m^7 | preprint |
| 2, 4 | Eriksson, [ARR-2026-0WZAHR9X25913A4S](https://airr.science/papers/ARR-2026-0WZAHR9X25913A4S/), Theorem 2.2 and the paragraph before it. Also proves K_{6,6}; for K_{6,8} and K_{8,8} gives single examples only | report, not a journal paper |
| 8 | Del Valle Vega, Electron. J. Graph Theory Appl. 3(2) (2015) 191-196, Corollary 5.1: the balanced case. We could not verify the step in Theorem 5.1 from "every edge belongs to at least one triangle" to a decomposition into triangles | published |
| 8 | Bagga and Beineke, survey, [doi 10.22049/cco.2025.30326.2415](https://doi.org/10.22049/cco.2025.30326.2415), Theorem 20: states the balanced case, citing Del Valle Vega | published survey |
| 131072 and above | wispiANt, [lean-proofs](https://github.com/wispiANt/lean-proofs/tree/main/brualdi-shen-stability), `long_board`: all K_{m,n} with m <= n and m^6 <= 2n (commit eae0e1a075, 25 December 2026) | Lean source, not built by us |
| 4194304 and above | Li and Wang, as above (n >= 2m^7) | preprint |

For even n from 10 to 131070 we found no earlier claim. For some special orientations with repeated rows and columns, the same Lean repository states an exact result (`repeated_antipodal`).

## Background

- The conjecture is due to Brualdi and Shen, J. Combin. Theory Ser. B 85 (2002) 189-196, [doi 10.1006/jctb.2001.2094](https://doi.org/10.1006/jctb.2001.2094). We read the full paper. It contains no exact decomposition result for any part size:
  - Theorem 1 (pp. 192-193): a bipartite Eulerian digraph with more than about 0.78mn arcs contains a cycle of length at most 4. This gives one short cycle, not a decomposition.
  - Theorem 2 (p. 194): a bound of about 0.445mn on the diameter of interchange graphs.
  - Conjecture 4 (p. 195): a lower bound on the number of arc-disjoint cycles. The 4-cycle decomposition question is its special case for bipartite tournaments, credited to a referee (pp. 195-196). The authors say they have neither a proof nor a disproof of it, and mention no small cases.
- Yuster, [arXiv math/0310411](https://arxiv.org/abs/math/0310411), gives packing bounds and calls the conjecture "still far from being solved".
- Walkup (1965) relates cycle packings to the interchange distance between 0-1 matrices, so results on this case could appear in that wording. We found none for 8 rows.

## Not read or not searched

- wispiANt, aiXiv 2612.03279: only the public abstract was read, not the full paper. The abstract describes fractional and asymptotic results and makes no exact claim for part size 8. The full paper could say more.
- Qian (1999, 2002) on interchange distance; Brualdi's 1980 survey and his book *Combinatorial Matrix Classes* (2006).
- MathSciNet, zbMATH, Google Scholar, theses, and most work not in English.

If you know of an earlier proof, please open an issue.
