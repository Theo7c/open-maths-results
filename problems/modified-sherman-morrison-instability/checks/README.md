# Checks

All scripts were run on 28 December 2026 (Python 3.12.5, NumPy 2.3.5, SciPy 1.17.0). Each takes seconds. Their printed output is in [outputs/](outputs/). No theorem depends on them.

| Script | Supports | Result |
|---|---|---|
| `double_vs_exact.py` | Theorem D in double precision, p = 53, k = 21, next to the exact solution | MSM returns (0.999998, -13.54, 13.54); exact is (1, 0, 0). Relative error 19.15, ε_M κ_F(B) = 0.0106 |
| `verify_theorem_d.py` | Theorem D: hand trace, the theorem's main bounds (not every intermediate inequality of the proof) and solver assumption (3), in exact rational arithmetic, every p from 20 to 140 and every allowed k, column and row order. Also 2 <= \|\|A\|\| and \|\|A\|\| + \|\|u\|\| \|\|v\|\| < 5.3. Corollary: Steps 7 and 8 fused, column order, same p and k, with the other multiply-adds separate and fused | all 1276 cases pass (638 pairs (p, k), column and row order); all 1276 fused cases pass (the same 638 pairs, two arithmetic settings). In binary32 and binary64, a hand-written loop, LAPACK `getrs` and BLAS `trsv` print the same solutions |
| `random_family.py` | no theorem; computed evidence only. A random family with two tiny pivots, 60 samples per p | median (relative error)/(ε_M κ_F(B)) grows from 8.7 (p = 30) to 9.8e10 (p = 200); with every multiply-add fused, Steps 7 and 8 included, from 2.5 to 5.4e10 |
| `verify_gepp.py` | Theorems B and C, binary64, k = 18 to 21 | lower bounds for ω_s/ε_M: B, row order, 1.12, 8.94, 71.5, 490; C, column order, 0.667, 5.33, 42.6, 246. Swapping the orders gives zero residual in both |
| `verify_gepp_3x3.py` | Theorem B only | same numbers for B |
| `test_3x3.py` | no theorem; NumPy (LAPACK) on a rotated dense version of the Theorem A family | no instability seen |

`double_vs_exact.py`, `verify_gepp.py` and `verify_gepp_3x3.py` need only Python. `verify_theorem_d.py` uses NumPy and SciPy if they are installed and skips those parts if not. It and `double_vs_exact.py` were also run from an otherwise empty folder, with the same output. `random_family.py` needs `verify_theorem_d.py` beside it. `test_3x3.py` needs NumPy.
