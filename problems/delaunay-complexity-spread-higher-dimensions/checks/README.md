# Checks

Exact rational arithmetic on small finite cases. They support the construction; **they are not a proof**, and they do not test the growth rate.

Both scripts build the point set with finite parameters and test, for each claimed edge, that every other point is strictly outside an explicit sphere through its two ends. Only the standard library is needed. Rerun on 29 December 2026; every run exited 0.

| Run | Points | Claimed edges | Failed |
|---|---|---|---|
| `python check_dims.py 4 16` | 32 in R^4 | 128 | 0 |
| `python check_dims.py 5 16` | 32 in R^5 | 128 | 0 |
| `python check_dims.py 6 16` | 32 in R^6 | 128 | 0 |
| `python review_check.py 3 1` | 18 in R^4 | 81 | 0 |
| `python review_check.py 3 2` | 42 in R^4 | 225 | 0 |

`review_check.py` was written by a reviewer without importing the author's code. The runs with r = 3 are below the range r >= 4 of the theorem; they test the construction, not the constants.
