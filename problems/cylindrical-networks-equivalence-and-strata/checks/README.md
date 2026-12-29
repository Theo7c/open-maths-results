# Checks

Numerical and exact checks of some steps. **None is a proof of a theorem**, and several steps have no computer check at all, among them theorem (T), NOTE2.md Theorems 6 to 9 and NOTE4.md Theorem 17.

All runs below were made on 29 December 2026 (Python 3.12.5, numpy 2.3.5, scipy 1.17.0). Each exited 0.

| Script | Needs | Checks | Result |
|---|---|---|---|
| `python check.py` | numpy, scipy | The example of NOTE.md in exact arithmetic; the discriminant on 3000 random rational choices; Lemma 4 on 300 random cases | exact checks pass; Lemma 4 responses agree to 5.4e-13 |
| `python check2.py 150` | numpy | NOTE2.md Lemma 5, forward direction only | 150 cases, worst error 2.4e-13 |
| `python check3.py 20` | standard library | NOTE3.md Lemma 15, floating point | 20 cases, largest alpha 0.545 (it must be below 1) |
| `python check4.py 100` | standard library | NOTE4.md Lemma 19 and formula (3) | 0 unfinished, largest alpha 0.921, recursion error 5.7e-15 |
| `python check5.py 60` | numpy | NOTE6.md, dimension of classes (Prop. 30) and Lemma 25 on random words | 0 mismatches, 60 converged |
| `python check7.py 1 1` | standard library | NOTE7.md Theorem 36 for classes below N(m), n = 1, m = 1 | 9 rank relations, 0 mismatches within a finite search |

GPT Sol also ran `check7.py` for n = 1, m = 2 (94 relations, 0 mismatches). Its run for n = 2, m = 1 was stopped at a time limit, so the check of Theorem 36 is very small.
