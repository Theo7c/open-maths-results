# Constant Neumann data: two conjectures of arXiv 2211.15110

**Status: work in progress, not checked by a human.** Candidate disproof of both conjectures as they are worded in arXiv v2. Written and reviewed by AI only. Lean covers [three lemmas and the rectangle example](lean/README.md) only; the disproof of Conjecture 1 is not Lean-verified. Novelty is not established and no priority is claimed.

## Claim

The source is Huang, Li, Li and Yao, *On Laplacian eigenvalue equation with constant Neumann boundary data*, [arXiv:2211.15110v2](https://arxiv.org/abs/2211.15110v2) (journal version: Math. Ann. 390 (2024), 4973-5004, [doi](https://doi.org/10.1007/s00208-024-02873-1)).

For a planar domain let P be the perimeter, A the area and mu_2 the first nonzero Neumann eigenvalue. Let kappa_1 be the least value of int|grad w|^2 / int w^2 over functions w whose *boundary* integral is zero. Let u_c solve -Lap u = c u with outward normal derivative -1, and put F(c) = c times the boundary integral of u_c.

| Conjecture in the source | What the note shows |
|---|---|
| **Conjecture 1.** If the domain is convex and kappa_1 = mu_2, then lim F(c) as c -> mu_2 is at least P^2/(2A), with equality exactly for discs and regular k-gons, k >= 4 | **The inequality is false.** Some convex circular sectors have kappa_1 = mu_2 and limit 0, so no positive constant can replace 1/2. For the sector of angle 1.19 radians the limit is between 4.94 and 5.16, while P^2/(2A) > 8.55. There are also smooth, strictly convex counterexamples. The equality statement fails too: some sector gives exactly P^2/(2A) |
| **Conjecture 2 (end of section 9).** If the domain has a line of symmetry and mu_2 has only even modes, then kappa_1 < mu_2 | **False**, for convex domains with exactly one line of symmetry |

## Scope and reading

- **Planar domains only.** Nothing is claimed in higher dimensions.
- **"Even modes".** We read "even" as even under reflection in the given line of symmetry. If any line of symmetry is allowed, a 2 x 1 rectangle is already a counterexample, because the source itself proves kappa_1 = mu_2 for rectangles. That observation is not claimed as a finding here. The authors may have meant domains with exactly one such line. The note treats that case separately, and the conjecture fails there too.
- **Equality.** The note shows that the proposed list of equality cases is incomplete. It does not find all of them, and does not check the shapes on the list.
- **Wording.** We compared with arXiv v2. We could not read the printed journal article, so its wording is unchecked.
- **Catalogue.** [Left to Solve: arxiv-2211.15110](https://lefttosolve.com/p/arxiv-2211.15110) asks whether the inequality holds for every bounded Lipschitz domain with kappa_1 = mu_2. A sector as above would answer its written question "no". The formal Lean statement listed there is a different one, and this note does not address it. (Page checked on 28 December 2026.)

## Contents

| File | Contents |
|---|---|
| [proof.md](proof.md) | full argument |
| [PROVENANCE.md](PROVENANCE.md) | who wrote and checked what, earlier work, unchecked items |
| [lean/](lean/README.md) | partial Lean check: Lemmas 1 to 3 in part, and the rectangle example. Not the main results |
| [verify/start_certificate.py](verify/start_certificate.py) | exact interval arithmetic for the computer-assisted inequalities (C1 to C3) |
| [verify/named_sector.py](verify/named_sector.py) | rigorous bounds for the sector of angle 1.19 |
| [verify/crosscheck.py](verify/crosscheck.py) | floating-point comparison by another method; not part of any proof |

The one-mirror-line result (Theorem 4) uses no computer.

## How to verify

The main certificate needs only Python 3:

```
python3 verify/start_certificate.py
```

It should end with `ALL CHECKS PASS`. The other two scripts need the pinned packages:

```
python3 -m venv venv
venv/bin/pip install -r verify/requirements.txt
venv/bin/python verify/named_sector.py
venv/bin/python verify/crosscheck.py
```

`named_sector.py` should end with a line starting `CERTIFIED`. In `crosscheck.py`, the row for angle 1.19 should show F = 5.159. Each script takes a few seconds at most. Do not use `python -O`, which switches the checks off; the two certificates refuse to run that way.

The scripts check the numbers only. The argument that links them to the theorems is in [proof.md](proof.md) and has to be read.

## What stays open

- Conjecture 1 under extra hypotheses, for example two lines of symmetry.
- Which convex domains with kappa_1 = mu_2 do satisfy the inequality.
