# Every nilpotent matrix of rank at least n/k is a torsion matrix plus a matrix with N^k = 0

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Not peer reviewed. [Lean-verified](lean/README.md) for every field, every k ≥ 2 and every n; no human has checked that the Lean statement matches the question. Novelty not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

P. Danchev, E. García and M. Gómez Lozano, [arXiv:2301.06106v2](https://arxiv.org/abs/2301.06106) (published as "Decompositions of endomorphisms into a sum of roots of the unity and nilpotent endomorphisms of fixed nilpotence", Linear Algebra Appl. 676 (2023) 44–55, doi 10.1016/j.laa.2023.07.005), Open Question 2 (symbols written in plain text): "Given a fixed index of nilpotence k>=2, is it true that any nilpotent matrix in M_n(F) can be written as the sum of a torsion matrix and a nilpotent matrix of index less than or equal to k if, and only if, its rank is at least n/k?" Here F is any field, and a torsion matrix T satisfies T^s = I for some s >= 1.

## What is claimed

Yes, for every field and every k >= 2.

- **Already in the paper.** The "only if" direction is standard. The paper proves "if" for k = 2 over any field (its Theorem 3.14) and for every k over fields of positive characteristic (its Theorem 2.8).
- **Proved here.** "If" for fields of characteristic 0 and k >= 3. The construction has rational coefficients, so a single construction covers Q and every other field of characteristic 0. It also works over division rings of characteristic 0.

## What is not claimed

- Over the complex numbers, or any algebraically closed field of characteristic 0, the new case is much easier, since roots of unity of every order are available; we expect it to be a short exercise for specialists. The real content is fields such as Q that contain few roots of unity.
- Novelty is not claimed. **A group of older papers on completing partly given matrices was not read, and could already contain the result:** among them M. Cravo's survey (2009, [doi](https://doi.org/10.1016/j.laa.2008.12.029)), K. Takahashi (1996, [doi](https://doi.org/10.1016/0024-3795(94)00182-0)) and I. Zaballa (1987, [doi](https://doi.org/10.1016/0024-3795(87)90162-5)). They use a method close to the one here. The full list is in [PRIOR-ART.md](PRIOR-ART.md). The proof does not use any of them.
- The two cited cases are not re-proved on paper here. The Lean proof proves both. DeepMind's Lean formalisation of the paper also proves them, but that code was not rerun for this note.
- The Lean proof does not cover Open Question 1, non-nilpotent matrices or the division-ring remark of section 6, and says nothing about novelty.
- No claim is made about uniqueness, minimal torsion exponent or other base rings.

## Files

- [proof.md](proof.md): the theorem and its proof
- `checks/check.py`: an exact rational check of the construction. It builds A, T and N, then tests the ranks of powers of A, N^k = 0, T^s = I and the characteristic polynomial of T. Run `python check.py 12 45`; the expected result is in `checks/check-output.txt`: ALL OK for n <= 12, 446 cases (3 <= k <= n+1). The program's header calls proof.md "PROOF.md".
- [lean/](lean/README.md): Lean proof of the full answer, with what it does not cover
- [PRIOR-ART.md](PRIOR-ART.md): what was searched and read, and what was not
- [PROVENANCE.md](PROVENANCE.md): which model families did what, and the limits of each step

## Background and credit

Danchev, García and Gómez Lozano (source paper; the (x^a − 1)(x^b + 1) pattern of its Theorem 3.14 and Lemmas 3.8–3.9). Related: arXiv:2302.12751 (invertible plus N^k = 0 under the same rank bound; the invertible part is not torsion); the same authors' "On prescribed characteristic polynomials" (LAA 2024, arXiv:2403.15138) and "Decompositions of periodic matrices into a sum of special matrices" (ELA 41 (2025)), both about k = 2. Lean formalisation of the paper's proved cases: google-deepmind/formal-papers-2023, arxiv/2301.06106. Neighbouring theory, not read: additive Deligne–Simpson problem (Crawley-Boevey); completion problems with prescribed characteristic polynomials (Ball–Gohberg–Rodman–Shalom 1990, Rodman–Shalom, Zaballa 1989, Takahashi 1996).
