# Two questions of Danchev and Matczuk on n-torsion clean rings

*28 December 2026, updated 30 December 2026. AI-written; reviewed by AI models only; not peer reviewed; novelty not established. The claims under "What is claimed" are checked in Lean 4 ([report](lean/REPORT.md)). Research coordinated by Theo7c. See [provenance](PROVENANCE.md), [prior art](PRIOR-ART.md) and [licences](LICENSE.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

P. Danchev and J. Matczuk, "n-Torsion clean rings", [arXiv:1801.04182v1](https://arxiv.org/abs/1801.04182) (12 January 2018), Questions 2 and 3 of arXiv:1801.04182v1:

> **Question 2.** "Let R be a strongly n-torsion clean ring. Is it true that n = exp(U(R))?"

> **Question 3.** "Let R be an n-torsion clean ring. Is then necessary U(R) of finite exponent?"

A ring R (associative, with 1) is *n-torsion clean* if every element is e + v with e² = e and v^n = 1, and n is the smallest natural number with this property. It is *strongly* n-torsion clean if e and v can also be chosen to commute (again with n smallest). U(R) is the group of units and exp its exponent.

v1 is the only arXiv version. The journal text (Contemp. Math. 727 (2019) 71–82) was not opened, so whether it renumbers, changes or answers these questions is unknown.

## What is claimed

- **Question 2: yes, for all n.** If R is strongly n-torsion clean, then U(R) has exponent exactly n (proof.md, Theorem A). The case of odd n is already in the source, and for matrix rings over finite fields the equality was known (see the credits below); the proof here covers even n for arbitrary rings. More generally, in any ring where (a^n − 1)((a − 1)^n − 1) = 0 for all a, every unit w satisfies w^n = 1 (Theorem 2). So R is strongly n-torsion clean exactly when it is strongly clean with exp U(R) = n (Corollary 3).
- **Question 3: no.** For any finite field F, the product of the matrix rings M_k(F) over all k ≥ 1 is n-torsion clean for some n, but has a unit of infinite order (Theorem B). A subring of it is n-torsion clean with every unit of finite order but no bound on the orders (Corollary 6). Over the two-element field this is a consequence of earlier published work: the ring itself and the bound that makes it n-torsion clean are Šter's, recorded by Danchev (see the credits below). Over other fields it is a near-immediate consequence of known matrix results, except for the field with 3 elements.

## What is not claimed

- That either answer is new. No earlier full answer was found in the sources listed in [PRIOR-ART.md](PRIOR-ART.md), but several sources were not opened or not searched.
- The case of odd n in Question 2, which is the source's.
- Any answer to Questions 1 and 4 of the source.
- The best exponent in Proposition 5. For odd q > 3 the published value q − 1 is sharper than the one proved here.

## Files

- [proof.md](proof.md): full statements and proofs.
- [lean/](lean/REPORT.md): the Lean 4 proof, how to run it and the saved build log.
- [reviews/](reviews/review-gpt-sol.md): the release review of the Lean proof.
- [PROVENANCE.md](PROVENANCE.md): who did what, and which checks were done.
- [PRIOR-ART.md](PRIOR-ART.md): what was searched, and what was not.
- `checks/check_prop5.py`, `checks/check_prop5-output.txt`: a check of small cases only of the matrix construction in Proposition 5 (matrix sizes up to 6 over F_2, 4 over F_3, 3 over F_5). Run `python3 check_prop5.py`; it should end in PASS in about a second. The proof does not rely on it. The script's header calls proof.md by an earlier working name.

## Background and credit

- **Danchev and Matczuk** (the source): the questions; Lemma 2.1, which is Lemma 1 here; and Theorem 2.15, which describes strongly n-torsion clean rings for odd n. From it they state n = exp(U(R)) for odd n, so odd n is theirs. For even n they treat particular rings (M_2(F_2), M_3(F_2) with credit to P. Nielsen, and their Example 2.7), and their Theorem 2.14 shows that U(R) has finite exponent for every strongly n-torsion clean ring.
- **Abyzov, Cohen, Danchev and Tapkin**, [arXiv:2112.14617v3](https://arxiv.org/abs/2112.14617v3):
  - On Question 2, Corollary 6.20 gives the equality for matrix rings over finite fields of odd characteristic. Theorem 6.19, quoted there from Abyzov and Tapkin (J. Algebra Appl. 21 (2022)), also gives it for matrix rings over any finite field when n is even (our reading of that theorem).
  - On Question 3, Theorem 1.3 (every field with q ≥ 4 elements) and Theorem 1.5 (odd q > 3) write every square matrix over F_q, of any size, as an idempotent plus a unit of order dividing a number that depends only on q.
- **The ring over F₂.** [P. Danchev, *A generalization of π-regular rings*](https://doi.org/10.3906/mat-1808-74) (2019), Example 2.13 ([author copy](https://www.researchgate.net/publication/332045625_A_generalization_of_-regular_rings)) identifies the product of the matrix rings M_k(F₂) over all k ≥ 1 as nil-clean and credits [J. Šter](https://doi.org/10.1016/j.laa.2018.01.015), Linear Algebra Appl. 544 (2018), Examples 3.1 and 3.2 and the bound (A − E)⁴ = 0 for every size. Applying that bound to A − 1 in each coordinate writes A as an idempotent plus a unit of order dividing 4. So the answer to Question 3 over F₂ follows from their ring, once one notes that it has a unit of infinite order. What this folder gives there is a Lean check of that consequence. Šter's abstract was read; the article itself was not.
- **Cîmpean and Danchev**, [arXiv:1912.01104](https://arxiv.org/abs/1912.01104), Theorem 2.1, using **J. Šter**, Linear Algebra Appl. 544 (2018) 339–349: the same for F_2, with exponent 4. Šter's article was not opened; its theorem is quoted from Y. Shitov, [arXiv:1904.10911](https://arxiv.org/abs/1904.10911).
- **What is added here:** the uniform argument for Question 2 (Theorem 2), which covers even n for arbitrary rings; and a self-contained proof of the matrix step for every finite field, including q = 3, which was not found in the sources read. Taking the product over all matrix sizes is not new (see "The ring over F₂").
