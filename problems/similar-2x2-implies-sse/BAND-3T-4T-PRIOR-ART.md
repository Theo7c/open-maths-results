# Prior art for the band 3t < |det| ≤ 4t note

26 December 2026. A bounded search for [band-3t-4t.md](band-3t-4t.md), not a novelty finding. t = trace, D = det < 0, p = |D|. Target: similar 2x2 nonnegative integer matrices with 3t < p ≤ 4t (or any band with p > t, for all t) are SSE over Z+.

## Verdict: NOT FOUND (bounded)

The search did not see the band, or any all-t result beyond p ≤ 2t, proved anywhere. This is not evidence of novelty. Baker 1987 was not read.

## Sources

| Source | What it proves or states | Covers the band? | How checked |
|---|---|---|---|
| Baker 1983, Ergod. Th. Dynam. Sys. 3, 501–508, doi 10.1017/S0143385700002091 | Positive 2x2 integral matrices of **non-negative** determinant, similar over Z, are SSE. | No (D < 0 here). | Publisher abstract page read. |
| Baker 1987, Linear Algebra Appl. 93, 131–147, doi 10.1016/S0024-3795(87)90319-3 | As cited by Jeandel (Theorem 1): primitive nonnegative integral 2x2 matrices that are similar over Z and satisfy det ≥ −tr are SSE. Jeandel adds that the method "can sometimes be applied to higher dimensional matrices". | Not by the cited statement (p ≤ t). **Full text not read**: publisher page refused (HTTP 400). An earlier unpublished working note relays a Theorem 5.9 on the shear digraph for det < −tr; whether it settles any such band is unknown. | Second-hand. |
| Choe–Shin 1997, Mathematika 44, 302–312, doi 10.1112/S0025579300012614 | Abstract: −tr ≤ det known for similar nontriangular nonnegative integral 2x2 matrices; new result: −2tr ≤ det < −tr with \|det\| **not prime** gives SSE. | No (p ≤ 2t). | Publisher abstract page read; full text not read. |
| Jeandel, arXiv 2609.03567v1 (3 Sep 2026) | Theorem 1 lists Cuntz–Krieger (det 1), Baker 1987, Choe–Shin as the known sufficient conditions and says little else is known; Problem 2 (similar implies SSE, 2x2 primitive) is stated open. Theorem 3: the families C_k, D_k are SSE for k = 2, 3, 4. Theorem 4: E_n = [[1,n],[2,1]], F_n = [[1,1],[2n,1]] for odd n < 50 with four exceptions that are not shift equivalent. | No. Theorem 3 covers particular pairs, some of which lie in the band; it does not close whole classes for all t. Theorem 4 has t = 2. | PDF read (introduction, Theorems 1, 3, 4, conclusion). Theorem 3 statement matches the formulas we use. Chains not replayed. |
| Works citing Jeandel | OpenAlex query returned only Jeandel itself for 2x2 SSE since 2025. A web search also showed a Zenodo preprint (record 23029823, 29 Sep 2026) on the polynomial Baker pair over Z+[t]; it states that it does not decide any integer case. | No. | Record metadata read. Semantic Scholar citation list was rate-limited (HTTP 429), so the citing list is **incomplete**. |
| Boyle–Schmieding, "Symbolic dynamics and the stable algebra of matrices", arXiv 2006.01051v3 (2023) | Theorem 1.11.22 is Baker 1983 (nonnegative determinant). Says that even for 2x2 matrices over Z+ it is not known whether SE-Z+ implies SSE-Z+, with significant partial results cited. | No. | PDF searched by keyword (Baker, Choe, 2×2), not read in full. |
| arXiv listing, abstracts containing "strong shift equivalence", since Jan 2025 (among the 30 newest) | 2611.26288 (C*-correspondences), 2609.11834 (Leavitt path algebras), 2609.03567 (Jeandel), 2504.11342 (Gelfand–Kirillov dimension three). | Only Jeandel is about 2x2 matrices, going by titles. | Titles only, apart from Jeandel. |
| hexagonmath.org 2612.08351v1, R. Wang, dated 26 Dec 2026 | **Claims** SSE over Z+ is decidable for square matrices of all sizes, with a polynomial-space procedure and a count of strong classes in a shift equivalence class, plus a zero-knowledge protocol. The page labels it "Primarily AI-generated text"; the author says all statements are proved in Lean and that they have checked the main definition and statement. | No. A decision procedure is not a proof that similar matrices in this band are SSE, and the abstract claims no such implication. **Not relied on.** | Abstract page only; PDF, source and Lean code not read or checked. |

## Limits

- 5 web searches and 10 page reads (two of them failed: Baker 1987, Semantic Scholar).
- English, public, indexed sources only. No MathSciNet or zbMATH, no full citing lists for Baker 1983/1987 or Choe–Shin, no theses, no talks.
- Full texts of Baker 1983, Baker 1987 and Choe–Shin were not read.
- NOT FOUND means only that this search did not see it.
