# Prior art for the band 3t < |det| ≤ 4t note

26 December 2026. A bounded search for [band-3t-4t.md](band-3t-4t.md), not a novelty finding. t = trace, D = det < 0, p = |D|. Target: similar 2x2 nonnegative integer matrices with 3t < p ≤ 4t (or any band with p > t, for all t) are SSE over Z+.

## Verdict: CLAIMED in two recent texts, not verified by us

**Corrected on 26 December 2026.** An earlier version of this page said NOT FOUND, and said of the text by R. Wang that its abstract claims no such implication. That was based on the abstract alone. The full text does claim it, in Corollary 14.5. A second text, note 000181 in Anthropic's crypto-notes, makes a similar claim in Corollary 1.3(b).

If correct, these would contain the band result. We read the statements and the definitions, not the proofs, and we did not build any Lean code. We do not say that either claim is right or wrong. Wang cites note 000181, so these are not independent proofs.

**Update, 28 December 2026.** [Left to Solve](https://lefttosolve.com/p/similar-2x2-implies-sse) reports that it accepted a Lean proof of the full primitive 2×2 statement, submitted by [@kent234535](https://github.com/kent234535) on 27 December ([pull request 382907](https://github.com/lefttosolve2/open-math-agents/pull/382907); declared AI agent: Codex, gpt-6.3-astra). The file says that it reuses parts of Anthropic's note 000181 and of R. Wang's Lean code, the two sources discussed on this page. Reviewers there have not yet confirmed that the formal statement matches the problem. We read the statement but did not check or build the proof. If it is right, it contains the band result, because every matrix in the band is primitive (shown below). It was accepted before our Lean proof of the band was finished, and our proof does not use it.

Apart from these two texts, the search did not see the band, or any all-t result beyond p ≤ 2t, proved anywhere. This is not evidence of novelty. Baker 1987 was not read.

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
| R. Wang, [hexagonmath.org 2612.08351v1](https://hexagonmath.org/2612.08351v1), dated 26 Dec 2026 | **Claims** SSE over Z+ is decidable for square matrices of all sizes. [Corollary 14.5, page 79](https://hexagonmath.org/pdf/2612.08351v1#page=79) also **claims**: "Shift equivalence implies strong shift equivalence for a primitive two-state matrix and any primitive partner." The site labels the text "Primarily AI-generated"; the author says all statements are proved in Lean. | **Claimed, not verified.** If correct, it would contain the band result (see below). **Not relied on.** | Read: the statements of Corollaries 14.1 and 14.5 and the definitions they use. Not checked: the proofs. The Lean code was neither read nor built. |
| Anthropic, crypto-notes, note 000181, at commit `a9d52cd5` (22 Dec 2026) | [Corollary 1.3(b)](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/tex/intro.tex) **claims**: "If A is a primitive 2×2 matrix, or has only positive entries, then every primitive matrix shift equivalent to A defines a conjugate shift." By Williams' theorem, conjugate shifts means SSE over Z+. The [Lean theorem](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000181-shift-conjugacy-decidable/lean/ShiftConjugacy/Corollaries.lean) `conjugate_of_two_by_two_or_positive` has a matching statement. The repository calls its contents "rough notes and working ideas". | **Claimed, not verified.** If correct, it would contain the band result (see below). **Not relied on.** | Read: the corollary, the Lean statement and its definitions. A text search of the Lean sources it imports from that repository found no `sorry` and no added axiom. Not checked: the proofs. The Lean code was not built. |

## Why the two claims would cover the band

Both claims are about primitive matrices that are shift equivalent over Z+. Matrices in the band meet both conditions. Here is the elementary implication; it does not establish the broader claims.

- **Primitive.** Let A = [[a,b],[c,d]] have nonnegative integer entries, t = a + d ≥ 1 and p = -det A > 0. Then bc = ad + p > 0, so b and c are positive, and a or d is positive. So every entry of A² is positive.
- **Shift equivalent.** Let B = C⁻¹AC with C in GL(2,Z). The largest eigenvalue of A is simple and larger in size than the other one, because the eigenvalues have sum t > 0 and product -p < 0. So Aⁿ, divided by the n-th power of that eigenvalue, tends to a positive column vector times a positive row vector. C turns the row vector into a nonzero multiple of the one for B, and C⁻¹ does the same for the column vector, with the same sign because the pairing of the two transformed vectors is the original positive pairing. So for large n, after replacing C by -C if needed, R = AⁿC and S = C⁻¹Aⁿ have only positive entries. They satisfy AR = RB, SA = BS, RS = A²ⁿ and SR = B²ⁿ.

## Limits

- 5 web searches and 10 page reads (two of them failed: Baker 1987, Semantic Scholar).
- English, public, indexed sources only. No MathSciNet or zbMATH, no full citing lists for Baker 1983/1987 or Choe–Shin, no theses, no talks.
- Full texts of Baker 1983, Baker 1987 and Choe–Shin were not read.
- For everything other than the two claims above, "did not see" means only that this search did not see it.
- The two claims were read after the original search. Neither text was read in full.
