# Prior art and earlier-work checks (28 and 30 December 2026)

Summary: **no earlier full answer to Questions 2 and 3 of arXiv:1801.04182v1 was found in the sources listed. This does not establish that the results are new.** Partial answers and the known matrix results are credited in the [README](README.md).

**Added 30 December 2026.** The counterexample ring over F₂ is earlier work: [P. Danchev, *A generalization of π-regular rings*](https://doi.org/10.3906/mat-1808-74) (2019), Example 2.13 ([author copy](https://www.researchgate.net/publication/332045625_A_generalization_of_-regular_rings)) identifies ∏ M_k(F₂) as nil-clean and credits [J. Šter](https://doi.org/10.1016/j.laa.2018.01.015), Linear Algebra Appl. 544 (2018), Examples 3.1 and 3.2 and the bound (A − E)⁴ = 0 for every size. The same release review noted [Danchev, García and Gómez Lozano](https://doi.org/10.13001/ela.2025.9099) (2025), Proposition 2.2, which decomposes periodic matrices into an idempotent and a torsion matrix without a common order bound across sizes. The statements below that no product ring was seen, or that the product ring is not formed, refer only to the works named in those lines.

## What was checked
- **The source**, arXiv:1801.04182v1, read in full. It is the only arXiv version. Both questions are posed as open there; odd n of Question 2 is covered by its Theorem 2.15 and the remarks after Corollary 2.16.
- **Papers citing it**: OpenAlex (13 records returned; its counter shows 14), by title and by abstract where one was given. Also papers citing its follow-ups, Šter's article and Shitov's article. No answer seen.
- **Abyzov, Cohen, Danchev, Tapkin**, arXiv:2112.14617v3: searched for the relevant terms and the relevant passages read. It repeats Question 2 as asked and settles it partially (Corollary 6.20: matrix rings over finite fields of odd characteristic). Theorems 1.3 and 1.5 contain the matrix step for Question 3 when q ≥ 4. No product ring was seen.
- **Cîmpean, Danchev**, arXiv:1912.01104: first part read, the rest searched for the relevant terms. Theorem 2.1 contains the matrix step for F_2. The product ring is not formed.
- **Shitov**, arXiv:1904.10911: read for its statement of Šter's theorem.
- **Searched for the relevant terms only**: arXiv:2606.13048, 2311.15018, 2301.06106, 2404.02777, 2411.09416. Nothing on either question.
- **Web searches**, including for MathOverflow threads: nothing beyond the papers above.
- **DataCite**: only the known papers. **Hexagon** and **Palomar** (registries of recent results): no entries.
- **GitHub issues, pull requests and repositories**: nothing related.

GitHub search (28 December 2026, completed): repositories, issues and code for "1801.04182"; repositories and issues for the broad phrase "torsion clean", which was not searched in code. The code hits for the arXiv number (11) are number collisions in unrelated data files. The one repository hit, tim-speer/matrix-mod, is a C program that tests the n-torsion clean and strongly n-torsion clean properties of particular matrix rings over Z/m. It contains no proof or general statement. All 284 issue and pull-request hits for "torsion clean" were fetched and checked: by title, and with a keyword check over all of them (clean ring, idempotent, nil-clean, Danchev, matrix ring and similar); titles in repositories plainly about other subjects (cryptography, chemistry, engineering) were skipped by repository name. None is about torsion clean rings; the words "torsion" and "clean" occur apart, mostly in elliptic-curve and mechanics topics. Two unclear ones were opened and are unrelated: a question on rational points of y² = x³ − a², and a guide to a proof of a torsion conjecture.

- **Later work, 28 December 2026.** Searched for any proof of the even-n case for general rings: papers citing arXiv:2112.14617 (Semantic Scholar: 4; zbMATH, journal version Turk. J. Math. 48 (2024) 817–839: 4) and arXiv:1801.04182 (Semantic Scholar: 3; zbMATH: 9); arXiv searches for "torsion clean", "n-torsion clean", "units of bounded order" and "periodic clean"; zbMATH and arXiv searches by author for Abyzov, Danchev and Tapkin, 2022–2026. Papers scanned by keyword, not read in full: arXiv 1912.01104, 2301.07948, 2606.13048, 2311.06966, 2408.13164, 2311.15018, 2411.09416, 2404.02777, 2301.06106, 2503.06600. None states the result in the passages scanned. The closest: Cîmpean–Danchev (1912.01104) treat matrix and triangular rings over F_2. In Abyzov–Cohen–Danchev–Tapkin, the theorem on the strong property gives a polynomial identity, finite characteristic and nil Jacobson radical, not u^n = 1.

## Not opened or not searched

- Full texts of the other citing papers listed in zbMATH (among them papers on u − u^n in J(R), n-torsion regular rings, nil-clean and weakly invo-clean rings, and potent matrices). Google Scholar's citation page (refused) and zbMATH's references to Cîmpean–Danchev (not found).
- The journal text of the source (Contemp. Math. 727 (2019) 71–82): the publisher's page refused access. Whether it renumbers, changes or answers the questions is unknown.
- Šter's article (Linear Algebra Appl. 544 (2018) 339–349): the publisher's page refused access.
- Abyzov and Tapkin, J. Algebra Appl. 21 (2022), the origin of Theorem 6.19 of arXiv:2112.14617v3.
- Citing papers behind paywalls, for example Abyzov, Barati and Danchev, "Rings close to periodic with applications to matrix, endomorphism and group rings" (2023).
- Semantic Scholar (rate limited), the arXiv search interface (empty reply), MathSciNet and zbMATH reviews.
- Files inside individual collections of AI-written proofs.
