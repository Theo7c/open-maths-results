# Prior art

28 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**GitHub code search: complete, narrowed (28 December 2026, 21:07 UTC).** Code was searched for "1501.03411" (23 hits) and "1807.01982" (10 hits). Three broad terms ("perinormal", "flat overring", "torsion divisor class group") were not code-searched: not checked. Every hit that could concern this question was opened. Three hits are in our own Lean formalisation of this note's result, not public at the time; no earlier Lean proof of it was found. The others are data files, logs and a metadata dump that only contain the number, plus one set of AI-drafted notes on dimension formulas (unrelated). Nothing answers the question.

**Outcome.** No earlier answer to Zafrullah's question (Theorem A), and no earlier proof of Theorems B, C or D in full, was found in the sources listed. Parts were known and are credited below.

## What was already known

| Source | What it has | Overlap |
|---|---|---|
| Klawa, PhD thesis, George Mason University 2023, [doi:10.13021/mars/2492](https://doi.org/10.13021/mars/2492) (Chapters 1 and 4 read in full, the rest by statement) | Proposition 4.1.3, p. 54: "Let R be an almost locally factorial Krull domain. Then R is globally perinormal if and only if R has torsion divisor class group." | contains Lemma 5(2) of Part II, and the subcase of Theorems B and D where all local class groups are torsion. Theorem A and Theorem C are not there; p. 57 leaves the general question open |
| [Zafrullah](https://lohar.com/researchpdf/Flat%2004.pdf), "Zafrullah's flat (overring) problem", undated (the file was made in April 2022 and cites a 2022 paper; pp. 1, 2 and 9-12 read) | the question (p. 10); on pp. 1-2, that he had claimed the equivalence in a 1985 paper without a proof; Proposition 7: locally factorial Krull domains | subcase of the row above |
| Marks and Šťovíček, [arXiv:1605.04222](https://arxiv.org/abs/1605.04222) | Propositions 6.11 and 6.13 (any field); Example 6.14 (algebraically closed field), after Hellus and Stückrad | answers Epstein and Shapiro's Question 1 in substance: apply them to k[a,b,s,t] with a, b of degree 1, s, t of degree −1 and h = a²s + b²t, where h² = a²(hs) + b²(ht) |
| Angeleri Hügel, Marks, Šťovíček, Takahashi, Vitória, [arXiv:1807.01982](https://arxiv.org/abs/1807.01982) | Proposition 6.13: the same ring, k algebraically closed; Proposition 6.4 and Theorem 5.17: dimension two, normal G-rings | dimension two of Theorems B and D |
| Epstein and Shapiro, [arXiv:1501.03411](https://arxiv.org/abs/1501.03411) | Theorem 6.4: torsion class group implies globally perinormal; converse in dimension 1 | the "if" direction and dimension 1 |
| Wajnryb and Zaks, Glasgow Math. J. 12 (1971) | torsion class group implies every flat overring is a localization | the "if" direction |
| Heinzer, Mathematika 17 (1970), as cited in Klawa's thesis, p. 55 (not opened) | a 1-dimensional Prüfer domain, not Krull, with non-torsion class group and all overrings localizations | earlier example of the phenomenon outside Krull domains |
| Brenner, [math/0209298](https://arxiv.org/abs/math/0209298) (introduction and statements read) | normal schemes where every effective divisor in a class has affine complement | related; does not treat localizations |

## Searches made on 28 December 2026

| Where | Terms | Result |
|---|---|---|
| Web search | thesis title; both questions in other words; "f-qr" with 2025-2026 | no answer found |
| arXiv | listing for "perinormal"; full text of 2502.21020, 2601.09565 and 2611.14767 searched for perinormal, flat overring, torsion class group | nothing relevant |
| OpenAlex | 4 searches: perinormal; flat overring with Krull domain; flat epimorphism with universal localization; affine complement with torsion class group | no title settles it. Two result lists could be read only in part (display error, not repeated) |
| Semantic Scholar | papers citing 1807.01982 (18 titles) | no title settles it. Papers citing 1501.03411: refused that day (429); read on 29 December, see below |
| DataCite, Palomar, Hexagon | perinormal; "flat overring" (DataCite) | only known papers |
| Prove2Me, mathdiscoveries.org, one AI-result contents list | front page or contents list searched for the key words | nothing |
| GitHub | search narrowed on purpose. Repositories, issues and pull requests: 1501.03411, 1807.01982, "perinormal", "flat overring", "torsion divisor class group". Code: only the two paper numbers; the three broad terms were not code-searched | repositories and issues: answered, 51 hits. The search tool showed titles for most of them, not all; those shown look unrelated or only formalize general facts. Pull requests and issues opened: four (Flatness of going-down overrings of P-domains; a non-flat epimorphism review; a Prufer-domain overrings pull request; AI-drafted dimension notes): none treats class groups, global perinormality or Zafrullah's question. One pull request about "residue-pullback perinormality" could not be read (server error 502, four tries): not read; its title concerns a different notion. Code: see the notice at the top |
| Copies of public AI-result collections | key words, text files only | 15 collections read in full, 6 more in part: two hits, both unrelated |

## Not read or not checked

**Unread sources, the main weakness.** Each of these has not been read; it could word the question differently or answer it.
- Five papers on perinormality, known to us by title only: "Weak perinormality", "Relative perinormality and relative global perinormality in a new pullback construction and idealization", "Revisiting global perinormality in a generalized D + M construction", "Graded perinormality in graded pullbacks" and "Descent and ascent of perinormality in some ring extension settings".
- Papers citing Epstein and Shapiro, arXiv:1501.03411 (OpenAlex 13, Semantic Scholar 14), and papers citing Marks and Šťovíček, arXiv:1605.04222 (28 and 23): the lists were refused on 28 December and read by title on 29 December 2026. No title settles the question. Searched by key word, not read in full: arXiv:1511.03832, 1511.06473, 1609.09216, 2211.13412 and 2308.05299; "Perinormal polynomial domains" ([doi:10.24330/ieja.373657](https://doi.org/10.24330/ieja.373657)); "A Serre-type theorem for Krull domains" ([doi:10.24330/ieja.2034086](https://doi.org/10.24330/ieja.2034086)), which characterises Krull domains and does not treat flat overrings; an Indonesian survey of perinormal Krull domains ([doi:10.22146/jmt.47469](https://doi.org/10.22146/jmt.47469)), which gives the converse in dimension 1 only; and arXiv:2508.06458, 2510.03440 and 2009.03389 from the second list. No answer was seen.
- Klawa's AMS abstract 1163-13-957 (the site blocked automated access). The thesis is the later and fuller text; its Chapters 2 and 3 were read by statement only.
- Pages 3 to 8 of Zafrullah's note: searched for the word "Krull" only, and nothing there bears on the question.
- Heinzer's 1970 paper and Jouanolou's book, both quoted secondhand (from Klawa, and from Charles and Poonen).

**Not checked.**
- GitHub code for "perinormal", "flat overring" and "torsion divisor class group" (left out on purpose), and the one unreadable pull request named above.
- Conjectures.io (server error 522), zbMATH, MathSciNet, Google Scholar.
- Four more AI-result collections (three copies had no readable text, one was not reached), and the unread parts of the six named above as read in part.
