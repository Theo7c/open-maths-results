# A Krull domain with class group Z in which every flat overring is a localization

*Work in progress. AI-written and AI-reviewed; not peer reviewed; novelty not established. Theorem A is [Lean-verified](lean/README.md); Theorems B, C and D are not. No human has checked the proofs, or that the Lean statement matches the question. 28 December 2026. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md).*

## The published questions

A Krull domain has a divisor class group, which measures how far it is from unique factorisation. If that group is torsion (every element has finite order), then every flat overring is a localization, that is, it comes from simply inverting some elements. Is the reverse true?

- M. Zafrullah, ["Zafrullah's flat (overring) problem"](https://lohar.com/researchpdf/Flat%2004.pdf), p. 10: "If a Krull domain D has f-qr, must D have torsion divisor class group?" ("f-qr" means that every flat overring of D is a quotient ring, i.e. a localization, of D.) The note is undated. Its file was made in April 2022 and it cites a 2022 paper, so it is later than Epstein and Shapiro's.
- N. Epstein and J. Shapiro, [arXiv:1501.03411v4](https://arxiv.org/abs/1501.03411), Question 1: "Let k be a field, and let X, Y, Z, W be indeterminates over that field. Is the normal hypersurface R = k[X, Y, Z, W]/(XW − YZ) globally perinormal or not? Note that its divisor class group is well-known to be infinite cyclic [Fos73, Proposition 14.8]. If "yes", this answer would mean that the converse to Theorem 6.4(1) is false in dimension 3. If "no", this answer would provide evidence that the converse may be true."

"Globally perinormal" means that every overring satisfying going-down is a localization. For Krull domains this is the same as f-qr.

## What is claimed

- **Theorem A: full resolution of Zafrullah's question for Krull domains. The answer is no.** Over every field there is a Krull domain with class group Z in which every flat overring is a localization. So the converse to Epstein and Shapiro's Theorem 6.4(1), taken for all Krull domains, is false. The example is not Noetherian. Klawa's 2023 thesis still treats this question as open (pp. 53 and 57).
- **Theorem B: partial result for the Noetherian converse.** For a normal domain that is a localization of a finitely generated algebra over a field (any field), globally perinormal is equivalent to torsion class group.
- **Theorems C and D and their corollary: partial results for the Noetherian converse.** The same equivalence holds for excellent normal domains containing the rational numbers; for normal domains obtained by localizing a finitely generated Z-algebra domain A with dim A at most 3; and for excellent normal local domains of dimension 3 with perfect residue field.

## What is not claimed

**The general Noetherian converse stays open.** Not covered, for example: excellent normal local domains of dimension 4 or more with residue characteristic p that are not of the type in Theorem B, dimension 3 with imperfect residue field, and non-excellent domains.

No novelty is claimed for:
- Lemma 5(2) of Part II, and the cases of Theorems B and D where all local class groups are torsion (Klawa, thesis, Proposition 4.1.3, p. 54);
- Epstein and Shapiro's Question 1. Theorem B gives the answer "not globally perinormal" over every field, but that already follows from Marks and Šťovíček, arXiv:1605.04222, Propositions 6.11 and 6.13;
- dimension 1 (Epstein and Shapiro) and dimension two for normal G-rings (arXiv:1807.01982).

## Weaknesses

1. **Unread sources.** Six papers on perinormality and Krull domains, known to us by title only: "Weak perinormality", "Relative perinormality and relative global perinormality in a new pullback construction and idealization", "Revisiting global perinormality in a generalized D + M construction", "Graded perinormality in graded pullbacks", "Descent and ascent of perinormality in some ring extension settings" and "A Serre-type theorem for Krull domains". Each of them has not been read; it could word the question differently or answer it. The same holds for papers citing Epstein and Shapiro or Marks and Šťovíček, whose lists could not be read. Details: [prior art](PRIOR-ART.md).
2. The search for earlier work was limited: GitHub code was searched only for two arXiv numbers, not for the key words.
3. Only AI models have checked the written proofs. The short arguments added after the final review were read in a later wording check, and four small wording fixes made after that check were not reviewed again ([provenance](PROVENANCE.md)).
4. Two theorems are quoted secondhand: Jouanolou's Bertini theorem (from Charles and Poonen) and Richman's theorem on flat overrings (from Klawa's thesis).

## Files

- [proof.md](proof.md): full proofs. Part I has Theorems A and B, Part II has Theorems C and D.
- [lean/](lean/README.md): Lean proof of Theorem A, with what it does not cover.
- `checks/`: a small sanity script for three sample steps of the construction in Theorem A (`python check.py`, needs sympy; a few seconds) and its [result](checks/OUTPUT.md). It is not part of the proof.

## Background and credit

- **Zafrullah**: the question for all Krull domains, and Proposition 7 of the same note (the converse holds for locally factorial Krull domains).
- **H. Klawa**, PhD thesis "Globally Perinormal Domains and Graded Perinormality", George Mason University 2023, [doi:10.13021/mars/2492](https://doi.org/10.13021/mars/2492): Proposition 4.1.3 (p. 54) proves the converse for almost locally factorial Krull domains. It contains our Lemma 5(2). Page 57 still treats the general Krull question as open.
- **F. Marks and J. Šťovíček**, [arXiv:1605.04222](https://arxiv.org/abs/1605.04222): Propositions 6.11 and 6.13, over any field, give flat overrings of k[X,Y,Z,W]/(XW − YZ) that are not localizations; Example 6.14 writes one out for k algebraically closed and credits Hellus and Stückrad. Combined with Epstein and Shapiro's criterion this already answers Question 1, although perinormality is not mentioned there.
- **L. Angeleri Hügel, F. Marks, J. Šťovíček, R. Takahashi and J. Vitória**, [arXiv:1807.01982](https://arxiv.org/abs/1807.01982): Proposition 6.13 describes all cases for that ring when k is algebraically closed; Proposition 6.4 and Theorem 5.17 settle dimension 2 for normal G-rings.
- **Epstein and Shapiro**: the notion, the criterion, and dimension 1.
