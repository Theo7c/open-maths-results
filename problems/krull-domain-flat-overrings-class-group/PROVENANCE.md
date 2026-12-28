# Provenance

Every step below was done by AI models. No human mathematician has checked this work.

| Step | By | Result and limits |
|---|---|---|
| Proofs, Part I (Theorems A, B) and Part II (Theorems C, D), and the script | Claude Opus 5.6 (Anthropic) | written 28 December 2026 |
| First review of Part I | Claude Opus 5.6, separate session (same model family as the author) | 28 December 2026; read the reviewed text of Part I (below); no gap found; script read, not run |
| First review of Part II | Claude Opus 5.6, separate session (same model family as the author) | 28 December 2026; read the reviewed text of Part II (below); no gap found; no script run |
| Final review of both parts | GPT Sol, gpt-6.2-sol (OpenAI) | 28 December 2026; read the reviewed text of both parts (below); PASS on correctness, no blocking gap; script run once, passed; two explanatory remarks to repair |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md) |
| Script rerun | Claude Opus 5.6 | 28 December 2026, passed: [output](checks/OUTPUT.md) |
| Write-up fixes and this note | Claude Opus 5.6 | 28 December 2026 |
| Consistency check of the edited proofs against the reviewed text | Claude, fresh session (same model family as the author) | 28 December 2026; PASS, no new gap, no theorem or hypothesis changed; three credit and wording points, applied afterwards. It read the two edited proof texts before they were joined, not the files of this note |

This is AI review, not peer review.

## Which text was reviewed

All three reviews read the same text of 28 December 2026, then in two files. SHA-256, computed with LF line endings:

| Reviewed file | SHA-256 |
|---|---|
| Part I (Theorems A, B) | `27e4a2d4fa3c8fda5bcea7d5ffc478cebde6cd4c6698a0618bb19d96a54a98a1` |
| Part II (Theorems C, D) | `854a0c65a4388df9f12b224c4fe9c899f0f09153bc5f5f87a8c0faf348f3c3b7` |

**The proof in this note is not that text.** It was edited afterwards, as listed below. No theorem, lemma or hypothesis changed. The files of this note, also with LF line endings:

| File of this note | SHA-256 |
|---|---|
| `proof.md` (both parts joined) | `0c9e1b7608ed29609b2f64f419484c44e8bf5fd2ac523c2b292cb54ca754d800` |
| `checks/check.py` (same code as reviewed; only its opening comment differs) | `3330cc394abce43f57731825ea7802977397f06182e56796f45b736bcb155cd9` |

The text after the wording check below had the SHA-256 `0d9bada93686b467304c4d88c2081298ec56d87510ddd24feb7a9c3b0a3c26cc`. Since then only the status note at the top of `proof.md` changed, and backslashes were added so that formulas display correctly.

### Wording check after the edits

GPT Sol (gpt-6.2-sol, read-only, 28 December 2026) read all 21 changes and the added arguments: HOLDS WITH FIXES. It found no gap in the added arguments. Its four wording fixes were applied afterwards (header sentence on Theorems A-D, the degree-zero part of T^0[1/u] in the A5 remark, "dimension two for normal G-rings", and the exact reading of the dimension-at-most-3 statement). It did not reread the cited works or rerun any search. This is AI review, not peer review.

### Arguments added after the final review

They were not in the text of the final review. The consistency check read them, and so did the later GPT Sol wording check.
- Part I, remark after A5: why Cl(R_m) = Z. This is a sharper side statement than the reviewed one. The final reviewer asked for the explanation.
- Part I, (C2): a short proof next to the citation.
- Part I, Lemma 2: T^n is a UFD by induction on n.
- Part I, Lemma 5: H does not contain φ(X').
- Part I, proof of Theorem B: A may be taken to be a domain.
- Part II, cited statements: why a quasi-affine Noetherian scheme with vanishing cohomology is affine.
- Part II, Lemma 2(ii): C_j denotes the strict transform after each blow-up.
- Part II, Lemma 4: U_P is the whole ring at all other points.
- Part II, "Why the base locus is harmless": at least two distinct closed points are needed; Stein factorization gives connectedness. The final reviewer asked for this.

### Other changes after the final review

- Credits: Zafrullah, Klawa's thesis, Marks and Šťovíček, and the cases of Theorem B known before.
- Theorem numbers of cited papers, and "k algebraically closed" added where arXiv:1807.01982, Proposition 6.13 is cited.
- The two files were joined, with a new status note and headings; working notes and internal labels were removed.

**Relies on (cited, not proved here).** Epstein-Shapiro (criterion, torsion case, dimension 1); Yoshida (also proved briefly in the text) and Richman; Bertini theorems of Jouanolou, Charles-Poonen and Poonen; resolution of singularities by Temkin and by Cossart-Piltant; arXiv:1807.01982 for dimension 2. Jouanolou's Théorème 6.3 was not opened: it is quoted secondhand from Charles-Poonen, arXiv:1311.4960. Richman's theorem was read as quoted in Klawa's thesis (Theorem 1.1.4).

**Lean.** Theorem A is proved in Lean, by Claude (claude-opus-5-6), 28 December 2026: built in a fresh folder and replayed in Lean's kernel ([log](lean/check.log)). It was made from an earlier version of the text and does not rely on the results cited above. Claude Sonnet 5.6 (same family as the author) and Gemini Helium (Google) compared the formal statement with the source; no human has. Theorems B, C and D are not in Lean. See [what is and is not covered](lean/README.md).
