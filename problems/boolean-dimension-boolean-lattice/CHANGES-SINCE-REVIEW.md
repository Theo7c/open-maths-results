# Changes since the frozen text

Compared: the text frozen on 28 December 2026, SHA256 2e11209fe2f419acaf140e5141281f6f3b44fa3496f31b7e5fe0b5d34c689a75 (LF line endings), against `proof.md` here. proof.md was built from that text by program; a line-by-line comparison shows no differences other than rows 1-11. **No statement, proof, constant or label in §7 or §8 was changed.** The cross-family final review (GPT 6.2 Sol) read proof.md as of rows 1-9 and found it holds; row 10 lists its requested fixes, and row 11 a later change to the status line, both made afterwards.

| # | Place | Change | Kind |
|---|---|---|---|
| 1 | Top | Title "BDIM working notes (…)" replaced by a descriptive title, a status line and a line on labels and section numbers | wording |
| 2 | §1, §2, §4, §5 | Left out: how the 5n/6 bound is built, rank reformulation, threshold realizers, dead ends. Theorem 7.1 does not use them | wording (omission) |
| 3 | §3 heading | "(PROVED; consequences labelled)" is now "(PROVED)", because the consequences are left out | wording |
| 4 | §3, bullets after Lemma 3.1 | Left out: the conditional consequence (replaced by §7), the literature gap note (out of date after §6) and two heuristic routes to n/log n. Lemma 3.1 and its proof are word for word | wording (omission) |
| 5 | "Round 2" divider before §6 | Left out | wording (omission) |
| 6 | §6 | Only the CLV item is kept, word for word. The survey and web-search items are covered in PRIOR-ART.md | wording (omission) |
| 7 | §7, credit paragraph | "Credit and scope (first-review fixes, applied by …, 28 Dec)." is now "Credit and scope." | wording |
| 8 | §8, end | Added: the release rerun result (passed, same figures) | wording |
| 9 | §7, credit paragraph | The sentence citing Stabbing Planes and real communication "not read here" is replaced by: Gröger-Turán 1991 credited according to the Werby note (unread); Stabbing Planes Thm 20 stated (read: about n^(1/5), weaker than linear); real-communication literature listed as not read; noted that Werby cites Gröger-Turán from its 1990 preliminary report (UIC Report No. 44). See below | wording (credit) |
| 10 | §3 proof; §7 Remark (a); §8 rerun line; README; §7 credit; PRIOR-ART row 13 | After the final review, as it asked: the strict GT bit and its complement made explicit; a sentence on adaptivity (fixed transcript per rectangle); "1-area 3^6" became "3^6 entries covered by 1-rectangles"; "Our part" rephrased as what the note presents; Gröger-Turán: the 1990 report version read by the final reviewer (not by us) is cited. Checked against the review only, not re-reviewed | wording |
| 11 | Status line | "not Lean-verified" is replaced by a link to the Lean proof, which was finished after the reviews | wording |

Argument changes: **none.**

`checks/area_check.py` is an exact copy of the script frozen with that text. The authors' B_6 orders file is not included (licence); take `orders.in` from the arXiv source of 2307.16671v2. "Notes section 7" in the script means proof.md §7.

**Found after the freeze, then put into proof.md §7.** The frozen §7 said the Stabbing Planes paper was "not read here". While packaging, the statement of its Theorem 20 and the text around it were read (see PRIOR-ART.md), and §7 now states it: about n^(1/5), with CLV's Ω(n/log² n), both weaker than linear. Also found: Gröger and Turán (ICALP 1991) had the four-rectangle split and linear bounds for inner product before CLV, according to a December 2026 note by T. Werby; §7 now credits this, marked as unread. At first we found no open copy of Gröger-Turán (OpenAlex lists the proceedings paper as closed access); a September 1990 report version, hosted by G. Turán, was found later by the final reviewer (row 10). Wording only; no step of the proof changed.
