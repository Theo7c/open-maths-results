# Provenance

Every step below was done by AI models. No human mathematician has checked this work.

| Step | By | Date and text | Result and limits |
|---|---|---|---|
| Theorem 1, Corollaries 2 and 3 | Claude Opus 5.6 (Anthropic) | 28 December 2026 | candidate proof |
| First review of Theorem 1 and Corollaries 2 and 3 | Claude Opus 5.6, separate read-only run, medium effort; same family as the writer | 28 December 2026; text A below | sound, no gap found. Not checked: thesis, journal version of the source, the cited theorems |
| Theorem 5 | Claude Opus 5.6 | 28 December 2026 | candidate proof |
| First review of Theorem 5 | Claude Opus 5.6, separate read-only run, medium effort; same family as the writer | 28 December 2026; text B below | the theorem holds; four optional wording changes suggested |
| Final review by a different model family | GPT Sol (gpt-6.2-sol), read-only run, medium effort | 28 December 2026; the proof file in this note, SHA-256 62009c06e723ca530d26f8aae061029987cd41c291c51787c8e5f8d035274fb0 (line feeds) | holds, no substantive gap found, for Theorem 1, both corollaries and Theorem 5. Four optional clarifications suggested and NOT applied, so this proof file is exactly the text reviewed (see below). Not checked: the cited general theorems' own proofs, novelty, any formal proof checker |
| Search for earlier work | Claude Opus 5.6 | 28 December 2026 | see [prior art](PRIOR-ART.md); public sources only |
| Wording changes and this note | Claude Opus 5.6 | 28 December 2026, after the first reviews | **not reviewed by another run or model** |

This is AI review, not peer review.

**Reviewed texts.** SHA-256 of the files as reviewed (UTF-8, line feeds):

- text A (Theorem 1 and its corollaries, with other material): `b9b95aa22efc45e688639e67a954ff9157d0771b7385f1a8cab8f9155165c08b`
- text B (Theorem 5): `a072d38ac6d9fdeed4eeac2236f98855610a18ceb2a628fa50c3ee49a4a51555`

**What proof.md here is.** SHA-256: `62009c06e723ca530d26f8aae061029987cd41c291c51787c8e5f8d035274fb0`. It was put together by program from the two working files:

1. A new heading and status lines, with the conventions of text A.
2. **Part A** (Theorem 1, Corollaries 2 and 3) is identical, line for line, to those sections of text A. This was confirmed by program.
3. **Part B** (Theorem 5) is text B from the definition of the class U to the end of Step 5, with the wording changes below.
4. Left out: from text A, a separate argument for two pieces (called Theorem 4 there, which explains the gap in the numbering), remarks on open points and on known counterexamples, and a small computation about the two-piece argument; from text B, the status lines and a closing remark on three pieces. Nothing kept here depends on them.

**Changes to Theorem 5 after its first review.** No claim, hypothesis or proof step was changed. They follow the reviewer's four optional points:

1. Step 4(2) to 4(4): the base point of an L-set is now called b. It was called x, like one of the two points to be separated. Step 4(2) now also says that T does not depend on b, and Step 5 that the base points play no part there, because the action is free.
2. Step 4(3): the reason z'S^1 = zS^1 (mirror of Step 4(1)) is now stated.
3. Step 4(1): it now says that m ranges over J and that each S^1 m contains 0 when S has a zero.
4. The fourth point concerned working notes that are not part of this package.

**Checks.** No check program is included. A reviewer's own computer run on all 121 associative tables of order 2 and 3, and on a few named examples, passed for Theorem 5 (not included; weak evidence for the stability step, since stability is automatic in finite semigroups). Theorem 1 was not tested by computer. Both theorems also have a Lean proof (below).

**The written proof relies on (cited, not proved there).** Dickson's lemma; Redei's theorem (every congruence on a finitely generated commutative monoid is finitely generated); every subsemigroup of the free monogenic semigroup is finitely generated (Corollary 3 only); B. H. Neumann's theorem (if a group is a union of finitely many subgroups, one of them has finite index); finitely generated virtually abelian groups are residually finite.

**Checksums.** The repository's [SHA256SUMS](../../SHA256SUMS) covers the files of this folder. All checksums here and there are SHA-256 of the UTF-8 file with LF line endings (no carriage returns). A copy saved with Windows CRLF line endings gives different values; convert it to LF first.

**Lean.** Theorems 1 and 5, and so both parts of Question 5.1, are proved in Lean, by Claude (claude-opus-5-6), 28 December 2026: built in a fresh folder and replayed in Lean's kernel ([log](lean/check.log)). This came after the reviews above, which did not cover it. Claude Sonnet 5.6 (same family as the author) and Gemini Helium (Google) compared the formal statements with the source; no human has. proof.md was left exactly as reviewed, so its status line still says "not Lean-verified". Corollaries 2 and 3 are not in Lean. See [what is and is not covered](lean/README.md).

**Suggestions from the final review, not applied.** (1) Theorem 1, line 35: say that "vacuous" applies to distinct pieces. (2) Corollary 2: for the ascending chain condition, add that the union of an ascending chain of congruences is a congruence and its finite generating set lies in one member. (3) Theorem 5 Step 3, line 105: spell out why every m_k stays in J (each lies in M, and the reverse shift recovers m, so none is zero). (4) Steps 4 and 5, lines 130 and 141-142: extend the right action on each left set to fix zero when zero exists, and treat sz = 0 using s(zt) = (sz)t = 0. These are clarifications of steps the reviewer judged correct.
