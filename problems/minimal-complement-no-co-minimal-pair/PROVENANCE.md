# Provenance

Every step below was done by AI models. No human mathematician has checked this work.

| Step | By | Date and text | Result and limits |
|---|---|---|---|
| Proof and check program | Claude Opus 5.6 (Anthropic) | 28 December 2026 | candidate proof |
| First review | Claude Opus 5.6 (Anthropic), separate read-only run, medium effort; same family as the writer | 28 December 2026; the reviewed proof text identified below | sound, no gap found. Not checked: journal version of the source, unread 2025-26 papers, the check program |
| Final review | GPT Sol, gpt-6.2-sol (OpenAI), medium effort; different family | 28 December 2026; the reviewed proof text identified below | PASS, no mathematical gap found; statement matches Q3 in arXiv version 2; all cases of part 3 checked; program run once, passed. Not checked: journal wording of Q3; several recent papers seen as previews only |
| Search for earlier work | Claude Opus 5.6, three rounds and a short repeat for this note; the final reviewer also looked | 28 December 2026 | see [prior art](PRIOR-ART.md); public sources only |
| Lean proof | Claude Opus 5.6 (Anthropic) | 28 December 2026 | complete for the Theorem and the question; built in a fresh folder and replayed in Lean's kernel ([log](lean/check.log)) |
| Formal statements compared with the source | Claude Sonnet 5.6 (Anthropic, same family as the writer) and Gemini Helium (Google), medium effort | 28 December 2026 | both: match. No human has compared them |
| Comment fix and this note | Claude Opus 5.6 | 28 December 2026, after the final review | **not reviewed by another model** |

**Reviewed text.** Both reviewers read the same proof file on 28 December 2026. This is AI review, not peer review. SHA-256 of the files as reviewed (UTF-8, line feeds):

- proof: `d95ee29e1d0712ea1eb44893a3338fb883e99b999020cadc4257bf659d653d58`
- `check.py`: `d34ec654ee1bbfe609e7b0771e56cc14b610949dec4437b4358b8003f86ccdb5`

**Edits after the final review.** No claim, hypothesis, proof step or line of code changed.

1. `check.py`, comment at the top only: the final reviewer's optional point. It now treats parts 1 and 2 separately: part 1 uses odd and even witnesses and loses nothing by truncation; in part 2 truncation can lose only representations of even numbers, while the witnesses are odd. A program comparison confirmed that the code below the comment is identical to the reviewed file.
2. `proof.md`, status lines at the top reworded.
3. `proof.md`, section "Credit for parts 1 and 2" added at the end.
4. README.md, PROVENANCE.md, PRIOR-ART.md and SHA256SUMS were written for this note. PRIOR-ART.md was later extended with the GitHub code search result and the list of opened hits (unrelated hits are given as a count only); PROVENANCE.md with this list and the checksums above.
5. After the Lean proof was finished: the status lines of proof.md, the Lean notes in README.md and PRIOR-ART.md, and the "Lean" paragraph below.

**Comparison of proof.md with the reviewed proof, by program (28 December 2026).** The reviewed proof differs from the proof.md here only in the status lines at the top and the added credit section at the end. SHA-256 of the reviewed proof: `d95ee29e1d0712ea1eb44893a3338fb883e99b999020cadc4257bf659d653d58`. SHA-256 of proof.md here: `11f9c1252bd3d4cc87db1c135680fba40a9326dafc904a9ed923e2c673e801e2`. Precisely:

1. the two status lines at the top (lines 3 and 4) were replaced by four (lines 3 to 6);
2. seven lines were added at the end: a blank line and the section "Credit for parts 1 and 2".

To rebuild the reviewed file and check its SHA-256, delete those last seven lines of proof.md and replace lines 3 to 6 by:

```text
Scope label: candidate (claims a full resolution, answer YES, of the last co-minimal question in Section 6 of
Burcroff-Luntzlara, arXiv:2006.12481v2). Not yet independently reviewed.
```

Everything between them (conventions, Theorem, all three proofs, remarks) is identical line for line.

**Checks.** `check.py` was run once after the comment fix, on 28 December 2026 (17:38 UTC, Windows, Python 3.12.5): passed, exit code 0, output in `checks/check.out.txt`. The copy here is byte-identical to the one that was run. `check.py` does not test part 3.

**Checksums.** SHA256SUMS lists every file of this folder except itself. All checksums here and there are SHA-256 of the UTF-8 file with LF line endings (no carriage returns). A copy saved with Windows CRLF line endings gives different values; convert it to LF first.

**Relies on.** Nothing cited: all three parts are proved in proof.md from the definitions.

**Lean.** All three parts of the Theorem, and the question as worded in arXiv version 2, are proved in Lean, with some steps done differently. The Lean proof was finished after both reviews, which did not cover it. See [what is and is not covered](lean/README.md).
