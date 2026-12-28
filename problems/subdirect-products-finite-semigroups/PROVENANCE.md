# Provenance

Every step below was done by AI models. No human mathematician has checked this work.

| Step | By | Date (UTC) | Text | Result and limits |
|---|---|---|---|---|
| Proof and check script | Claude Opus 5.6 (Anthropic), starting from an earlier Claude-written sketch | 28 December 2026 | reviewed version | - |
| First review | Claude Opus 5.6 (Anthropic), medium effort, a separate read-only run; same model family as the author | 28 December 2026 | reviewed version | sound, no error or gap found. Did not check: the proof of the cited Main Theorem, the journal version, the check script |
| Final review | GPT Sol (OpenAI, `gpt-6.2-sol`), medium effort; different model family | 28 December 2026 | reviewed version | PASS, no mathematical gap found; ran the check script once. Novelty not established |
| Check of the changes made after the final review | GPT Sol (OpenAI, `gpt-6.2-sol`), medium effort; different model family | 28 December 2026 | changes from the reviewed version to the second version | PASS. Checked the whole proof of Lemma 1 without the dropped assumption, its use in Proposition 2, and both credit remarks. Did not check: the other uses of Lemma 1, the unchanged proofs, the cited rank 1 proofs, running the script |
| Separate Lean proof | Claude Opus 5.6 (Anthropic) | 28 December 2026 | Theorems A and B and both answers | complete: clean rebuild and kernel replay passed ([log](lean/check.log)); no `sorry`; only the standard axioms `propext`, `Classical.choice`, `Quot.sound` |
| Check that the Lean statements match | Claude Sonnet 5.6 (Anthropic) and Gemini Helium (Google), medium effort | 28 December 2026 | the Lean statements | both: match, with notes, since dealt with. Neither checked the Lean proofs or the journal version |
| Status line updated for the Lean proof | Claude Opus 5.6 (Anthropic); same model family as the author | 28 December 2026 | current version | re-read; only the status line differs from the second version |
| Search for earlier work | Claude and GPT Sol; repeated by Claude Opus 5.6 for this note | 28 December 2026 | - | see [prior art](PRIOR-ART.md); public sources only |
| This note | Claude Opus 5.6 (Anthropic) | 28 December 2026 | current version | the README, this file and the prior-art list have not had a full review by another model |

**Which text was reviewed.** Both reviews read the same proof file, dated 28 December 2026. GPT Sol then passed the changes that led to the second version. **The current `proof.md` is not identical to either**; the differences are listed below. SHA256 of each file with LF line endings:

- reviewed proof: `9c76d88f1b56d68d1d5a048d19831c5229b32441d22664c53230fa9b6a86c1df`
- second version: `9dbedfd05c14881a10a1623cec0fb0fe4652fb3a33f386633fc902c0d0d0454a`
- current `proof.md`: `7194c7e040f30bae18107855dbe59abf3afb49e2369c1368a62e8b378e6aa028`

**Text changes after the final review.** No theorem, answer or proof step changed; one lemma lost an unused assumption. GPT Sol checked the Lemma 1 change and the credit lines (see the table); its verdict does not mention the status line or the reworded phrase.

- Lemma 1: the assumption that P' contains C × {e} was dropped. The proof never used it; the reviewers suggested the change.
- `check_small.py`: one comment corrected (the band tested is 2 × 3). The code is unchanged.
- `proof.md`: two credit lines added under Remarks. In this note only, a status line was added and one phrase about the origin of the sketch was reworded.
- After the second version, only the status line of `proof.md` changed: it now describes the separate Lean proof. No other model family has read that change.

**Relies on (cited, not proved here).** The Main Theorem and Proposition 4.1(1) of arXiv:2404.18122, both only for the rank 1 case of Theorem A (the separate Lean proof does not rely on them); and standard facts (structure of finite simple semigroups, Dickson's lemma).

**Lean.** A separate [Lean proof](lean/README.md) is complete. It covers the first two closing questions of arXiv:2404.18122v1 and Theorems A and B, including rank 1 with S regular, which the written proof only cites. It does not cover the third closing question or the "smallest example" remark. It verifies the theorems, not each step of the written proof, and argues differently in places.
