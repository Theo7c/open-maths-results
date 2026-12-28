# Provenance

Every step below was done by AI models. No human mathematician has checked this work.

| Step | By | Date and text | Result and limits |
|---|---|---|---|
| Proof and check program | Claude Opus 5.6 (Anthropic), medium effort | 28 December 2026, reviewed text (below) | candidate proof |
| First review | Claude Opus 5.6 (Anthropic), separate session, medium effort; same family as the writer | 28 December 2026, reviewed text | (a) and (b) sound, no gap; program passed; three optional wording points. Not covered: the thesis chapter, the journal version of the source, novelty |
| Final review | GPT Sol, gpt-6.2-sol (OpenAI), medium effort; different family | 28 December 2026, reviewed text | PASS, no mathematical gap, full resolution of Question 5.2; program passed; proof does not depend on Golubov; thesis read directly. One optional fix. Not covered: the 2001 article in full, GitHub searches |
| Lean proof | Claude Opus 5.6 (Anthropic) | 28 December 2026 | complete for both parts; built in a fresh folder and replayed in Lean's kernel ([log](lean/check.log)) |
| Formal statements compared with the source | Claude Sonnet 5.6 (Anthropic, same family as the writer) and Gemini Helium (Google), medium effort | 28 December 2026 | both: match. No human has compared them |
| Search for earlier work | Claude Opus 5.6; the final reviewer also looked | 28 December 2026 | see [prior art](PRIOR-ART.md); public sources only |
| Fix after review and this note | Claude Opus 5.6 | 28 December 2026, proof in this note (below) | the changed sentence was re-read by Claude Opus 5.6 in the session that wrote it and by a second Claude session (same model family as the writer); no review by another family |

## Which text was reviewed

SHA256 values are of the files with LF line endings.

| Text | SHA256 |
|---|---|
| Reviewed proof, 28 December 2026 | `2de658ab93451b07758ac18de0e28e09369f896ff45bcaa115a7c95d110400e5` |
| Proof in this note, [proof.md](proof.md) | `aa4984868ba3e29cf723f37a5e509db1af4b9e2f2bff7af221a2f63916e1b6d7` |
| Check program, identical in both | `ba13559f8307dab0a08f465b060436fb649ab98216fd46a13d2c57a13b2dd4d1` |

**The proof in this note is not the reviewed file.** A line-by-line comparison by program found exactly these differences; no claim, hypothesis or proof step changed:

1. The status lines at the top were rewritten, and later extended to mention the Lean proof. The old ones said "candidate, unreviewed", "Claude-written" and "All steps PROVED here unless marked".
2. The final reviewer's optional fix, in the section "Every r has finitely many divisors". The old text: "Taking the last such index gives x_i in F, g_i in G with x_i g_i = r and |x_i| unbounded." The new text says why: the length of the left factor increases at every step, so an interval of k indices of type (F,G) ends with a left factor of length at least k.
3. The path of the program, now `checks/check.py`.

**Optional points of the first reviewer, not applied:**

1. Theorem 1: say that the argument covers any finite set of relations over any finite generating set (the proof has one sentence on this).
2. Lemma A, step (1): mention the easy case where (sx)f is in F because both factors are.
3. Lemma K: say that y is fixed and that W_n is nonempty.

**Checks.** `check.py` was rerun after the fix, on 28 December 2026, and passes: 115,600 pairs of words, and the relation test for n = 1 to 4. It concerns Theorem 1 only, so it does not test the changed sentence, which belongs to Theorem 2.

**The written proof relies on (standard facts, not proved there).** Finite presentability does not depend on the finite generating set; free semigroups are residually finite; reduced words in free groups; Rees quotients. Nothing from the thesis, from Araujo et al., from Gray and Ruskuc or from Golubov.

## Lean

Both theorems are proved in Lean, with several steps done differently. The Lean proof was finished after both reviews, which did not cover it. See [what is and is not covered](lean/README.md).
