# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic), claude-opus-5-6 | - |
| First review | Claude (Anthropic), claude-opus-5-6, same family as the author | holds; it did not run the program |
| Final review | GPT 6.2 Sol (OpenAI), Codex gpt-6.2-sol, medium, 28 December 2026 | full resolution; every claim holds; asked for clearer wording in Lemma 2 and two corrected background citations. It ran check.py, which passed. It did not check novelty or the journal version |
| Lean proof | Claude (Anthropic), claude-opus-5-6, 28 December 2026 | complete for the Theorem and the question; built in a fresh folder and replayed in Lean's kernel ([log](lean/check.log)) |
| Formal statements compared with the source | Claude Sonnet 5.6 (Anthropic, same family as the author) and Gemini Helium (Google), medium, 28 December 2026 | both: match. No human has compared them |
| This package and the search for earlier work | Claude (Anthropic), claude-opus-5-6 | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** None of these was checked by another model family.

1. After the final review (by Claude): in Lemma 2, the words "so the u_i-v_i matching is perfect" and the sentence giving the exact test "y with bijection s kills T iff |s(S) u (T n im s)| >= 3" with the case where S misses the domain of s. The two background citations are not in the proof itself.
2. For this package (by Claude), no mathematical step changed:
   - the status line was replaced, and says that for large a the answer also follows from Hu and Li's method;
   - the definitions, given before by reference to the source, are written out, and "kills" is explained;
   - "Question `ques: Erdos2`" became "Question 4 of arXiv 1910.03416v4";
   - the note "(final-review fix)" was removed from Lemma 2;
   - the citation for chi_DP(C_n) = 3 now names the place in the source;
   - `check.py` became `checks/check.py`.
3. After the Lean proof was finished (by Claude): the status line of proof.md now mentions it.

The comparison with Hu-Li and Gu-Xu in the prior-art file was written after both reviews. A second Claude run checked the Hu-Li part and its corrections were applied; no other model family has checked it.

**Checks.** `check.py` is byte-identical to the file the final reviewer ran. Both programs were run for this package on a second computer and passed. `related_gadgets.py` found no colouring for any of the three covers: prism 0 of 144 choices, 8-vertex graph 0 of 2916, wheel 0 of 288. One control in it that could never fail was deleted after that run and its opening comment was reworded; the covers and the test are unchanged. The version here was run again on 28 December 2026, with the same three results.

**The written proof relies on (cited, not proved there).** chi_DP(C_n) = 3 for n ≥ 3, quoted from the Introduction of arXiv:1910.03416v4; used only for a ≤ 2, and not used by the Lean proof. The counterexamples for a ≥ 3 rely on nothing cited.

**Lean.** The Theorem and the answer to Question 4 are proved in Lean, with the case a = 2 done differently. The Lean proof was finished after both reviews, which did not cover it. The comparison with other papers in the prior-art file is not in Lean. See [what is and is not covered](lean/README.md).
