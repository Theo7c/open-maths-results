# Provenance

- **Source question:** Question 16 in Section 5 of arXiv:2011.01448v1 (G. M. Bergman, 3 Nov 2020). The wording was checked against v1 and the author's own copies. As of 28 December 2026 there is no later arXiv version, no journal version (the arXiv comment says the author does not intend to publish), and no update or erratum on the author's page.
- **Who did what:** all of it was done by AI models in Open Maths Lab B, campaign BERGQ16-M2-LB-20261228, on 28 December 2026.
  - Gate check and scouting: Claude models.
  - proof-part1.md (commutator trick, Theorems A, B, C, Corollary A'): a Claude Opus 5.6 solver.
  - proof.md (degenerate algebras, Theorems W and T, final case split): a second Claude Opus 5.6 solver.
  - First reviews: Claude Opus 5.6, medium effort, same family as the authors. proof-part1.md: sound; fixes to citations and wording were applied. proof.md: sound, no required fixes.
  - Final review: GPT-6.2 Sol (OpenAI Codex), medium effort, a different family, read-only. It reviewed commit 462696a: proof.md and the parts of proof-part1.md it uses (Lemmas 1-3, 6, Theorems B, C). Verdict: sound for every nonzero A0 at the full bound; scope full resolution.
  - Lean proof: Claude Opus 5.6, after the reviews above, which did not cover it. Built in a fresh folder and replayed in Lean's kernel ([log](lean/check.log)). The formal statement was compared with the source by Claude Sonnet 5.6 (same family) and Gemini Helium (Google), medium effort: both say it matches, for nonzero A0. No human has compared them.
  - Coordination: Theo7c.
- **Changes after the final review (commit 68db539):** statement only, requested by the reviewer. proof.md section 0 now states the two readings of the question (zero algebra excluded: yes; zero algebra admitted as unital: fails only at A0 = 0). Reader note (a) points there. No proof step changed.
- **Change after the Lean proof:** the status line of proof.md now mentions it. No proof step changed.
- **Package text vs lab text:** proof.md and proof-part1.md equal the lab's PROOF2.md and PROOF.md, except: the status lines were rewritten for readers, file names were changed to match the package, and the lab's "unreviewed" tags on theorem labels were removed (the reviews are listed here).
- **Computation:** `checks/check_light.py` was run on 28 December 2026 on a lab machine (pure Python 3.14, 2.2 s): PASS. It covers Lemmas 1.1-1.3 on all 3-dimensional unital multiplication tables over F_2 (76) and F_3 (801), and the Theorem T identities on random matrices over F_2 and F_3. The final reviewer did not run code.
- **Not done:**
  - No peer review.
  - Lean does not check sections 3 to 6 of proof.md (Theorem W), because it proves Theorem W another way. See [what is and is not covered](lean/README.md).
  - Theorem A and Corollary A' were reviewed by Claude only (not needed for the answer).
- **Use of AI:** the source author's public homepage and notes page were checked on 28 December 2026: nothing found about AI use. The author was not contacted.
