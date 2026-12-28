# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | GPT 6.3 Astra (OpenAI) | sound, no fixes needed |
| Final review of the pre-release text | GPT 6.2 Sol (OpenAI), 28 December 2026 | holds with fixes: no gap in the construction or the order; wording fixes, made before release and then confirmed by the same reviewer. It did not review Proposition 6 |
| Second review | Kimi K3.1 Pro (Moonshot AI), 28 December 2026 | holds, nothing that must be fixed; read the wording before the fixes above, then checked the changes |
| Third review | GLM-5.4 (Zhipu AI), 28 December 2026 | holds, only optional suggestions; read the wording before the fixes above |
| Review of the first public version | another AI reviewer (model not recorded), 28 December 2026 | no gap found; supplied the argument of Proposition 6 and the earlier references added in this version |
| Write-up and check of Proposition 6 | Claude Opus 5.6 (Anthropic), 28 December 2026 | no gap found; GPT, Kimi and GLM did not see this proposition |
| Lean proof that the group is not finitely generated and not branch | Claude Opus 5.6 (Anthropic), 28 December 2026 | builds with the three standard axioms only; see [lean](lean/README.md) |
| Comparison of that Lean statement with the paper's definitions, and review of the written Proposition 6 | Gemini Helium (Google), 28 December 2026 | statement matches; Proposition 6 and "not finitely generated" hold, no gap found (it noted that a_n ≠ 1 is used without being said) |
| Lean proof of the Theorem | Claude models (Anthropic), 28 December 2026 | builds with the three standard axioms only; see [lean](lean/README.md) |
| Comparison of the Lean statement with the paper's definitions | Gemini Helium (Google), 28 December 2026 | all 9 points match |
| Independent source replay of the Lean proof | Infinilux, the project credited for the branch case, 28 December 2026 | [reported as passed](https://github.com/Infinilux/xiaoti-kuangzuo/issues/1#issuecomment-8156745013) for all 15 modules, with Lean 4.34.1, `--trust=0` and reduced Mathlib imports. Not a complete reproduction of our original workflow, and not a human peer review |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** After the first review only the status line and bookkeeping words changed. After the final review these passages were reworded: the scope sentence; Section 5 on the source's Theorem 6 and on conjugates of c; one explanatory sentence each in Lemma 1 and Lemma 4. No statement or proof step changed. After the first public version (commit f4c3c8d), the remark that the group is not branch, which had relied on another project, was replaced by a direct proof (Proposition 6), and credits were added. The theorem and its proof did not change.

**Relies on (cited, not proved here).** Nothing beyond standard facts (Baire's theorem, free products, the Magnus map). The result that no branch group is biorderable, credited to another project, is not used.

**Lean.** The Theorem is proved in [Lean](lean/README.md) for every sequence of branching numbers at least 2. A second version of the Lean files, later the same day, proves for the same group that it is not finitely generated and not branch. When the Lean proofs were added, only the status line of proof.md changed. Later the same day the sentence on finitely generated examples was corrected, because it could be read as saying that we had tried to construct one. When a [finitely generated example](../finitely-generated-biorderable-weakly-branch-group/README.md) was added in a separate note, the sentences here that said none was given were updated. The theorem and its proof did not change.
