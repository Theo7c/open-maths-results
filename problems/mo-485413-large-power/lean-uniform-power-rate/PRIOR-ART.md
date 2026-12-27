# Earlier work and overlap

Checked 27 December 2026. **A limited search of public sources, not a novelty or priority claim.**

| Source | What it gives | Same as this theorem? |
|---|---|---|
| [MathOverflow 485413](https://mathoverflow.net/questions/485413) (Yaroslav Bulatov) | the motivating question, with experiments; no answer posted as of the check | No |
| Registry problem `mo-485413-large-power` | asks whether lim_d limsup_s P(failure at s) = 0 | No. It is a corollary here |
| [PR 375137](https://github.com/lefttosolve2/open-math-agents/pull/375137) (@pankajarm), [PR 373732](https://github.com/lefttosolve2/open-math-agents/pull/373732) (@mjkang-estrella) | independent Lean proofs of that limit, both merged | No. For fixed d they concern large s only, and the final theorem has no rate |
| [Issue 182404](https://github.com/lefttosolve2/open-math-agents/issues/182404) | fixed d, s → ∞: the failure probability stays positive for d ≥ 3 | No |
| Our [sharp rate note](https://github.com/Theo7c/open-maths-results/blob/main/problems/mo-485413-large-power/sharp-rate.md), Lean-verified | d·F(d) → 0.1042934…, where F(d) = limsup_s P(failure at s); so c/d ≤ F(d) ≤ C/d for d ≥ 3 | No. There s → ∞ comes first, one power at a time |
| Our [simultaneous power rate note](https://github.com/Theo7c/open-maths-results/blob/main/problems/mo-485413-large-power/uniform-power-rate.md) | the same bound, for large d, **on paper only** | **Same mathematical result.** New here: the Lean proof |
| Beenakker, [arXiv 2501.11085](https://arxiv.org/abs/2501.11085) | singular-value moments of related products | No |
| Hansen and Hochstenbach, [arXiv 2601.07498](https://arxiv.org/abs/2601.07498) | spectra of Kaczmarz iteration matrices, not this random model | No |

**Conclusion.** The theorem is not new relative to our own public note. The package upgrades that note's upper bound from "paper only" to "verified in Lean". It is not implied by the sharp rate theorem or by the registry's proofs, because those do not control all s ≥ 2 on one sample.

**Searched.** Registry issues and pull requests by problem number, name and topic; the registry's current proof file; general web searches on products of random projections, trace inequalities, Kaczmarz sweeps and powers of non-normal random matrices. The two arXiv papers were checked at abstract level only. MathSciNet and zbMATH were not searched.
