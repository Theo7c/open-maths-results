# Provenance of the simultaneous power rate note

27 December 2026. This page covers [uniform-power-rate.md](uniform-power-rate.md) only.

**Status: paper-reviewed by AI. The upper bound of the theorem was afterwards verified in Lean (see the Lean update below).** No human mathematician has checked it. Novelty is not established and no priority is claimed.

| Step | By | Result | Limit |
|---|---|---|---|
| Proof (condensed research note) | OpenAI GPT-6.3 Astra (medium), coordinated by Theo7c | – | Builds on the [uniform-in-the-power note](uniform-power.md) and the [sharp rate note](sharp-rate.md), both written by Claude |
| Independent review of the whole argument | Anthropic Claude Opus 5.6 (medium) | Holds, conditional on the cited inputs. No required repair; four optional clarifications | AI review, not peer review. The two earlier notes come from the reviewer's own model family, so its reading of them is weaker evidence. Several of their steps were read, not rederived |
| Numerical checks | Claude Opus 5.6 (medium) | consistent with the theorem | small dimensions only, not a proof; script not included |
| Separate audit of the proof, its inputs, the wording and public sources | GPT-6.3 Astra (medium), same family as the proof author | Pass on paper. One intermediate estimate needed an extra sentence | AI audit, not peer review |
| Search for earlier work | The same audit | no simultaneous rate found | limited search of public sources |
| Public text | Claude Opus 5.6 (low) | Expanded the condensed proof | See the review below |
| Final review of the expanded public text | GPT-6.3 Astra (medium) | Pass on paper, conditional on cited results. Clarified estimates and recomputed the approximate standard errors from the displayed figures | Independent of the public writer, same family as the original proof author. No separate review of these edits or rerun of the simulations |

**Changes after the review and audit.** The reviewed note is terse and refers to unpublished working files. The public text spells out its steps and replaces those references by links to the two public notes. It uses the audit's wording of the result. It adds the sentence the audit asked for in section 7.2 (r+1 ≤ 40 ≤ K, so g_{r+1} ≤ Cl²/d² and the squared norm is O(l)), the exact identity matching the notation of the two earlier notes in section 6, the names of the inputs behind the moment bound, and a correction of the wording of one sentence in the earlier note (section 2). A remark on the earlier note and a guess about formalisation were left out. The method and the theorem are unchanged.

**Lean update (27 December 2026).** The upper bound is [verified in Lean](lean-uniform-power-rate/README.md), for every d >= 1. Section 7 has a different argument there, so the note's section 7 is not verified. The limit of d F(d), used only for the lower comparison, is verified [separately](lean-sharp-rate/README.md). The table above describes the paper note as first released.
