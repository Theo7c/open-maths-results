# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | on paper |
| First review | Claude Opus 5.6 (Anthropic), same family as the author | holds, given the cited theorems. It asked for a direct check of the hypotheses of the Dickson-Heydenreich theorem, since added (proof.md, section 6) |
| Outside-family review | GPT 6.2 Sol (OpenAI), low reasoning effort | **holds** at the stated scope. It re-derived the order proof, the path bound, the spectral estimate and the Poisson comparison by hand. It asked for one wording change about fixed dimensions, since made. It did not reprove the cited theorems or rerun the scripts |
| Checks | Claude | both scripts rerun on 29 December 2026 on a second machine, with the same figures |
| Check of the cited theorem | Claude | the statement and hypotheses of Theorem 1.4 and Corollary 1.5 of Dickson and Heydenreich were read in arXiv v1 and in the published version, which agree. Our quantity A equals the first term of their Corollary 1.5 (checked numerically for d = 1, 2, 3, 10, 40). Their proof was not checked |
| Search for earlier work | Claude and GPT 6.2 Sol | see [prior art](PRIOR-ART.md) |

**Changes since the outside-family review, not reviewed again.** Wording only: the status lines; three sentences now say that no explicit dimension cutoff is obtained, where the draft said that every fixed dimension stays open; internal notes about the search and the author's self-check were removed; file names; the theorem numbers of the Dickson-Heydenreich paper and the note that its published version was compared; and backslashes that make the text display correctly. No step of the proof was changed.

**Checksums (SHA-256).** The outside-family review read a text with checksum `d8765a64e70fe491e2bbcfdfa6eb3e6368fc5e3a7625202abdc0078bd1ff29d5`. proof.md here has `2da5fb6bbb079c53fb6d83f80774d525557b70f47a9b6a04f07257f4d897bc35`.

**Relies on (cited, not proved here).** The expansion of the Poisson threshold (Dickson and Heydenreich, arXiv:2309.08830v1); negative association, existence and the law of counts for determinantal processes (as stated in Lyons, arXiv:1406.2707v1). Their proofs were not checked, except that the first reviewer read the proof of Lyons's Theorem 3.7, which itself rests on an earlier theorem that was not opened.

**Lean.** None.
