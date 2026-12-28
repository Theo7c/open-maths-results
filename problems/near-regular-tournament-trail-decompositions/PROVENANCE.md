# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude Opus 5.6 (Anthropic) | no computation |
| First review | Claude Opus 5.6 (Anthropic), medium effort, same family as the author | holds, all steps; source problem and definition match; McKay's formula had not yet been checked against the original; no computation |
| Final review | GPT Sol (`gpt-6.2-sol`, OpenAI), medium effort, different family | Theorems 1 (both forms) and 2 hold; Lean targets right as mathematics, not compiled. Novelty unverified. McKay 1990: author-copy abstract opened with the formula; direct access to Theorem 3.1 failed. Original Hall, Gallai-Milgram and Hoeffding papers and the Zenodo order-12 PDF not opened |
| After the final review | wording only, 2026-12-28 20:43Z | the reviewer's three replacements: one sentence added in A4, one sentence restated in B5, the headline in README. Not re-reviewed |
| Search for earlier work | Claude and others (several runs) | see [prior art](PRIOR-ART.md) |

**Checksums (SHA-256).** The final review read a proof.md with checksum `9cb0fcb7711e3caa327c26c7ce76a33d48100584f0a65702c4130e1389f76c1f`. proof.md here has `9c421f35b1ce0c5a839408ece2cc0dd4d93b1d244edc110a0bc09e31b1babdd1`: it differs in the two wording changes listed above (A4 and B5), in the status line, and in backslashes that make formulas display correctly.

**Text changes after the first review.** Between the first and the final review the statements and arguments in [proof.md](proof.md) did not change. The title, the status lines and the paragraph on cited inputs were edited.

**Relies on (cited, not proved here).** "Read" means the text was opened and the statement compared with its use.

| Input | What was read, 28 December 2026 | Not read |
|---|---|---|
| McKay 1990, number of labelled regular tournaments of odd order | the author's own copy (users.cecs.anu.edu.au/~bdm/papers/rt.pdf), abstract and Theorem 3.1; the formula agrees with proof.md | the journal's printed version |
| Gallai-Milgram theorem | R. Diestel, *Graph Theory*, free online preview of Chapter 2, Theorem 2.5.1 | Gallai and Milgram, Acta Sci. Math. Szeged 21 (1960), 181-186 (the one copy found refused the download) |
| Hall's theorem | the same chapter, Theorem 2.1.2 | Hall's 1935 paper |
| Hoeffding's (Chernoff-type) bound | J. Scarlett, CS5275 lecture notes on concentration inequalities (National University of Singapore), corollary "Hoeffding's inequality" | Hoeffding's and Chernoff's original papers |
| Bad tournaments for the lower bound on 1 - rho | Beshirov et al., arXiv 2612.36766v1 source: definitions, Theorem 1.6 with its proof, and the Conclusion | - |

McKay and Robinson, *Asymptotic enumeration of Eulerian circuits in the complete graph* (author's copy, users.cecs.anu.edu.au/~bdm/papers/euler.pdf), is not used in the proof. Its introduction was read because a search summary had suggested it disputes a counting formula. The formula it calls wrong is one in a 1969 paper of Sorokin (not read), not McKay's.

**Computation.** None.

**Lean.** None. The [README](README.md) has hand-written target statements that have not been compiled or type-checked.
