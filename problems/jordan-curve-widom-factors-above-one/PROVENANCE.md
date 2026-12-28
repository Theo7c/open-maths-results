# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| First review | Claude Opus 5.6 (same family) | holds with citation and text fixes |
| Final review | GPT Sol, gpt-6.2-sol (OpenAI), a different family | holds with fixes: a coefficient bound added to one step and one hand check corrected |
| Re-check of those fixes | Claude (same family) | holds |
| Numerical sanity check (not a proof) | Claude, script in checks/ | c = 0.09, n = 1..20: every value above the proved bound |
| Search for earlier work | Claude; GPT Sol in its review | see [prior art](PRIOR-ART.md) |

**Which text was reviewed.** All steps are dated 28 December 2026. SHA-256 checksums of the proof, with LF line endings: the final review read `a5ac7d2a516f068839eec1442cb05aa3e312ac0b6cf28ea3ee5fd70089108d4e`; the re-check read `858460ec014018c2e577fd8248f6daaa97da491ea07427668a7e09916b181ef0`, which has the reviewer's two fixes; [proof.md](proof.md) here is `f2f31d6f65e1e3cb08443198e854dc6da8a2305f238b3f6e9a9bdb748cd3e1fe`. The last two differ only in the status lines at the top and in any backslashes that make formulas display correctly.

**Relies on (cited, not proved here).** The Grunsky inequality (checked through the restatement (1.3) of arXiv:1606.00553; Pommerenke not opened), the lambda-lemma of Mane-Sad-Sullivan, the Boettcher map and standard facts on hyperbolic polynomials (theorem numbers not all checked).

**Lean.** None.
