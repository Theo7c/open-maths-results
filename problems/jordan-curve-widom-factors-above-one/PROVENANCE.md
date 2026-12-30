# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| First review | Claude Opus 5.6 (same family) | holds with citation and text fixes |
| Final review | GPT Sol, gpt-6.2-sol (OpenAI), a different family | holds with fixes: a coefficient bound added to one step and one hand check corrected |
| Re-check of those fixes | Claude (same family) | holds |
| Numerical sanity check (not a proof) | Claude, script in checks/ | c = 0.09, n = 1..20: every value above the proved bound |
| Lean proof that such a curve exists | Claude (Anthropic), 28 and 29 December 2026 | the published question only; compiled, and replayed in Lean's kernel |
| Its formal statement compared with the source | Claude Sonnet and Gemini Helium (Google), 29 December 2026 | matches, with notes on scope |
| Search for earlier work | Claude; GPT Sol in its review | see [prior art](PRIOR-ART.md) |

**Which text was reviewed.** The proof and its reviews are dated 28 December 2026. SHA-256 checksums of the proof, with LF line endings: the final review read `a5ac7d2a516f068839eec1442cb05aa3e312ac0b6cf28ea3ee5fd70089108d4e`; the re-check read `858460ec014018c2e577fd8248f6daaa97da491ea07427668a7e09916b181ef0`, which has the reviewer's two fixes; [proof.md](proof.md) here is `8e2bcb2caf5dc4dc9dfa2e27f5e28270cfe8d89b80fa57a8cf94433408929a81`. The last two differ only in the status lines at the top and in any backslashes that make formulas display correctly.

**Relies on (cited, not proved here).** The Grunsky inequality (checked through the restatement (1.3) of arXiv:1606.00553; Pommerenke not opened), the lambda-lemma of Mane-Sad-Sullivan, the Boettcher map and standard facts on hyperbolic polynomials (theorem numbers not all checked).

**Lean.** The first Lean proof (28 and 29 December) covered the published question only. On 30 December Claude Opus 5.6 extended it to both statements under "What is claimed" (`WidomJulia.claim`) and the explicit bound of Theorem 2 (`WidomJulia.quadratic`); see [lean/REPORT.md](lean/REPORT.md).

**Release review, 30 December 2026.** GPT (OpenAI, gpt-6.2-sol, medium): pass with fixes. It compared the Lean statements and definitions with the public claim and the survey, rebuilt and replayed all 41 modules and found only the standard three axioms in the main theorems. Fixes (wording, written-proof justifications, prior-work notes) applied and not re-read; no Lean file changed. AI review only; no human peer review.
