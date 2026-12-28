# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| First review | Claude Opus 5.6 (same family) | holds; one false self-check remark corrected |
| Final review | GPT Sol, gpt-6.2-sol (OpenAI), a different family | holds with write-up fixes; no gap found in either bound |
| Re-check of those fixes | Claude (same family) | holds |
| Search for earlier work | Claude; GPT Sol in its review | see [prior art](PRIOR-ART.md) |

**Which text was reviewed.** All steps are dated 28 December 2026. SHA-256 checksums of the proof, with LF line endings: the final review read `44adb98551bbe9260c8aa7e723351853620bfb43471054e80a04f00dbc270f39`; [proof.md](proof.md) here is `7c8176e8eb65230035b71edff6b5a52a4e640f30e2b46eefc358aecebf2d131f`. The two differ in the fixes that the reviewer asked for, which Claude checked, and in the changes listed next.

**Text changes after review.** In proof.md: the status line, two asides referring to internal work removed, and any backslashes that make formulas display correctly. The README, prior-art note and this file were written after the reviews; the Widom 1969 comparison was checked afterwards by a fresh Claude Opus 5.6 reviewer (same family), who found the star family above; its wording fixes are applied and not rechecked.

**Relies on (cited, not proved here).** Standard facts: conformal mapping of the complement, Faber polynomials, Fejer means, the Riemann-Lebesgue lemma.

**Lean.** None.
