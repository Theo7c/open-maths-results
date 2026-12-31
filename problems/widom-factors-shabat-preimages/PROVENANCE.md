# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| First review | Claude Opus 5.6 (same family) | holds; one false self-check remark corrected |
| Final review | GPT Sol, gpt-6.2-sol (OpenAI), a different family | holds with write-up fixes; no gap found in either bound |
| Re-check of those fixes | Claude (same family) | holds |
| Search for earlier work | Claude; GPT Sol in its review | see [prior art](PRIOR-ART.md) |

**Which text was reviewed.** All steps are dated 28 December 2026. SHA-256 checksums of the proof, with LF line endings: the final review read `44adb98551bbe9260c8aa7e723351853620bfb43471054e80a04f00dbc270f39`; [proof.md](proof.md) at the review of the written proof's package was `7c8176e8eb65230035b71edff6b5a52a4e640f30e2b46eefc358aecebf2d131f`; after the 31 December 2026 wording fixes (status line, the range sentence, one term name and the degree-one example) it is `6b37edb58d2e3b6128188cd7c08ec652cafb9030ec8255334c06381fe0d1ff82`. The two differ in the fixes that the reviewer asked for, which Claude checked, and in the changes listed next.

**Text changes after review.** In proof.md: the status line, two asides referring to internal work removed, and any backslashes that make formulas display correctly. The README, prior-art note and this file were written after the reviews; the Widom 1969 comparison was checked afterwards by a fresh Claude Opus 5.6 reviewer (same family), who found the star family above; its wording fixes are applied and not rechecked.

**Relies on (cited, not proved here).** Standard facts: conformal mapping of the complement, Faber polynomials, Fejer means, the Riemann-Lebesgue lemma.

**Lean.** On 30 and 31 December 2026 Claude Opus 5.6 wrote a Lean proof of the published conjecture (`WidomTree.shabat`), of the wider claim in the README (`WidomTree.widom_preim`) and of the version for a general segment (`WidomTree.widom_segment`); see [lean/REPORT.md](lean/REPORT.md). It uses a different route, so it confirms the result and not the written proof line by line. It compiles and was replayed in Lean's kernel. GPT 6.2 Sol (OpenAI), a different family, reviewed it on 31 December 2026: pass with fixes, since made to the texts. It read both versions of the source, rebuilt all 14 modules from scratch and replayed them, and found only Lean's three standard axioms. It did not see the public table row and did not read Alpan's chapter.
