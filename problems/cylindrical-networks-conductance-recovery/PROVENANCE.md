# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | Gemini Helium (Google) | holds, for part (3′) |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds with fixes, no gap in the recovery formulas or the peeling; re-derived the walk determinant step, the wire count and the signs in Section 3(b). It did not run the programs or open the source paper |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Only the status line and internal bookkeeping words were changed; no statement or proof step was. A conditional remark on part (2′) was left out. After the final review: part of the source's definition of canonical was written out, two sentences were clarified, the count of solutions was attributed to the source's Theorem 6.2, and the list of cited results was completed.

**Relies on (cited, not proved here).** From the source: Theorem 6.2 and the fact that the universal response is well defined (Section 5.1); Fomin's determinant identity for walks; Menger's theorem for infinite graphs with finite separators.

**Lean.** None. Not realistic now: planar topology of wires.
