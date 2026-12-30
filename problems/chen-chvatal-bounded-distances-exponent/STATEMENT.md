# CC-NODIAM statement (30 Dec 2026)
Lines as in CC-EXT-STATEMENT.md (line(uv) = u, v and all points collinear with them).

**Candidate lemma that prompted this** (GPT Astra, unproved): at most k distances, one line with Q >= 4k disjoint generators of one length => at least c_k Q^2 lines, without a diameter assumption. **Status here: neither proved nor refuted (GAP). Not used below.**

**Theorem (PROOF.md).** Let V be a metric space on n >= 2k*3^k points with at most k >= 1 distinct non-zero distances (any positive reals), and mu its number of lines. Then
 max(mu, k^2) >= n^(12/11) / (67 * k^(2/11) * 3^(12k/11)).

**Consequences.** (a) Fixed k: at least c_k n^(12/11) lines for large n; the exponent does not depend on k (CC-EXT: 1 + 1/(20*9^k)). (b) If n >= 67^11 * k^2 * 3^(12k), more than n lines.

**Not claimed.** Conjecture 1.3 of arXiv 1412.8283 (order n^(4/3)); the full Chen-Chvatal conjecture; anything for small n; novelty.
