# Prior art

28 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** No earlier proof of the general conjecture found in the sources listed. Special cases are older (see the README).

| Source | What it has |
|---|---|
| Lim, arXiv 2612.35750v1 and FPSAC 2026 abstract | the conjecture; no proof |
| Marberg, arXiv 1012.2191 | the bijection used as input (attributed to André and André-Nicolás); orbit count of constituents; no degree bound beyond e >= d - abs(Cr) |
| Marberg, arXiv 1012.2341 | formulas for N_{n,e}(q) for e <= 8 and n > 2e; N_{Lambda,e}(q) polynomial for n <= 13 (computer-assisted); all-even-chain case; an older conjecture close to the asymptotic |
| Dipper and Guo, arXiv 1311.7294 | e >= d - abs(Cr), with equality only without 2-chains |
| Le, arXiv 1008.2269; 0912.0385 | the reduction, with proof; counts for the three largest degrees. No such bound seen |
| Evseev 1005.5111; Goodwin and others 1512.02678; Panov 1611.08865; Himstedt-Le-Magaard 0911.2163; Loukaki 2201.07071 | related reductions and counts; no such bound seen |
| GitHub (code, repositories, issues) | searched 28 December for the paper number and two phrases only; wider code terms not checked. No proof seen: the hits are paper feeds, a source copy of the paper, unrelated data files, and one open-problem entry about Lim's different class-number conjecture (opened) |

**Not read in full (weaknesses).**
- André, Proc. AMS 132 (2004), which our input cites: the publisher refused automated access. The input rests on the restatements by Marberg and Le.
- André and Nicolás, J. Group Theory 11 (2008): closed access, no free copy found.
- Aktanov, Expositiones Mathematicae (2026), DOI 10.1016/j.exmath.2026.125827: closed access, not even the abstract read on the last attempt (a reviewer earlier saw abstract and preview, on path-type supports in large characteristic).
- André 1995 and 2002: refused.
Google Scholar, MathSciNet and Stack Exchange were not searched properly.

**Lean.** The source's author has a public Lean repository, [mlyean/lean-nc-max](https://github.com/mlyean/lean-nc-max), for a companion paper, arXiv 2612.04923. We read its README and its two theorem statements. They bound arcs plus maximal chains in 3-noncrossing set partitions and count the extremal ones. They say nothing about character degrees, so they do not prove Conjecture 2.16. No Lean version of Conjecture 2.16 was found, but that search was not finished; see the [Lean page](lean/README.md).
