# Floating-body homothety, centrally symmetric plane

**Status:** Partial result, Lean-verified, for the centrally symmetric planar single-level case. The planar result says nothing about dimension three or higher, or nonsymmetric bodies.

The table and text below are about that planar result. A second, separate paper note covers [three symmetric classes in dimensions 4 and up](symmetric-classes.md): **paper-reviewed by AI, not Lean-verified**. The regularity it needs is proved in a [companion note](symmetric-classes-regularity.md). See its [provenance](PROVENANCE.md#symmetric-classes-note). A third paper note covers [bodies in dimension 3 with the symmetries of a cube](cube-symmetry.md), for a middle range only: **computer-assisted, paper-reviewed by AI, not Lean-verified** ([provenance](PROVENANCE.md#cube-symmetry-note)). A further note [widens that range](cube-symmetry-wider-range.md), still partial: **computer-assisted, paper-reviewed by AI, not Lean-verified** ([provenance](PROVENANCE.md#cube-symmetry-wider-range-note)). A fifth note covers [centrally symmetric bodies in dimension 3 without further symmetry](three-dimensional-range.md), for ratios from 0.516 to 0.700, or cut-off volumes from 9.03% to 14.1%, only: **partial, computer-assisted, paper-reviewed by AI, not Lean-verified** ([provenance](PROVENANCE.md#three-dimensional-range-note)). A sixth note [widens these ranges](three-dimensional-wider-range.md) to ratios from 0.440 to 0.722, or cut-off volumes from 6.3% to 18.59%, with the same status ([provenance](PROVENANCE.md#three-dimensional-wider-range-note)). A seventh note [extends them](three-dimensional-extended-range.md) to ratios from 0.390 to 0.760, or cut-off volumes from 6.3% to 21.49% (the volume gain is at the upper end only): **partial, computer-assisted, reviewed by AI only, not Lean-verified** ([provenance](PROVENANCE.md#three-dimensional-extended-range-note)).

**Earlier public work (added 26 December 2026).** The same planar theorem was already stated, with a proposed proof, in [a public repository of A. Vázquez Velasco](<https://github.com/aadrianvv/kiwi-math-slopdrop/blob/af7a17066e2aec48f0e4e1a80a6aaf4683909334/research/floating-homothety-higher/PLANAR-ALL.md>) in a commit dated 14 December 2026, before this note. We found it only after release. See [details and other overlaps](PROVENANCE.md#earlier-public-work-found-after-release).

**Claim.** Let K be a centrally symmetric planar convex body. If its convex floating body at one cap area strictly between zero and half the area of K is a positive homothet of K, then K is an ellipse. No regularity or extra reflection symmetry is assumed.

| Field | Status |
|---|---|
| Catalogue | [Left to Solve: floating-body-homothety-conjecture](https://lefttosolve.com/p/floating-body-homothety-conjecture) |
| Scope | Partial case n=2 of the [all-dimensional registry statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/floating-body-homothety-conjecture.lean) |
| Paper proof | [WIP manuscript](proof.md) |
| Review | Original Gemini audit and separate Lemma 2 check; subsequent independent GPT 6.3 Astra full-manuscript review found no proof gap and requested a correction to the half-area remark, applied before release |
| Human peer review | Not done |
| Novelty | **Not new as a statement:** an earlier public proposed proof exists ([details](PROVENANCE.md#earlier-public-work-found-after-release)) |
| Lean formalisation | [The planar theorem, on the registry's own definitions](lean/README.md) |
| Upstream proof PR | None by us |

The original Meyer–Reisner article (1991) was checked from indexed full article text; the midpoint and convexity claims match Theorem 3. Earlier work includes affine images of reflection-symmetric bodies and homothety over intervals of cap areas. The proof note explains the difference in scope. See [provenance](PROVENANCE.md) for review limits. Apart from an added notice about earlier work, the manuscript is unchanged, so its status line, which says it is not Lean-verified, is historical; the Lean proof takes a variant route and does not check every line of it. The SHA-256 of the manuscript before that notice is `9930489226a2d291bbd13ac9ca836dcf1a45c1296c1d631a1d72c0243fcf1ab5`.
