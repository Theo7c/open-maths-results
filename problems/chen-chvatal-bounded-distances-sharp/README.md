# Metric lines with a bounded number of distances

For every $k\ge1$, take a metric space on $n\ge2$ points with at most $k$ distinct positive distances. They may be arbitrary real values. If $m$ counts its distinct lines as sets of points, then
$$
 n^4\le180^4 k^7 m^3,\qquad
 m\ge\frac{n^{4/3}}{180^{4/3}k^{7/3}}.
$$
A line through two distinct points contains those points and each third point for which a triangle inequality is an equality. A universal line counts once. The same constant works for all choices of the distances.

This proves the lower bound in [Aboulker, Chen, Huzhang, Kapadia and Supko, Conjecture 1.3](https://arxiv.org/pdf/1412.8283#page=2), also [Chvátal, Problem 19](https://arxiv.org/pdf/1812.06288#page=21). For fixed $k\ge2$ the exponent is sharp for the class with **at most** $k$ distances by the [two-distance construction](https://arxiv.org/pdf/0906.0123#page=6). For $k=1$ every pair gives a different line. The inequality yields $m\ge n$ once $n\ge180^4k^7$, strictly above that threshold. The unrestricted Chen–Chvátal question and the best dependence on $k$ remain outside this result.

## Proof and checks

* The [proof](PROOF.md) treats points with and without short neighbours separately. It then lowers the distance scale while counting lines in the original space.
* The [Lean statements](lean/Sharp/Audit.lean) expand both sets being counted. The [verification report](lean/REPORT.md) maps the proof to the code and explains how to reproduce the [clean build and kernel replay](records/replay.txt). All 15 local modules passed. The [small metric checks](records/check.txt) exercise the local arguments.
* The [prior-work search](PRIOR-SEARCH.md) records special cases, scope and limitations. This work builds on the [earlier matching lemma](../chen-chvatal-bounded-distances-exponent/CC-EXT-PROOF.md#2-the-matching-lemma) and adapts the [aspect-ratio argument](https://github.com/1337isnot1337/solved-conjectures/blob/96b73b2796e2c72b3b313081e1e5b8af1cf81fc5/research/chen-chvatal/SHARP-ORDER.md). The earlier project result gave exponent [$12/11$](../chen-chvatal-bounded-distances-exponent/README.md).

## Review and provenance

Research checkpoint, 31 December 2026. OpenAI GPT-6.3 Astra wrote the argument and the ten Sharp modules. The five CCExt modules are reused unchanged from this project.

The [initial AI review](records/paper-review.md) covered an earlier written draft. A fresh Claude Opus 5.6 reviewer [passed the final theorem and proof](records/final-review.md) after reading the written proof, all 15 local Lean modules and the verification records. The reviewer inspected the build evidence without running Lean again. No human peer review or claim of novelty. Research coordinated by Theo7c. Text CC BY 4.0, code Apache 2.0.

Before release, a Claude Sonnet model compared the expanded statement with the wording of Conjecture 1.3 in the arXiv PDF and repeated the [build and kernel replay](records/publisher-check.txt).
