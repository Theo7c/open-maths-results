# The conjectured best aliasing rate for non-uniform FFT kernels is not the best

*Work in progress, 29 December 2026. AI-written and AI-reviewed. Not peer reviewed or Lean-verified; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0.*

## The published question

This is Conjecture 15 (Section 5, p. 15) of A. H. Barnett, [arXiv:2001.09405v2](https://arxiv.org/abs/2001.09405v2), in our words. Barnett fixes N and σ > 1 (with n = σN) and conjectures that, among kernels supported on [−πw/n, πw/n], the largest exponential decay constant that the error ε_∞ can approach as w → ∞ is π√(1 − 1/σ). Precisely, this number is conjectured to be the supremum of the constants c with ε_∞ = O(e^{−cw}).

The error (18) (Section 2, p. 6), with ψ̂(k) = ∫ψ(x)e^{ikx}dx, is

    ε_∞ = max_{|k|≤N/2, x∈R} | Σ_{m≠0} ψ̂(k+mn) e^{i(k+mn)x} |  /  min_{|k|≤N/2} |ψ̂(k)|.

## What is claimed

The conjectured rate is not the supremum, even when one bound must cover every N.

- **σ = 2.** There is g ≥ 0.7299 such that for every N > 0 and every w ≥ 1 some real, even, continuous kernel with that support has ε_∞ ≤ 440·e^{−πgw}. The conjectured rate is π·0.7071…, so the exponent is at least 3.2% larger.
- **Every σ > 1.** The same holds with some g(σ) > √(1 − 1/σ) and a constant C(σ). No size is given for the gain.

Both hold for all real k with |k| ≤ N/2, not only integers.

**Idea.** The error only involves ψ̂ on certain bands. The construction makes the transform the cosine of a real number on those bands, a large hyperbolic cosine on the wanted band, and lets it grow in one unused gap on each side.

## A trivial case, kept separate

Read literally, with N fixed and k an integer, the conjecture already fails for a trivial reason once w ≥ n: a truncated trigonometric polynomial gives ε_∞ = 0 (see the start of [proof.md](proof.md)). **That is not the result claimed here.** The kernels above need neither w ≥ n nor integer k.

## What is not claimed

- That πg is the best possible rate. What the true supremum is stays open here.
- Any gain at the widths used in practice, any faster software, or anything about rounding error. The constant 440 is crude, so the bound only wins for large w.
- That the kernels are positive or decreasing. They may change sign, which the conjecture allows.
- That the result is new.

## Files

- [proof.md](proof.md): the full proof, on paper
- [PRIOR-ART.md](PRIOR-ART.md): what was searched, and what was not
- [PROVENANCE.md](PROVENANCE.md): who wrote and checked what

## Background and credit

The conjecture, the error bound and the proof that π√(1 − 1/σ) can be approached are Barnett's. That errors outside the bands that matter can be ignored, and that kernels tuned numerically can beat the usual ones, was known before: Ye et al., [arXiv:1906.07102](https://arxiv.org/abs/1906.07102); Arras et al., [arXiv:2010.10122](https://arxiv.org/abs/2010.10122). Writing an entire function as the cosine of a conformal map is classical; see Eremenko and Yuditskii, [arXiv:math/0604324](https://arxiv.org/abs/math/0604324), and the work they cite.
