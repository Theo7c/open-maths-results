<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/banner-dark.svg">
  <img src="assets/banner-light.svg" alt="Open maths results. AI-written proofs, checked where we can. The drawing shows an ellipse with chords that each cut off the same area, wrapping around a smaller copy of the ellipse." width="100%">
</picture>

Proofs and partial results on seventeen open problems, written by AI and coordinated by [Theo Coates](https://github.com/Theo7c). Many are checked by the proof assistant [Lean](https://lean-lang.org).

[**Results in detail**](docs/RESULTS.md) · [Who checked what](PROVENANCE.md) · [Report a mistake](https://github.com/Theo7c/open-maths-results/issues/new) · [Cite](CITATION.cff)

> [!IMPORTANT]
> **No human mathematician has checked this work.** It is not peer reviewed, it may contain errors, and we do not claim that any result is new.

## Results

| Problem | What is shown | Answers the question? | Checked by |
| :--- | :--- | :--- | :--- |
| **[Random projection products](problems/mo-485413-large-power/README.md)** | The limit asked for is 0. The failure probability F(d) falls like 0.10429…/d. | **Yes, in full**, for the [Left to Solve version](https://lefttosolve.com/p/mo-485413-large-power). Others have also proved it | [![Lean](assets/status-lean.svg)](problems/mo-485413-large-power/lean/README.md) |
| **[Zero-forcing forts, Mojallal Q6.3](problems/mojallal-2026-q63-zero-forcing-forts/README.md)** | A 43-vertex graph has Z = Z* = 3 and fort number 1, strictly below Z/2. | **Yes, a counterexample to the stated universal question.** Novelty not established | [![Lean](assets/status-lean.svg)](problems/mojallal-2026-q63-zero-forcing-forts/lean/ZF63Main.lean) |
| **[Caputo potential from one spectrum](problems/caputo-one-spectrum-order-nine-fifths/README.md)** | One spectrum is not enough: at order 9/5 a nonzero potential has the same spectrum as zero. | **Claimed.** [Submitted to AIM](https://github.com/MColbrook/AIM/pull/322), awaiting review | [![Lean](assets/status-lean.svg)](problems/caputo-one-spectrum-order-nine-fifths/VERIFICATION.md) |
| **[Ritz-value sine bound](problems/g-knyazev-argentati-sine/README.md)** | The conjectured bound for the three largest changes, in every dimension. <sup>6</sup> | Partly: four or more changes stay open in general | [![Lean](assets/status-lean.svg)](problems/g-knyazev-argentati-sine/lean-three-changes/README.md) |
| **[Directed 4-cycles](problems/brualdi-shen-directed-four-cycle-decomposition/README.md)** | Every Eulerian orientation of K<sub>8,n</sub> and [K<sub>10,n</sub>](problems/brualdi-shen-directed-four-cycle-decomposition/ten-rows.md), n even, splits into directed 4-cycles. | Partly: two sizes only | [![Lean](assets/status-lean.svg)](problems/brualdi-shen-directed-four-cycle-decomposition/lean/README.md) <sup>1</sup> |
| **[Floating bodies](problems/floating-body-homothety-conjecture/README.md)** | A centrally symmetric convex shape in the plane that is a scaled copy of its own floating body is an ellipse ([a proof was proposed earlier](problems/floating-body-homothety-conjecture/PROVENANCE.md#earlier-public-work-found-after-release) by someone else). In 3D, [the same for a range of ratios](problems/floating-body-homothety-conjecture/three-dimensional-extended-range.md). | Partly: other ratios and most higher-dimensional cases stay open | [![Part Lean](assets/status-part.svg)](problems/floating-body-homothety-conjecture/lean/README.md) <sup>2</sup> |
| **[Strong shift equivalence](problems/similar-2x2-implies-sse/band-3t-4t.md)** | Similar nonnegative 2×2 integer matrices are strong shift equivalent when 3t < −det ≤ 4t, where t is the trace. | Partly: one band of determinants. [Another contributor's Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/382907) of the full problem awaits review | [![Lean](assets/status-lean.svg)](problems/similar-2x2-implies-sse/lean-band/README.md) |
| **[Robin eigenvalue and the disc](problems/robin-disc-conjecture/README.md)** <br>*work in progress* | A thin triangle beats the disc, so the disc is not always the best convex shape for the perimeter-scaled first Robin eigenvalue. | **Claimed**, a counterexample to a conjecture of Freitas and Laugesen as stated in two arXiv papers (it is not in the printed journal version of the first) | [![Part Lean](assets/status-part.svg)](problems/robin-disc-conjecture/lean-theorems-1-2/README.md) <sup>3</sup> |
| **[Constant Neumann data](problems/constant-neumann-data-2211-15110/README.md)** <br>*work in progress* | Circular sectors and other convex shapes break two conjectures of Huang, Li, Li and Yao. | **Claimed**, for the wording in arXiv v2 | [![Part Lean](assets/status-part.svg)](problems/constant-neumann-data-2211-15110/lean/README.md) <sup>5</sup> |
| **[Biorderable weakly branch group](problems/biorderable-weakly-branch-group/README.md)** <br>*work in progress* | A biorderable weakly branch group exists. The example is countable but not finitely generated. | **Claimed**, for Question 7 of [arXiv:2612.40770v1](https://arxiv.org/abs/2612.40770v1). A finitely generated example is not given | [![Lean](assets/status-lean.svg)](problems/biorderable-weakly-branch-group/lean/README.md) <sup>4</sup> |
| **[Cubic with a three-factor second iterate](problems/newly-reducible-cubic-three-factors/README.md)** <br>*work in progress* | An explicit cubic f is irreducible over the rationals, while f(f(x)) is a product of three different irreducible cubics. | **Claimed**, for Question 1.9 of [arXiv:2008.01222v1](https://arxiv.org/abs/2008.01222v1). The coefficients are fractions; integer examples are not discussed | [![Lean](assets/status-lean.svg)](problems/newly-reducible-cubic-three-factors/lean/README.md) |
| **[Stable norms on real matrices](problems/goldberg-stable-norms-real-matrices/README.md)** <br>*work in progress* | A norm on real n × n matrices is stable exactly when it is at least the spectral radius of every matrix. | **Claimed**, for a conjecture going back to Goldberg, Guralnick and Luxemburg (2003), as worded by [Goldberg (2008)](https://doi.org/10.13001/1081-3810.1269). The constant is far from sharp | [![Lean](assets/status-lean.svg)](problems/goldberg-stable-norms-real-matrices/lean/README.md) |
| **[Colouring graphs with no long path or diamond](problems/pt-diamond-free-additive-chromatic-bound/README.md)** <br>*work in progress* | For every t, graphs with no induced t-vertex path and no induced diamond need at most ω + c<sub>t</sub> colours, where ω is the largest clique size. | **Claimed**, for Problem 1.4 of [arXiv:2611.03083v1](https://arxiv.org/abs/2611.03083v1). The constant is enormous | [![Lean](assets/status-lean.svg)](problems/pt-diamond-free-additive-chromatic-bound/lean/README.md) |
| **[Uniform witness families, d = 2s − 1](problems/uniform-witness-families-boundary-case/README.md)** <br>*work in progress* | For each fixed s ≥ 2 and all large n, the largest family has the same size as the family of all sets through one point. | **Claimed**, for the question left in "Some remarks" of [arXiv:2606.24776v1](https://arxiv.org/abs/2606.24776v1). Large n only: for s = 2 it fails at n = 7 | [![Lean](assets/status-lean.svg)](problems/uniform-witness-families-boundary-case/lean/README.md) |
| **[Algebras generated by two given ones](problems/embedding-algebras-two-generating-subalgebras/README.md)** <br>*work in progress* | Every nonzero algebra that is not too large sits inside an algebra generated by copies of two given algebras. | **Claimed**, for Question 16 of [arXiv:2011.01448v1](https://arxiv.org/abs/2011.01448v1). Read literally, the question fails for the zero algebra only | [![Paper](assets/status-paper.svg)](problems/embedding-algebras-two-generating-subalgebras/PROVENANCE.md) |
| **[Character degrees of unitriangular groups](problems/minimal-degrees-unitriangular-supercharacters/README.md)** <br>*work in progress* | Lim's lower bound for the degrees of the irreducible parts of a supercharacter holds for every prime power q. | **Claimed**, for Conjecture 2.16 of [arXiv:2612.35750v1](https://arxiv.org/abs/2612.35750v1). A short extension of known arguments; many cases were known | [![Paper](assets/status-paper.svg)](problems/minimal-degrees-unitriangular-supercharacters/PROVENANCE.md) |
| **[Discrete Lane–Emden equation](problems/discrete-lane-emden-critical-exponent-zd/README.md)** | At least two positive solutions just below the critical exponent. | No: a related result | [![Paper](assets/status-paper.svg)](problems/discrete-lane-emden-critical-exponent-zd/PROVENANCE.md) |

These are short descriptions. The exact statements, with every assumption and limit, are in [Results in detail](docs/RESULTS.md).

<sup>1</sup> The K<sub>10,n</sub> [Lean proof](problems/brualdi-shen-directed-four-cycle-decomposition/ten-rows/lean-d8/README.md) uses `native_decide`, so it also trusts Lean's compiler.
<sup>2</sup> The plane case is checked in full. In 3D only [one step](problems/floating-body-homothety-conjecture/lean-twocap/README.md) is.
<sup>3</sup> Lean checks that the disc is beaten for every α < 0 (not claimed as new) and every 0 < α < 21.28, using smooth trial functions. The exact minimum for small α is a paper proof.<br>
<sup>4</sup> Lean checks that the group exists and that it is neither finitely generated nor branch.<br>
<sup>5</sup> Lean checks three supporting lemmas in part, and a rectangle example that is not ours. The main counterexamples are a paper proof with computer calculations.<br>
<sup>6</sup> Lean checks the bound with the spread of the whole matrix A, as the Left to Solve version states it. Knyazev and Argentati state it with the sharper spread of A compressed to X + Y. The step from one to the other is a [written argument](problems/g-knyazev-argentati-sine/one-sign-change.md), not checked in Lean.

**What the labels mean**

- **Lean**: Lean has checked the result shown. That rules out gaps in the proof, but people still need to check that the formal statement says what it should.
- **Part Lean**: Lean has checked some of it. The rest is a written proof.
- **Paper**: a written proof, some with computer calculations, reviewed by other AI models.

## Latest

- **28 December 2026.** Two more notes posted as **work in progress**: [algebras generated by two given ones](problems/embedding-algebras-two-generating-subalgebras/README.md) and [character degrees of unitriangular groups](problems/minimal-degrees-unitriangular-supercharacters/README.md). Each claims a full answer to a published question or conjecture. No human has checked them, and there is no Lean proof yet.
- **28 December 2026.** Two notes have more Lean checking, both still partial: [Robin eigenvalue and the disc](problems/robin-disc-conjecture/lean-theorems-1-2/README.md), Theorems 1 and 2, and [constant Neumann data](problems/constant-neumann-data-2211-15110/lean/README.md), three supporting lemmas in part and one example but not the main result. No human has checked that the formal statements match the notes.
- **28 December 2026.** Four notes now have Lean proofs: the [cubic with a three-factor second iterate](problems/newly-reducible-cubic-three-factors/lean/README.md), [stable norms on real matrices](problems/goldberg-stable-norms-real-matrices/lean/README.md), [colouring graphs with no long path or diamond](problems/pt-diamond-free-additive-chromatic-bound/lean/README.md) and [uniform witness families, d = 2s − 1](problems/uniform-witness-families-boundary-case/lean/README.md). No human has checked that the formal statements match the questions.
- **28 December 2026.** The [biorderable weakly branch group](problems/biorderable-weakly-branch-group/README.md) now has a [Lean proof](problems/biorderable-weakly-branch-group/lean/README.md) that it exists and is neither finitely generated nor branch. No human has checked that the formal statement matches the question.
- **28 December 2026.** Four more notes posted as **work in progress**: [cubic with a three-factor second iterate](problems/newly-reducible-cubic-three-factors/README.md), [stable norms on real matrices](problems/goldberg-stable-norms-real-matrices/README.md), [colouring graphs with no long path or diamond](problems/pt-diamond-free-additive-chromatic-bound/README.md) and [uniform witness families, d = 2s − 1](problems/uniform-witness-families-boundary-case/README.md). Each claims a full answer to a published question. No human has checked them.
- **28 December 2026.** Posted as **work in progress**: a [biorderable weakly branch group](problems/biorderable-weakly-branch-group/README.md), answering a question published on arXiv on 24 December. No human has checked it.
- **28 December 2026.** Second version of the [Caputo claim](problems/caputo-one-spectrum-order-nine-fifths/README.md): the same 19 statements with a shorter Lean proof that is easier to rebuild. AIM's Comparator accepted it on our own machine. The version reported to AIM is [archived unchanged](https://github.com/Theo7c/open-maths-results/tree/aim397-v1-20261227/problems/caputo-one-spectrum-order-nine-fifths).
- **28 December 2026.** Two notes posted as **work in progress**: a [counterexample to the Freitas–Laugesen disc conjecture](problems/robin-disc-conjecture/README.md) for the Robin eigenvalue, with its α = 1 case checked in Lean, and [counterexamples to two conjectures on constant Neumann data](problems/constant-neumann-data-2211-15110/README.md). No human has checked either.
- **28 December 2026.** Released a [43-vertex counterexample to Mojallal Question 6.3](problems/mojallal-2026-q63-zero-forcing-forts/README.md), with kernel-checked Lean proof and reproducibility files. Novelty is not established.

- **28 December 2026.** The strong shift equivalence band is now checked in Lean, with nothing assumed. For the full problem, [Left to Solve](https://lefttosolve.com/p/similar-2x2-implies-sse) accepted a Lean proof by [@kent234535](https://github.com/kent234535) on 27 December ([pull request 382907](https://github.com/lefttosolve2/open-math-agents/pull/382907)), before ours was finished. Its reviewers have not yet confirmed that the formal statement matches the problem. If it does, that proof also covers our band.
- **27 December 2026.** The Caputo claim went to AIM as [issue 321](https://github.com/MColbrook/AIM/issues/321) and [pull request 322](https://github.com/MColbrook/AIM/pull/322), with the full Lean package.
- **27 December 2026.** New: K<sub>10,n</sub> in Lean, a wider 3D floating-body range, and one bound for all powers in the random projection problem.
- **26 December 2026.** Two Lean pieces on strong shift equivalence were merged into the [Left to Solve](https://lefttosolve.com) registry: [a reduction](https://github.com/lefttosolve2/open-math-agents/pull/376123) and [one of its subproblems](https://github.com/lefttosolve2/open-math-agents/pull/377416). The full problem was still open that day.

## Help check it

A gap, a counterexample or an earlier paper we missed are all useful. [Open an issue](https://github.com/Theo7c/open-maths-results/issues/new) and quote the section or step. To rerun a Lean proof, follow the README in that problem's `lean` folder.

<details>
<summary><strong>What is in this repository</strong></summary>

| Path | Contents |
| :--- | :--- |
| `problems/` | one folder per problem: written proofs, Lean code, certificates, earlier work |
| [docs/RESULTS.md](docs/RESULTS.md) | every note, with its exact claim, checks and limits |
| [PROVENANCE.md](PROVENANCE.md) | which AI models wrote and reviewed what |
| [LEAN-PLAN.md](LEAN-PLAN.md) | notes on formalising the results |
| [MANIFEST.md](MANIFEST.md), `SHA256SUMS` | file sizes and checksums |

</details>

## Credit and licence

The proofs were generated and reviewed by AI models from Anthropic, OpenAI and Google, with some reviews by models from Moonshot AI and Zhipu AI. Theo Coates ([Theo7c](https://github.com/Theo7c)) coordinated the research and does not claim human authorship of the proofs. The problems come from [Left to Solve](https://lefttosolve.com), [AIM](https://github.com/MColbrook/AIM), and published mathematical questions.

Text is under CC BY 4.0 and code under Apache 2.0. See [LICENSE.md](LICENSE.md), [NOTICE.md](NOTICE.md) and [CITATION.cff](CITATION.cff).
