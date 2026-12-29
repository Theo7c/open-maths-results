# Protasov's Conjecture 1, first derivative only: partial theorem (open: l = 1 with 4 ≤ n < exp(10^13), and every l ≥ 2)

> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed.

**Status:** partial theorem. Paper proofs and one interval-arithmetic certificate, reviewed by AI only; not human-peer-reviewed; no Lean; novelty unestablished. **The conjecture is not resolved.**

## The question

V. Yu. Protasov, "Generalized Markov-Bernstein inequalities and stability of dynamical systems", [arXiv:2209.12250v1](https://arxiv.org/abs/2209.12250v1) (25 September 2022), **Section 2, Definition 1 and Conjecture 1**. The Russian journal original (Trudy MIAN 319 (2022) 251–267, https://www.mathnet.ru/eng/tm4266) has the same Definition 1 and Conjecture 1 on p. 254. The English translation (Proc. Steklov Inst. Math. 319 (2022) 237–252, [doi 10.1134/S0081543822050169](https://doi.org/10.1134/S0081543822050169)) was not read.

**Set-up (our summary of Section 2).** For h = (h_1, …, h_n) in C^n with Re h_k > 0, P_h is the space of quasipolynomials on R_+ built from e^(−h_k t), with complex coefficients; an exponent of multiplicity r contributes e^(−ht), t e^(−ht), …, t^(r−1) e^(−ht). RP_h is the space of real quasipolynomials. The norm is the sup norm on R_+. D_n = {z in C^n : |z_k| ≤ 1, Re z_k > 0}, D = D_1, and I_n = {x in R^n : 0 < x_k ≤ 1}. (The introduction has "Im h_k > 0"; this is a typo for Re h_k > 0, which Section 2 uses.)

**Definition 1 and Conjecture 1 (quoted; formulas retyped in plain text).**

> **Definition 1.** For a given vector h ∈ C^n_{++}, we set M_ℓ(h) = max_{‖p‖\_∞≤1, p∈P_h} ‖p^(ℓ)‖\_∞, and M_{ℓ,n} = max_{h∈D_n} M_ℓ(h).
>
> If we search the extremal polynomial among the real exponential polynomials with real coefficients h_i, then h is the real positive vector and the set D_n is the non-closed unit cube I_n = (0, 1]^n: m_ℓ(h) = max_{‖p‖\_∞≤1, p∈RP_h} ‖p^(ℓ)‖\_∞, m_{ℓ,n} = max_{h∈I_n} m_ℓ(h).

The text continues:

> Clearly, m_{ℓ,n} ≤ M_{ℓ,n}. Our main conjecture is that those two numbers are actually equal:
>
> **Conjecture 1.** For all ℓ, n ∈ N, we have m_{ℓ,n} = M_{ℓ,n}.

**How we read it.** M uses the **complex** span of the n exponentials, as in Definition 1. Section 2 also has a remark that RP_h may replace P_h in M_ℓ(h); it can fail when h is not closed under conjugation (see "A remark in Section 2" below). Our results do not use that remark: M is always taken over the complex span P_h, and m only over real h, where RP_h is the real span of the same functions and no question arises. Because P_h is invariant under shifts t → t + τ (τ ≥ 0 does not increase the norm), the supremum of ‖p'‖_∞ over admissible p equals the supremum of |p'(0)|, which is what the notes use.

**A remark in Section 2.** Right after Conjecture 1 (arXiv v1, p. 5) the paper says, word for word:

> In fact, the same constant M_ℓ(h) is sharp in the same inequality also for the class of real exponential polynomials RP_h.

Its proof ends: "The replacement of the polynomial p by its real part, which is a real quasipolynomial q, does not change the value Re p^(ℓ)(0) = q^(ℓ)(0) and does not increase the norm. Therefore, the restriction of our problem to the class of real quasipolynomials does not change its value." On p. 4 the paper defines RP_h as the real linear combinations of t^m e^(−α_k t) cos β_k t and t^m e^(−α_k t) sin β_k t, where h_k = α_k + iβ_k.

*Claim (PROVED).* With this definition the remark is false for n = 1, ℓ = 1, h = (1+i)/√2 (which lies in D).

*Proof.* Write a = 1/√2. Since P_h = {c e^(−ht)} and Re h > 0, every p in P_h has ‖p‖\_∞ = |c| and ‖p′‖\_∞ = |c||h|, so M_1(h) = |h| = 1. Now take q(t) = e^(−at)(3 sin at − cos at), which is in RP_h. With s = at, q = e^(−s)(3 sin s − cos s) and dq/ds = e^(−s)(4 cos s − 2 sin s). So the critical points on s > 0 are s_k = s_0 + kπ (k ≥ 0), where s_0 = arctan 2, and there sin s_0 = 2/√5 and cos s_0 = 1/√5. This gives |q(s_k)| = √5 e^(−s_0 − kπ) ≤ √5 e^(−s_0). Since s_0 > arctan √3 = π/3 and 2π/3 > 2 > ln 5, we get √5 e^(−s_0) < √5 e^(−π/3) < 1. Also q(0) = −1 and q → 0 as t → ∞, so ‖q‖\_∞ = 1 exactly. But q′(0) = a · (4 cos 0 − 2 sin 0) = 4a = 2√2 > 1 = M_1(h)‖q‖\_∞. ∎ (A numerical check on [0, 60] gives max |q| = 1.0000 and q′(0) ≈ 2.8284.)

*Where the proof breaks.* It shows only that M_ℓ(h) is at most the value over RP_h. Real parts of members of P_h need not lie in P_h, so RP_h is not a restriction of the problem.

*Other reading.* If RP_h is read as the real-valued members of P_h, the inequality holds on RP_h but sharpness fails: for the h above, RP_h = {0}.

*Repair.* If h is closed under conjugation, multiplicities included, then the two readings agree, P_h contains the real parts of its members, and the paper's argument is correct. This covers real h, and h = −sp(A) for a real matrix A. If M were taken over RP_h, as the remark allows, Conjecture 1 would already fail at n = 1, because 2√2 > 1 = m_{1,1}.

## Claim

Only **ℓ = 1** (the first derivative). Write D for the right half-disc above, so D_n = D^n.

| n | Statement | Basis |
|---|---|---|
| n ≥ exp(10^13) | M_{1,n} = m_{1,n}; on D^n, (1, …, 1) is the only maximiser | Paper proof, explicit threshold: [NOTE7b.md](NOTE7b.md), Theorem Q |
| n ≥ some n_0 that is **not computed** | the same | Paper proof by compactness: [NOTE5b.md](NOTE5b.md), Theorem P. Implied by the row above; kept as a second route, which shares tools with it |
| n = 3 | M_{1,3} = m_{1,3} | [NOTE6.md](NOTE6.md) plus an interval certificate: [CERT-IVb.md](CERT-IVb.md) with the change in [CERT-TAYLOR.md](CERT-TAYLOR.md). The first version assumed that mpmath.iv's exp, sin, cos and pi are accurate; since 29 December 2026 they are computed with proved error bounds instead. Basic computer arithmetic is still trusted (list in CERT-TAYLOR.md, section 4) |

## Open, and not claimed

- **ℓ = 1 with 4 ≤ n < exp(10^13): open.**
- **Every ℓ ≥ 2: not settled here.** This includes ℓ = 2, which the source's stability application uses, so nothing here gives a step-size bound.
- n = 1 is trivial. n = 2 is not part of this claim: an earlier working note, not included here, treats it, and only an AI of the same family as its author reviewed it.
- No smaller threshold than exp(10^13). The threshold is far beyond any finite check.
- No counterexample was found. That is not evidence of a proof for the open range.
- No novelty and no priority beyond "no earlier proof found in the sources listed" in [PRIOR-ART.md](PRIOR-ART.md), and that search was limited.
- No human review and no Lean formalisation.

## Which file proves what

| File | Contents |
|---|---|
| [NOTE7b.md](NOTE7b.md) | Theorem Q: n ≥ exp(10^13). Theorem K' (large total deficit). Corollary Q' (the same bound on the closed half-disc) |
| [NOTE5b.md](NOTE5b.md) | Theorem P: n ≥ n_0, not computed. Corollary P' (closed half-disc, its own uncomputed n_0'). NOTE7b uses parts of it: the structure of the extremal function, the set-up and the list of tools (sections 1, 3, 4, 5, 10) |
| [NOTE6.md](NOTE6.md) | Exact weights by a matrix integral, the neighbourhood theorem (Theorem 1'), the torus principle (Theorem 2) and the n = 3 nodes (Lemma 3). NOTE7b also uses its section 2 |
| [CERT-IVb.md](CERT-IVb.md) | The n = 3 certificate, first version: what a CERTIFIED output proves, rounding rules, two run receipts, trust list |
| [CERT-TAYLOR.md](CERT-TAYLOR.md) | The change that removes the trust assumption: error bounds, two run receipts, cross-check, what is still trusted |
| [verify/](verify/README.md) | Both certificate programs, their run logs and the cross-check |
| [PROVENANCE.md](PROVENANCE.md) | Who wrote and reviewed what, the fixes, the edits made for this package, and a Lean statement |
| [PRIOR-ART.md](PRIOR-ART.md) | What was searched and what was not |

**Reading the notes.** They are dated working notes. Where they say NOTE5, NOTE7 or CERT-IV, read NOTE5b, NOTE7b and CERT-IVb. NOTE6 was written before the certificate ran: its "unreviewed" and "not run" sentences are out of date (see the pointer line under its title, and PROVENANCE.md). Other references (NOTE.md to NOTE4, NOTE8, test_iv.py, the check scripts, the working log) point to files that are **not included**; the notes cite some of them for notation, cross-checks and side results.

## Credits and related work

- **V. Yu. Protasov**: the conjecture, and the real-exponent case. Theorem 2 of the source gives m_{ℓ,n} = |T^(ℓ)(0)| for T(t) = e^(−t) R_{n−1}(t), where R_{n−1} is the Chebyshev polynomial with Laguerre weight. The proofs here use it.
- V. Yu. Protasov and R. Jungers, [arXiv:1407.3927](https://arxiv.org/abs/1407.3927): an earlier, weaker form of the conjecture.
- V. Yu. Protasov and R. Kamalov, [arXiv:2403.16330](https://arxiv.org/abs/2403.16330), "Chebyshev approximation by non-Chebyshev systems": related work with algorithms for non-Chebyshev systems, including complex exponentials. We saw no proof or disproof of Conjecture 1 in it.
- Cited tools are listed in PROVENANCE.md.

## Status

| Field | Status |
|---|---|
| Source of the question | arXiv:2209.12250v1, Section 2, Definition 1 and Conjecture 1 |
| Result | Partial theorem for ℓ = 1; 4 ≤ n < exp(10^13) and every ℓ ≥ 2 not settled |
| Review | GPT Sol (OpenAI) on the frozen text: large n "holds with fixes", n = 3 "holds" under the trust assumption of the first certificate; fixes then checked by Claude and by a second GPT Sol run; second version of the certificate: mathematics and code "hold" (GPT Sol, 29 December 2026); details in [PROVENANCE.md](PROVENANCE.md) |
| Human peer review | Not done |
| Computation | n = 3 interval certificate, two versions, each run twice; floating-point sanity checks elsewhere |
| Novelty | Unestablished; bounded [prior-art search](PRIOR-ART.md); GitHub search complete, no earlier proof found |
| Lean formalisation | None |
| Release | Work in progress |

All text and proofs were produced by AI models, coordinated by Theo7c. AI review is not peer review.
