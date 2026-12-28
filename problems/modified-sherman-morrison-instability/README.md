# Is the modified Sherman-Morrison algorithm stable?

B. Hashemi and Y. Nakatsukasa, *Error bounds for the Sherman-Morrison formula and its modification with improved stability*, [arXiv:2609.12266v1](https://arxiv.org/abs/2609.12266v1), end with this question about their modified Sherman-Morrison algorithm (MSM; Algorithm 3 in the arXiv HTML version, Algorithm 3.2 in the PDF) for (A + uv^T)x = b:

> "An unconditional proof — or disproof — of the backward or forward stability of MSM remains elusive, and we leave both as open questions for future work"

**Candidate full answer: a disproof of both, for solves by Gaussian elimination with partial pivoting (GEPP).** MSM is not unconditionally forward stable, and not unconditionally backward stable: both fail with GEPP, for row-oriented and for column-oriented triangular solves (Theorem D).

**Still open:**

- solves by QR;
- complete or rook pivoting;
- extra conditions on A, for example that it has no tiny pivots.

These are worst-case examples. They say nothing about how MSM behaves on typical problems.

*Status, 28 December 2026: work in progress, a candidate answer. Written by AI. Theorem D has been reviewed by Claude, the model family that wrote it, and once by another family (GPT Sol), which found that the theorem and its corollary on fused operations hold, with wording fixes; those fixes have not been re-reviewed. Theorem D, its corollary and the failure of both kinds of stability with GEPP are [Lean-verified](lean/README.md); Theorems A to C are not. No human has checked the work, or that the Lean statement matches the question. We do not claim it is new: the algorithm itself goes back to Govaerts (1991), who already reported large numerical errors for it. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0.*

## What the paper means by stable

From section 4.3: "Recall that an algorithm for solving Bx = b is backward stable, if its relative backward error is no larger — up to a modest constant — than machine epsilon, i.e., its computed solution x̂ satisfies ω(x̂) = O(ε_M). Also, an algorithm for solving Bx = b is said to be forward stable, if its relative forward error is no worse than what a backward stable method would produce, i.e., when the computed solution x̂ satisfies

$$\frac{\|\widehat{x}-x\|}{\|x\|}=\mathcal{O}(\epsilon_{M}\kappa(B))."$$

Here B = A + uv^T. The paper assumes that each linear solve is backward stable: there exist a modest constant c_s, a matrix and a vector with

$$(A+\Delta_{1}A)\widehat{y}=b+\Delta_{1}b\quad\mbox{ with }\quad\|\Delta_{1}A\|\leq c_{s}\epsilon_{M}\|A\|,\quad\|\Delta_{1}b\|\leq c_{s}\epsilon_{M}\|b\|.$$

This is eq. (3) in the arXiv HTML version and (1.3) in the PDF. The experiments use GEPP: "To solve linear systems with A, we use LU decomposition with partial pivoting in SM, SMIR and MSM."

## The main result

**Theorem D.** Work in binary floating point with p-bit significands, p >= 20, rounding to nearest with ties to even, no overflow or underflow, ε_M = 2^-p. For each integer k with p/3 < k <= 2p/5 put h = 2^-k, δ = 5·2^(k-p-3) and

    A = [ h 1 1 ]     u = (0, δ, 1)^T,   v = (3, 0, 0)^T,   b = (h, 3δ, 3)^T.
        [ 0 1 1 ]
        [ 0 0 h ],

The exact solution is (1, 0, 0)^T. MSM, with one GEPP factorisation of A reused for its three solves, returns x̂ with

- relative forward error above 26·2^(5k-2p), which is more than (26/30)·2^(3k-p) times ε_M κ₂(B);
- backward error ω(x̂) above (1/23)·2^(3k-p) ε_M.

**Fused operations.** The theorem has the vector p of Step 7 rounded and stored before Step 8. If Steps 7 and 8 are one fused multiply-add, a corollary gives the same forward error bounds, and a backward error above (1/67)·2^(3k-p) ε_M.

With k = floor(2p/5), the factor 2^(3k-p) grows without bound as p grows, while ε_M κ₂(B) tends to 0. So no constant works for all precisions, which is what O(·) requires. For large p, B is well conditioned relative to the precision; for small p it is not (p = 20, k = 8: ε_M times the Frobenius condition number, an upper bound for ε_M κ₂(B), is about 1.5).

**The solver is not to blame.** GEPP gives L = I and U = A with no growth, and all three solves satisfy the paper's assumption (3) with c_s = 1: each is exact for a matrix A + ΔA with ||ΔA|| <= 0.3 ε_M ||A|| and an unperturbed right-hand side. This is proved in [proof.md](proof.md), section 6.

In double precision (p = 53, k = 21), a [short script](checks/double_vs_exact.py) gives ([full output](checks/outputs/double_vs_exact.txt)):

| | x₁ | x₂ | x₃ |
|---|---|---|---|
| exact | 1 | 0 | 0 |
| MSM, column-oriented GEPP solves | 0.999998 | -13.5396 | 13.5396 |

The relative error is about 19, while ε_M κ₂(B) is at most about 0.011.

## Which theorem covers what

| Triangular solve order | Backward stability | Forward stability |
|---|---|---|
| Row-oriented | fails: Theorems B and D | fails: Theorems B and D |
| Column-oriented (reference BLAS and LAPACK) | fails: Theorem D; also Theorem C, but only with ε_M κ₂(B) -> infinity | fails: Theorem D |

- **Theorem A** is about the solver assumption only: (3) alone does not imply backward or forward stability of MSM. Its perturbations are chosen by hand and differ between the solves.
- **Theorem B** is an earlier 3x3 example for row-oriented solves.
- **Theorem C** is an earlier 4x4 example for column-oriented solves. It left forward stability open; Theorem D settles that case.

## What is not claimed

- Theorems B and C assume that p is rounded and stored before Step 8. They are not treated with Steps 7 and 8 fused; only Theorem D is.
- Nothing about blocked or optimised triangular solves that do something other than add up the row sums in some order, or about other rounding modes.
- The paper does not state the order of its triangular solves. Theorem D covers both.
- Nothing contradicts the paper's error bounds or experiments. The authors report that MSM was backward stable in all of them, and that they could not construct an unstable example.
- For a single fixed precision, O(·) has no literal meaning; there the content is the explicit numbers above.
- In one computed experiment a random family of the same shape also failed, with and without fused operations ([checks](checks/README.md)). It was built to have two tiny pivots, so it is not evidence about typical problems. A rotated dense version of the Theorem A family showed no instability.

## Files

- [proof.md](proof.md): the four theorems and proofs.
- [lean/](lean/README.md): Lean proof of Theorem D and its corollary, with what it does not cover.
- [checks/](checks/README.md): scripts and their printed output.
- [PRIOR-ART.md](PRIOR-ART.md), [PROVENANCE.md](PROVENANCE.md).

## Credit

The algorithm, its error bounds, the growth factors and the question are due to Hashemi and Nakatsukasa.
