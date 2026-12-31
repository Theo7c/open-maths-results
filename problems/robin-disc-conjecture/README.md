# Does the disc minimise the first Robin eigenvalue with perimeter scaling?

**Status: AI-written and AI-reviewed, not checked by a human.** Lean proves that thin triangles beat the disc for the usual H¹ first Robin eigenvalue for every α < 0 and every 0 < α < α\* ([report](lean/REPORT.md)). Theorem 3 and Corollary 4 are written proofs, reviewed by AI only. Novelty is not established and no priority is claimed.

**Setting.** For a bounded convex domain Ω in the plane with area A and perimeter L, let λ₁(Ω;β) be the first eigenvalue of the Laplacian with Robin boundary condition ∂u/∂ν + βu = 0, and let F(Ω;α) = A·λ₁(Ω;α/L).
Freitas and Laugesen conjectured that, for every real α, the disc has the smallest F among all such domains.

**The counterexample.** At α = 1 the triangle 0 < x < 1, |y| < x/100 has F ≤ 0.70, while the disc has F > 0.92. The proof is a few lines of calculus: see [section 1.1](disproof.md#11-a-short-self-contained-counterexample). So the conjecture, which is stated for every real α, fails.

**Claims.** Let α\* = 2π(j'₁,₁)² ≈ 21.2997, where j'₁,₁ is the first positive zero of J₁'.

| α | Is the disc a minimiser? | What is claimed | Checked by |
|---|---|---|---|
| α = 1 | **No** | the triangle above beats the disc | [Lean](lean/REPORT.md), and AI review |
| α < 0 | **No** | F has no lower bound (infimum −∞), already among triangles. Not claimed as new: it follows quickly from known thin-domain estimates ([related work](RELATED-WORK.md)) | [Lean](lean/REPORT.md), and AI review ([Theorem 1](disproof.md)) |
| α = 0 | trivially (F = 0 for every shape) | equality | Lean (`FH_zero`) |
| 0 < α < α\* | **No** | thin triangles beat the disc; the infimum is at most α/2 | [Lean](lean/REPORT.md), and AI review (Theorem 2) |
| 0 < α ≤ 1/25 | **No** | the infimum is exactly α/2, and no convex domain attains it | written proof with AI review only (Theorem 3; Corollary 4 likewise) |
| α ≥ α\* | **not settled here** | - | - |

**Where the conjecture is stated.** In [arXiv:1811.05573v2](https://arxiv.org/abs/1811.05573v2) (Section 1; it was added in version 2) and in the survey [arXiv:1905.07658](https://arxiv.org/abs/1905.07658) (Conjecture D).
It is **not** in the printed version of the first paper, Canad. J. Math. 72 (2020), 1024-1043. The printed version of the survey, J. Math. Phys. 60 (2019), 121507, was not read.

**What is not claimed.** Whether the disc is minimal for finite α ≥ α\* is left open here. Nothing in higher dimensions. The other results and conjectures in the two papers are not affected.

| Field | Status |
|---|---|
| Paper proof | [disproof.md](disproof.md) |
| Lean | Full (disproof). [lean/](lean/REPORT.md): section 1.1 and Theorems 1 and 2 for the H¹ eigenvalue, disproving both arXiv formulations. Theorem 3 and Corollary 4 are not in Lean. Earlier packages: [lean-theorems-1-2/](lean-theorems-1-2/README.md) (C¹ trial functions), [lean-alpha1/](lean-alpha1/README.md) (α = 1) |
| Review | Of the H¹ package: GPT 6.2 Sol, pass with fixes, rebuilt and replayed all 18 modules. Earlier, of the paper proof and C¹ statements: Gemini and GPT 6.3 Astra reviews, a separate Gemini derivation, and a Gemini Helium comparison of the C¹ statements. See [PROVENANCE.md](PROVENANCE.md) and the [H¹ review](reviews/review-gpt-sol.md) |
| Human peer review | Not done |
| Novelty | Not established; bounded search, see [RELATED-WORK.md](RELATED-WORK.md) |
| Computer checks | `python checks/disproof_check.py` (Python 3, standard library, about 4 seconds): floating point, supporting only. The proofs do not depend on it |
