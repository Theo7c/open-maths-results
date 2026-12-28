# Does the disc minimise the first Robin eigenvalue with perimeter scaling?

**Status: work in progress, not checked by a human.** Lean checks the counterexample at α = 1 and, with smooth (C¹) trial functions, Theorems 1 and 2. Theorem 3 and Corollary 4 are paper proofs, reviewed by AI only. Novelty is not established and no priority is claimed.

**Setting.** For a bounded convex domain Ω in the plane with area A and perimeter L, let λ₁(Ω;β) be the first eigenvalue of the Laplacian with Robin boundary condition ∂u/∂ν + βu = 0, and let F(Ω;α) = A·λ₁(Ω;α/L).
Freitas and Laugesen conjectured that, for every real α, the disc has the smallest F among all such domains.

**The counterexample.** At α = 1 the triangle 0 < x < 1, |y| < x/100 has F ≤ 0.70, while the disc has F > 0.92. The proof is a few lines of calculus: see [section 1.1](disproof.md#11-a-short-self-contained-counterexample). So the conjecture, which is stated for every real α, fails.

**Claims.** Let α\* = 2π(j'₁,₁)² ≈ 21.2997, where j'₁,₁ is the first positive zero of J₁'.

| α | Is the disc a minimiser? | What is claimed | Checked by |
|---|---|---|---|
| α = 1 | **No** | the triangle above beats the disc | [Lean](lean/README.md), and AI review |
| α < 0 | **No** | F has no lower bound (infimum −∞), already among triangles. Not claimed as new: it follows quickly from known thin-domain estimates ([related work](RELATED-WORK.md)) | [Lean](lean-theorems-1-2/README.md), and AI review ([Theorem 1](disproof.md)) |
| α = 0 | trivially (F = 0 for every shape) | - | - |
| 0 < α < α\* | **No** | thin triangles beat the disc; the infimum is at most α/2 | [Lean](lean-theorems-1-2/README.md), and AI review (Theorem 2) |
| 0 < α ≤ 1/25 | **No** | the infimum is exactly α/2, and no convex domain attains it | AI review only (Theorem 3) |
| α ≥ α\* | **not settled here** | - | - |

**Where the conjecture is stated.** In [arXiv:1811.05573v2](https://arxiv.org/abs/1811.05573v2) (Section 1; it was added in version 2) and in the survey [arXiv:1905.07658](https://arxiv.org/abs/1905.07658) (Conjecture D).
It is **not** in the printed version of the first paper, Canad. J. Math. 72 (2020), 1024-1043. The printed version of the survey, J. Math. Phys. 60 (2019), 121507, was not read.

**What is not claimed.** Nothing for α ≥ α\*, and nothing in higher dimensions. The other results and conjectures in the two papers are not affected.

| Field | Status |
|---|---|
| Paper proof | [disproof.md](disproof.md) |
| Lean | Partial. [lean-theorems-1-2/](lean-theorems-1-2/README.md): section 1.1 and Theorems 1 and 2, with C¹ trial functions; that these give the usual H¹ eigenvalue is not proved in Lean. [lean/](lean/README.md): the earlier package, α = 1 only |
| Review | One Gemini and one GPT 6.3 Astra review: every theorem holds. One separate Gemini derivation. Gemini Helium compared the Lean statements for section 1.1 and Theorems 1 and 2 with the note: they match, with stated limits. See [PROVENANCE.md](PROVENANCE.md) |
| Human peer review | Not done |
| Novelty | Not established; bounded search, see [RELATED-WORK.md](RELATED-WORK.md) |
| Computer checks | `python checks/disproof_check.py` (Python 3, standard library, about 4 seconds): floating point, supporting only. The proofs do not depend on it |
