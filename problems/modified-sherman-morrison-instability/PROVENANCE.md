# Provenance

Every step was done by AI models. No human mathematician has checked this work.

**Theorem D (main result): review history**

- Written by Claude Opus 5.6 (Anthropic).
- Reviewed once by a fresh Claude Opus 5.6 reviewer: the same model family. Verdict: holds with fixes. The fixes were to wording and scope (B is well conditioned only for large p; a proof that the solver assumption holds; "not unconditionally forward stable: it fails with GEPP" as the headline, with the open cases listed; the limit about fusing Steps 7 and 8 stated beside the theorem) and to a check script that depended on another file.
- The fixes were applied by Claude Opus 5.6, including the written proof that assumption (3) holds with c_s = 1.
- Latest review: the whole package, in the version that first put Theorem D at the front, by a Claude reviewer (same family; exact model and report not on file here). Verdict: holds with fixes. It pointed out that Theorem D survives fusing Steps 7 and 8, and outlined the argument; the package had wrongly listed that case as open. The other fixes: two norm bounds asserted in the check script, the algorithm's number in the PDF, the ω_s omission in the Lean target, and links to an internal file.
- Claude Opus 5.6 re-derived the fusion argument, wrote it out as the corollary to Theorem D, added its exact check, and applied the other fixes. The corollary was then rechecked (see the end of this file).
- Final review by another model family: GPT Sol (`gpt-6.2-sol`, medium effort, read-only, no code run), of the whole package on 28 December 2026. The proof.md it read has SHA-256 `297ef5bdd7def72d6df6d3d38c2c9f11957edec86309c51cb5956ab8af39841e`; proof.md here has `32671de4d7fe30b53e628557e7479a14e181bdd3fa1b3d25d624a572853c6889` and differs in four wording changes in section 6. Verdict: Theorem D holds with fixes (wording only); the fused corollary and Theorems A, B and C hold; no fatal error or proof gap. It reported Govaerts's algorithm BEC2 as direct prior art (see [prior art](PRIOR-ART.md)). The wording fixes made after it have not been re-reviewed.

**Theorems A, B and C**

| Item | Written by | Reviewed by | Verdict and limits |
|---|---|---|---|
| Theorem A (model (3)) | Gemini (Google) | Claude Sonnet 5.6 (Anthropic; a different family from the author; it also coordinated the work, so not a fresh reviewer) | holds under (3): all eight steps, residual and exponents traced by hand. The reviewer narrowed the scope: it shows that no proof can follow from (3) alone, not that a concrete solver fails. No numerics |
| Theorem B (GEPP, row order) | Gemini | Claude Sonnet 5.6 (a different family from the author; it also coordinated the work) | holds; binary64 run for k = 18 to 21. The trace was read there, not re-derived line by line (done later, see below) |
| Theorem C (GEPP, column order), first version | Gemini | Claude (probably Claude Sonnet 5.6; the exact model was not recorded) | holds with fixes |
| Theorem C, fixes (Steps 6-8 written out, norm bound, scope) | Claude | Claude (same family; reviewer's model not recorded) | holds. No numerical run at the time |

**Record of the Theorem C reviews.** Only their verdicts are on file, not the reviewers' reports, so we count Theorem C as reviewed by the same family only.

**Package text.** The first version, with Theorems A to C only, was written by Claude Opus 5.6. A fresh Claude Opus 5.6 reviewer (same family as the package's author and the earlier reviewers) then read it at its first commit: all three theorems hold, with wording fixes, which Claude Sonnet 5.6 applied. A further fresh Claude Opus 5.6 reviewer rechecked that wording (no false mathematics found; more wording fixes, applied by Claude Sonnet 5.6 and not rechecked). It compared proof.md with the first versions (no mathematical discrepancy found), re-derived the traces of B and C for general p, and checked every p from 20 to 140 and every allowed k with its own exact-rational emulator (638 cases each, no failure). It ran `verify_gepp.py` for k = 18 to 21.

**Never reviewed.**

- Theorem D, its corollary and Theorems A to C by a human.
- The wording changes made after the final review.
- The prior-art search, by anyone other than the models that made it.

**Text changes made to Theorems A to C for this package** (reviewed only by the same-family package reviewer, as a whole).

1. Theorem B now assumes that the vector p is rounded and stored before Step 8. The first version said that fused multiply-add gives identical results, but it did not treat a fusion of Steps 7 and 8. The review of Theorem C found that such a fusion breaks the same trace there.
2. Theorem B now takes k = floor(2p/5) for the divergence. The first version said divergence follows for every allowed k, which is false for the smallest k: there 3k - p stays at most 3.
3. Theorem A: the first version proved the singular value bounds for h < 2^-4, which misses part of the stated range. The same inequalities are now stated for h < 0.1. An interval that wrongly excluded its endpoint at a = 2/5 was corrected.
4. A wrong side remark on the size of the binary64 error in Theorem B, noted by its reviewer, was dropped.
5. Remarks marked unchecked or heuristic by the reviewer (a second variant of Theorem A; that n = 3 is the least possible size) were left out.
6. Notation was changed, and a few one-line reasons were added where the first versions only asserted a step (for example the upper bound on the order of κ₂(B) in Theorem C).

**Relies on (cited, not proved here).** Sterbenz's lemma, the Sherman-Morrison formula, IEEE 754 rounding.

**Computation.** See [checks](checks/README.md).

**Lean.** None. Below is a target statement for Theorem D (column-oriented order). **Not compiled**, so it may contain errors. It starts from U = A and L = P = I; a full formalisation would also define GEPP and prove that it returns these factors for A. It leaves out:

- the claim for every other order of the row sums;
- the claim about assumption (3);
- the stronger backward error bound: the last line bounds ω, with ||B|| in the denominator, not ω_s, with ||A|| + ||u|| ||v||, which is what Theorem D proves;
- the corollary (Steps 7 and 8 fused).

```lean
import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MSM

/-- Nearest integer, ties to even. -/
noncomputable def roundEven (x : ℝ) : ℤ :=
  if x - ⌊x⌋ < 1 / 2 then ⌊x⌋
  else if 1 / 2 < x - ⌊x⌋ then ⌊x⌋ + 1
  else if Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1

/-- Spacing of `p`-bit floats in the binade of `x`, for `x ≠ 0`. -/
noncomputable def ulp (p : ℕ) (x : ℝ) : ℝ := (2 : ℝ) ^ (Int.log 2 |x| + 1 - (p : ℤ))

/-- Round to nearest even, `p` bits, unbounded exponent range. -/
noncomputable def fl (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (roundEven (x / ulp p x) : ℝ) * ulp p x

abbrev V := Fin 3 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def nrm (x : V) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- Column-oriented back substitution with an upper triangular `U`. -/
noncomputable def colSolve (p : ℕ) (U : M) (c : V) : V :=
  let x₂ := fl p (c 2 / U 2 2)
  let c₁ := fl p (c 1 - fl p (U 1 2 * x₂))
  let c₀ := fl p (c 0 - fl p (U 0 2 * x₂))
  let x₁ := fl p (c₁ / U 1 1)
  let c₀' := fl p (c₀ - fl p (U 0 1 * x₁))
  ![fl p (c₀' / U 0 0), x₁, x₂]

noncomputable def flDot (p : ℕ) (a c : V) : ℝ :=
  fl p (fl p (fl p (a 0 * c 0) + fl p (a 1 * c 1)) + fl p (a 2 * c 2))

/-- Algorithm 3 (HTML version; 3.2 in the PDF) with every operation rounded; Step 7 is rounded before Step 8. -/
noncomputable def msm (p : ℕ) (U : M) (u v b : V) : V :=
  let y := colSolve p U b
  let z := colSolve p U u
  let β := fl p (1 + flDot p v z)
  let θ := fl p (flDot p v y / β)
  let d : V := fun i => fl p (b i - fl p (u i * θ))
  let w := colSolve p U d
  let θ₁ := fl p (fl p (flDot p v w - θ) / β)
  fun i => fl p (w i - fl p (z i * θ₁))

noncomputable def matA (k : ℕ) : M :=
  !![(2 : ℝ) ^ (-(k : ℤ)), 1, 1; 0, 1, 1; 0, 0, (2 : ℝ) ^ (-(k : ℤ))]

noncomputable def del (p k : ℕ) : ℝ := 5 / 8 * (2 : ℝ) ^ ((k : ℤ) - p)

theorem theoremD (p k : ℕ) (hp : 20 ≤ p) (h₁ : p < 3 * k) (h₂ : 5 * k ≤ 2 * p) :
    let u : V := ![0, del p k, 1]
    let v : V := ![3, 0, 0]
    let b : V := ![(2 : ℝ) ^ (-(k : ℤ)), 3 * del p k, 3]
    let B : M := matA k + vecMulVec u v
    let xs : V := ![1, 0, 0]
    let x := msm p (matA k) u v b
    let e : ℝ := (2 : ℝ) ^ (-(p : ℤ))
    let κ := ‖B‖ * ‖B⁻¹‖
    IsUnit B.det ∧ B *ᵥ xs = b ∧
    e * κ < 30 * (2 : ℝ) ^ (2 * (k : ℤ) - p) ∧
    26 * (2 : ℝ) ^ (5 * (k : ℤ) - 2 * p) < nrm (x - xs) / nrm xs ∧
    26 / 30 * (2 : ℝ) ^ (3 * (k : ℤ) - p) < nrm (x - xs) / nrm xs / (e * κ) ∧
    1 / 23 * (2 : ℝ) ^ (3 * (k : ℤ) - p) * e < nrm (b - B *ᵥ x) / (‖B‖ * nrm x + nrm b) := by
  sorry

end MSM
```

**Recheck of the fused-step corollary.** A fresh Claude Sonnet 5.6 reviewer (same family): holds, no fixes required; constants checked by hand (margin thin) and its own exact-rational check of 11,080 cases passed. The review by another model family came after this (see above).
