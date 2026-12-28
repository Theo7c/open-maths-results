# Provenance of the Tsallis partial subadditivity proof

> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed.

28 December 2026. This page covers [proof.md](proof.md) and [proof2.md](proof2.md).

**Status: paper proof, reviewed by AI only; not human-peer-reviewed; no Lean; novelty unestablished.** AI review is not peer review.

## Steps and reviews (times UTC)

| Step | By | Result | Limit |
|---|---|---|---|
| proof.md (Proposition A, Theorems 1–3) | Claude Opus 5.6 (Anthropic) | written by about 12:02 | Theorem 3 and Theorem 2 were later not needed |
| First review of proof.md | Gemini (Google), 12:08 | Proposition A, Lemma B and Theorems 1–3 all hold; no counterexample; four wording notes | proof.md only, before the wording notes; one round |
| proof2.md (Theorems 4–5) | Claude Opus 5.6, a second solver | claims all q > 1, including T not commuting with ρ1 | |
| First review of proof2.md | Claude Opus 5.6, read-only, 12:41 | holds (all lemmas, Theorems 4–5, the direction of Proposition A used); one rounding fix (θ ≤ 0.523 for 6 < r ≤ 7), applied | same model family as the author; numerics not run; no novelty check |
| Gemini wording notes applied to proof.md | Claude, 15:53 | wording only, no mathematical change: self-duality of S_q irreducibles stated; Σ c_k < ∞; trace Jensen for any convex f and isometry; k_ij when l_i = l_j | all four edits are in sections 3–4, which the final review did not need to check |
| Final review, proof.md and proof2.md (frozen text) | GPT Sol (codex `gpt-6.2-sol`, medium effort), read-only, 15:56 | **HOLDS**: full answer for every real q > 1, all finite dimensions, all ρ12, all T ≥ 0 | did not check the journal wording, prior art, or the superseded sections (proof.md sections 3–4); three cosmetic notes, below |
| Out-of-date status lines corrected in the package copy (proof.md lines 3-4 and section 5; proof2.md line 3), 28 Dec 2026 | Claude | status and cross-reference wording only, no mathematical change | not seen in the final review; read afterwards by GPT Sol, next row |
| Check of the wording changes | GPT Sol (same model, a new run), read-only, about 20:59 | the four Gemini edits and the status changes preserve the mathematics; Theorems 1, 4 and 5 cover every real q > 1; the Lean target below states the claim faithfully. Two wording fixes, in the README and on this page, applied | did not reread the journal article, run the numerical checks or compile Lean |

The final reviewer was told that the journal does not state the range of q beside (8), and was told not to open the working notes or earlier reviews. It remarked that the inequality fails for q < 1 on full-rank product states, which supports q > 1 as the range. That remark is not part of the claim here.

**Exact versions.** proof.md and proof2.md are the text the final review read, changed only by the status-line and cross-reference corrections listed in the table above. SHA-256 of the files here: proof.md `18589246d0de3c38295e49a772f8b34a8eff327ecb08b1ccdc51d2a3f2b9f9f2`, proof2.md `246755b491067e4f70de658d300451840cdf4db5830fe782d91bfa5db11ec84b`. They differ from the files read in the last GPT Sol check (`805d1e3426cd7f108222c4fbb51dec1bc88967ee69ed7a2f7a3783f40fb576a8` and `cbc392db49755283dacf4aaa8178d8bd4a6e620939c189a1d79cf91290982d1a`) only by backslashes that make formulas display correctly. The working repository is not published.

## Lean target

No Lean proof exists. The intended Lean 4/Mathlib signature (statement only; it has not been compiled):

```lean
import Mathlib

open Matrix Kronecker
open scoped ComplexOrder

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Reduced density matrices (partial traces). -/
def ptr2 (ρ : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ := fun i i' => ∑ j, ρ (i, j) (i', j)
def ptr1 (ρ : Matrix (n × m) (n × m) ℂ) : Matrix m m ℂ := fun j j' => ∑ i, ρ (i, j) (i, j')

/-- q-logarithm by continuous functional calculus: log_q x = (x^(q-1) - 1)/(q-1). -/
noncomputable def logq {k : Type*} [Fintype k] [DecidableEq k] (q : ℝ) (A : Matrix k k ℂ) :
    Matrix k k ℂ :=
  (q - 1)⁻¹ • (cfc (fun x : ℝ => x ^ (q - 1)) A - 1)

axiom besenyei_petz_partial_subadditivity (q : ℝ) (hq : 1 < q)
    (ρ : Matrix (n × m) (n × m) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (T : Matrix n n ℂ) (hT : T.PosSemidef) :
    0 ≤ ((T ⊗ₖ (1 : Matrix m m ℂ)) * ρ *
        (logq q ρ - logq q (ptr2 ρ) ⊗ₖ (1 : Matrix m m ℂ)
          - (1 : Matrix n n ℂ) ⊗ₖ logq q (ptr1 ρ))).trace
```

Under `ComplexOrder`, `0 ≤ z` means z is real and non-negative, as in the source. `x ^ (q - 1)` is `Real.rpow`, which is 0 at x = 0 for q > 1.

## Known cosmetic notes, not applied

From the final review. Applying them would change the reviewed text.

1. Mark the gap in section 5 of proof.md as superseded by proof2.md, and retitle proof2.md for all real r > 1.
2. In proof2.md section 3, Lemma 3: R_t ≥ tR > 0 for 0 < t ≤ 1; extend to t = 0 by continuity.
3. In proof2.md section 6, Case 1: replace "hand arithmetic" with exact rational comparisons (Φ(3/2) = 1.4974… < 3/2 at θ = 0.482; chain 0 → 0.5 → 0.82 → 1.04).

## Numerical checks

All are floating point. None is a proof. No output file was kept; the figures below come from the working log. Nothing was rerun for this page.

| Check | Exact scope | Recorded result |
|---|---|---|
| [verify/check_proof2.py](verify/check_proof2.py) | The constants of proof2.md section 6 (Φ at r = 7; the recursion values for r0 = 3, 4, 5, 6; the two Case 2(b) inequalities on 20,000 points r in [3, 200]), and random samples of (T) for r ≤ 2, Lemma 3 and (V) for r > 2, and the hypothesis of Lemma 1; block sizes d = 2, 3; r in {1.05, 1.3, 1.5, 1.8, 2, 2.3, 3, 3.5, 4.4, 6, 9, 15}; time-limited, seed 5 | 12,189 samples, no violation; 20 s |
| Search for a violation of (L_r), script `min_L.py` (not included) | r in {0.3, 0.5, 1, 1.2, 1.5, 1.8, 2, 2.5, 3.5, 6.5}; dimensions (2,2), (2,3), (3,2); 52–236 starts per case; 45 s in all | no violation; minima 2e-13 to 8e-10 |
| Final reviewer's own checks (code not kept) | 1,400 checks; q in {1.3, 2, 2.5, 3, 3.7, 7.5, 20.25}; dimensions 2–3 | smallest eigenvalue of L_r −1.7e-14 (rounding level) |

A step-by-step script, `check_steps.py`, was written for proof.md and **not run**.

## What it depends on

Cited, not re-proved: the Löwner–Heinz theorem; the Hansen–Pedersen trace Jensen inequality and the Murnaghan–Nakayama rule (used only in sections 3–4 of proof.md); operator convexity of x^r for 1 ≤ r ≤ 2; the Schur product theorem and weighted AM–GM.

## Third-party material

No third-party paper is reproduced. Earlier results are cited and summarised in our own words.
