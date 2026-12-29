# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof and programs | Claude (Anthropic) | - |
| Reviews of the parts | fresh Claude instances (same family) | each holds, some after fixes; a first floating-point certificate was replaced by the exact one |
| Review of the whole proof in one file | fresh Claude Opus instance (same family) | holds with wording and record fixes, applied; no mathematical error or gap between the parts found |
| Second program for the computed main region | another Claude instance | agrees; same family, so not independent in that sense |
| Review by a different model family | GPT Sol (`gpt-6.2-sol`, medium effort, read-only) | **holds with fixes**, on the text before the fixes. It read the logs of the two full cell sweeps but did not rerun them. UNCHECKED by Sol: the earlier rectangle result (paper not opened) and the equivalence of the Lean min-max definition with the Neumann eigenvalue (Lean not compiled) |
| Fixes from that review | Claude | applied, and reviewed by Claude (same family) |
| Second look by the other family | GPT Sol, read-only, changed text only | **holds** on all five changed points. It did not run the programs or reread the unchanged proof |
| Programs run again | Claude, 29 December, another computer and other library versions | all four pass; same cell counts and smallest margin for the main program |
| Search for earlier work | Claude and, for earlier stages, Gemini (Google) | bounded; see [prior art](PRIOR-ART.md) |

Earlier exploration of this problem also used Gemini. The proof here does not rely on those results.

**Changes after the whole-file review.** proof.md is the reviewed text plus the fixes from that review (not rechecked), a new status paragraph, the rectangle credit, machine names and file hashes removed, file locations updated. Added or rewritten after that review: the paragraph on the second program, the "By hand only, not by script" list, a reworded row in the section 8 table and a longer note on out-of-date script comments. A later same-family (Claude) reading of the package found no mathematical error and no gap in the case split; its wording fixes are applied; that text is part of what GPT Sol later reviewed. After GPT Sol's second look only status lines, dates and the record of searches were edited.

**Relies on (not proved here).** The min-max principle, the differential equation of the Bessel function J₀, the first 20 decimals of π, Python integer, Fraction and math.isqrt arithmetic, numpy's object-array operations on those integers, and the correctness of the programs.

## Lean

None. Below is a target statement only. **It has not been compiled or type-checked** and may need changes (Lean 4 with Mathlib). Mathlib is not assumed to provide Neumann eigenvalues, so μ₃ is written as a min-max value over C¹ functions on the plane restricted to Ω, which for these domains is intended to equal the usual one. That equivalence is itself unproved in Lean and UNCHECKED by Sol. The vertices are a, a + v, d + t v, d; t = 0 gives a triangle.

```lean
open MeasureTheory

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Third Neumann eigenvalue, counted from μ₁ = 0, as a min-max value. -/
noncomputable def neumannMu3 (Ω : Set E2) : ℝ :=
  sInf {L : ℝ | ∃ u : Fin 3 → E2 → ℝ, (∀ i, ContDiff ℝ 1 (u i)) ∧
    ∀ c : Fin 3 → ℝ, c ≠ 0 →
      0 < ∫ x in Ω, (∑ i, c i * u i x) ^ 2 ∧
      ∫ x in Ω, ‖fderiv ℝ (fun y => ∑ i, c i * u i y) x‖ ^ 2
        ≤ L * ∫ x in Ω, (∑ i, c i * u i x) ^ 2}

def trapezoid (a d v : E2) (t : ℝ) : Set E2 :=
  interior (convexHull ℝ {a, a + v, d + t • v, d})

noncomputable def trapezoidPerimeter (a d v : E2) (t : ℝ) : ℝ :=
  ‖v‖ + ‖(d + t • v) - (a + v)‖ + ‖t • v‖ + ‖d - a‖

theorem neumannMu3_trapezoid (a d v : E2) (t : ℝ) (ht : 0 ≤ t)
    (hnd : LinearIndependent ℝ ![v, d - a]) :
    neumannMu3 (trapezoid a d v t) * trapezoidPerimeter a d v t ^ 2 ≤ 36 * Real.pi ^ 2 ∧
    (neumannMu3 (trapezoid a d v t) * trapezoidPerimeter a d v t ^ 2 = 36 * Real.pi ^ 2 ↔
      t = 1 ∧ inner ℝ v (d - a) = 0 ∧ (‖v‖ = 2 * ‖d - a‖ ∨ ‖d - a‖ = 2 * ‖v‖)) := by
  sorry
```
