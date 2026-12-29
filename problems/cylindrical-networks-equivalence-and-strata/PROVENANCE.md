# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c. The notes were written on 28 December 2026 by Claude (Anthropic).

## What was reviewed, and by whom

| Note | Same family (Claude) | Different family |
|---|---|---|
| [NOTE.md](NOTE.md) | formulas of the source's Theorem 4.3 checked | **Gemini Helium** (Google), two rounds: holds after four minor fixes. By hand; it took the companion result as given and did not open the source PDF |
| [NOTE2.md](NOTE2.md) | holds with fixes, applied and rechecked | **GPT Sol** (OpenAI): holds with fixes, two justifications in §0 [R1] |
| [NOTE3.md](NOTE3.md) | holds with fixes, applied and rechecked | GPT Sol: holds |
| [NOTE4.md](NOTE4.md) | holds with six fixes, applied and rechecked | GPT Sol: holds |
| [NOTE5.md](NOTE5.md) | holds with fixes, including a gap in Step 0 of Theorem 22, since filled | GPT Sol: holds with fixes, a justification in Theorem 22, Step 0 [R2] |
| [NOTE6.md](NOTE6.md) | holds with ten fixes, applied | GPT Sol: holds with fixes, the factorization in Lemma 26 [R3] |
| [NOTE7.md](NOTE7.md) | holds with fixes; some are listed at the end of the note, to be read into the proofs | GPT Sol: holds with fixes, justifications in case (2ii), Lemma 34 and §5 (4) [R4] |

**After GPT Sol's review** Claude made the repairs marked [R1] to [R5] in the notes. [R1] to [R4] are justifications; [R5] states hypothesis (H) and the fixed boundary vertices inside the statements. Claude rechecked them. **GPT Sol then read the changes only: the repairs hold**, given the cited companion result. It asked for editorial fixes, which were made and not reviewed again.

## What was not checked

- GPT Sol did not read NOTE.md or the companion note from start to end, did not reread the repaired notes as a whole, and in its second look ran no scripts.
- The companion note on part (3′), [published separately](../cylindrical-networks-conductance-recovery/README.md), on which most positive results rest, was taken as given.
- The cited literature theorems were not proved again. Each note names those it uses.
- The source does not spell out its conventions for isolated interior vertices and for infinite lifted wires. GPT Sol read p. 20 of arXiv:1104.4998v1 and found that it supports reading (A) of "critical".
- Reviewers of the same family may share the author's mistakes.

## Changes for this page, not reviewed again

Wording only: status lines, review records and file locations; repeated text about reviews was moved here; times of day and names of internal tools and files were removed; the result of the first run of `check3.py` was added; and backslashes were added so that some formulas display correctly. No mathematical statement or proof was changed.

The notes are kept as working notes, so some "open" and "owed" remarks were overtaken by later notes. The [README](README.md) lists them.

## Lean target

**Statement only, not compiled.** No Lean proof exists.

It is the computational core of the refutation (NOTE.md §1): the two networks of the example have the same response, and the 4-edge graph has a choice of positive conductances whose response the 5-edge graph never produces. It does **not** formalise the step from this to Theorem 1, namely that the source's local moves preserve the set of responses a graph can produce; that needs a formal theory of networks embedded in a cylinder.

z stands for one turn round the cylinder. For these two networks the interior block does not involve z, and the response is the Schur complement below, evaluated on the unit circle; its Fourier coefficients are the entries of the universal response matrix. That identification with the source's limit definition is not part of the Lean statement.

```lean
import Mathlib

open Matrix

/-- An edge of conductance `c` from vertex `u` to the `k`-th translate of vertex `v`.
Vertices `inl 0`, `inl 1` are the boundary vertices a, b. -/
structure CylEdge (ni : ℕ) where
  u : Fin 2 ⊕ Fin ni
  v : Fin 2 ⊕ Fin ni
  k : ℤ
  c : ℝ

/-- Kirchhoff matrix twisted by `z`, with the source's sign convention (rows of `K 1` sum to 0). -/
noncomputable def kirchhoff {ni : ℕ} (E : List (CylEdge ni)) (z : ℂ) :
    Matrix (Fin 2 ⊕ Fin ni) (Fin 2 ⊕ Fin ni) ℂ :=
  (E.map fun e =>
    Matrix.single e.u e.v ((e.c : ℂ) * z ^ e.k)
      + Matrix.single e.v e.u ((e.c : ℂ) * z ^ (-e.k))
      - Matrix.single e.u e.u (e.c : ℂ) - Matrix.single e.v e.v (e.c : ℂ)).sum

/-- Schur complement onto the two boundary vertices. -/
noncomputable def response {ni : ℕ} (E : List (CylEdge ni)) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let K := kirchhoff E z
  K.toBlocks₁₁ - K.toBlocks₁₂ * (K.toBlocks₂₂)⁻¹ * K.toBlocks₂₁

/-- The 4-edge network N(2), n = 1: one interior vertex w. -/
def netN (C1 C2 D1 D2 : ℝ) : List (CylEdge 1) :=
  [⟨.inl 0, .inr 0, 0, C1⟩, ⟨.inl 0, .inr 0, 1, C2⟩,
   ⟨.inl 1, .inr 0, 0, D1⟩, ⟨.inl 1, .inr 0, 1, D2⟩]

/-- The 5-edge network G5: w split into w' and w'', joined by an edge x. -/
def netG (c1 c2 d1 d2 x : ℝ) : List (CylEdge 2) :=
  [⟨.inl 0, .inr 0, 0, c1⟩, ⟨.inl 1, .inr 0, 0, d1⟩,
   ⟨.inl 0, .inr 1, 1, c2⟩, ⟨.inl 1, .inr 1, 1, d2⟩,
   ⟨.inr 0, .inr 1, 0, x⟩]

theorem cylindrical_response_counterexample :
    (∀ z : ℂ, ‖z‖ = 1 →
        response (netG 1 1 1 1 8) z = response (netN (4/3) (2/3) (4/3) (2/3)) z) ∧
    (∀ c1 c2 d1 d2 x : ℝ, 0 < c1 → 0 < c2 → 0 < d1 → 0 < d2 → 0 < x →
        ¬ ∀ z : ℂ, ‖z‖ = 1 → response (netG c1 c2 d1 d2 x) z = response (netN 1 1 1 1) z) := by
  sorry
```

The first equality was checked numerically at four points of the unit circle (floating point, agreement to about 3e-16). The second part is what NOTE.md proves by the discriminant: it vanishes for netN 1 1 1 1 and is positive for every netG.
