# Lean check: two questions of Bergman on strong inner inverses

**Status: complete for Theorem 2, the claimed answer to Question 12, and Theorem 1, another construction for Question 11.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statements

```lean
def Theorem2 : Prop :=
  ∀ (K : Type u) [Field K] (S : Set Rel),
    ∃ (ι : Type) (_ : Nonempty ι) (k : ι → ℕ) (_ : ∀ i, 1 ≤ k i)
      (x y : ∀ i, Matrix (Fin (k i)) (Fin (k i)) K), ∀ ρ : Rel, ρ.Holds x y ↔ ρ ∈ S

def Theorem1 : Prop :=
  ∀ (F : Type u) [Field F] [Finite F],
    ∃ (R : Type u) (_ : Ring R) (_ : Algebra F R) (ι : Type) (k : ι → ℕ) (_ : ∀ i, 1 ≤ k i)
      (φ : R →ₐ[F] ∀ i, Matrix (Fin (k i)) (Fin (k i)) F) (x : R),
      Function.Injective φ ∧ Countable R ∧ IsRegular R ∧ StalkwiseSII x ∧
      (¬ ∃ w : R, IsStrongInnerInverse x w) ∧
      ¬ ∃ w : R, x * w * x = x ∧ ∀ j : ℕ, 1 ≤ j → x ^ (j - 1) * w ^ j * x ^ j = w * x ^ j
```

The definitions are in [SII11/Defs.lean](SII11/Defs.lean) and the theorems `theorem1` and `theorem2` in [SII11/Main.lean](SII11/Main.lean). `StalkwiseSII x` says that the image of x in every Pierce stalk has a strong inner inverse. `Rel` is the list of relations A_j and B_j, j ≥ 1. Bergman's Lemma 1, which the paper cites, is proved here too (`bergmanLemma1`).

**The ring in Theorem 1 is not the one in the [written proof](../proof.md).** Lean builds a different ring with the same properties, using an ultrafilter. So it confirms that such rings exist, but not the written construction, which has been read by AI models only.

## Not covered by Lean

- Steps 1 to 7 of the written proof of Theorem 1, as written.
- The remark in Section 2 about a single vector space, and the remarks of Section 4.
- That the statements are the ones asked for in Bergman's paper. That is a matter of reading the source.
- Anything about earlier work. Question 11 was answered earlier, with a stronger example, by [another project](https://github.com/vtejdn/yin-math-research/blob/5372d5b160102561c2f3ee8da614cf7314ed1367/mathematics/claims/Yin_C_A2110_v1.md).

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 5 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, with the limits above |
