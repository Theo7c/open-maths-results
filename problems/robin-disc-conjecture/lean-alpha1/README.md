# Lean check: a triangle beats the disc at α = 1

**Status: complete for this one statement, work in progress otherwise.** Written by AI. Not independently reviewed, and not checked by a human.

## Statement

```lean
def Conjecture : Prop := ∀ (α : ℝ) (Ω : Set ℂ), IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
  Ω.Nonempty → F (ball 0 1) α ≤ F Ω α

theorem triangle_beats_disc : F T 1 ≤ 0.71 ∧ 0.92 < F (ball 0 1) 1
theorem not_conjecture : ¬ Conjecture
```

`T` is the open triangle 0 < x < 1, |y| < x/100. `F Ω α` is area times first Robin eigenvalue with parameter α/perimeter. All definitions are at the top of [RobinDisc.lean](RobinDisc.lean):

- The plane is `ℂ` with its usual distance, and area is Lebesgue measure.
- Perimeter and boundary integrals use one-dimensional Hausdorff measure of the boundary.
- The eigenvalue is the infimum of the Rayleigh quotient over C¹ functions **on the whole plane** with nonzero integral of u² over Ω.

## Points to check

- **C¹ functions instead of H¹.** The usual definition uses H¹(Ω). For a bounded convex domain, restrictions of C¹ functions are dense in H¹(Ω) and the trace is continuous, so the infimum is the same. This standard fact is **not proved in Lean**.
- **Junk values.** In Lean the infimum of a set with no lower bound is 0. This matters only for α < 0. The proof uses α = 1, where every quotient is nonnegative.
- Only α = 1 is formalised. Theorems 1 to 3 and Corollary 4 of the [note](../disproof.md) are not.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Result, 28 December 2026** (Lean v4.34.1, Mathlib pinned in `lakefile.toml`): the file compiles with no errors, in about 12 seconds and with about 6 GB of memory, once Mathlib is available. `not_conjecture` depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`. It was compiled with `lean` directly against an existing build of the same pinned Mathlib; `lake build` from a fresh download was not run. Output: [build.log](build.log).
