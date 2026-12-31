# Lean: directional hulls for three planes through a line are semialgebraic

AI-written. The statements were compared with the source question by the AI model that wrote them and, on 31 December 2026, by GPT 6.2 Sol (OpenAI), which also rebuilt the package; no human has checked that they match the mathematics. Not peer reviewed. Nothing here is a claim of novelty. Lean 4.34.1, Mathlib commit d13f23b723. Code Apache 2.0, text CC BY 4.0. Research coordinated by Theo7c; credit for the problem and the earlier work is in the main README.

## What is proved

The whole theorem of [three-planes.md](../three-planes.md), in [Hull/Main.lean](Hull/Main.lean):

```lean
theorem hull_three_planes (P : Fin 3 → Submodule ℝ (Fin 3 → ℝ)) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hinj : Function.Injective P) (L : Submodule ℝ (Fin 3 → ℝ)) (hL : finrank ℝ L = 1)
    (hLP : ∀ i, L ≤ P i) (K : Finset (Fin 3 → ℝ)) (hK : K.Nonempty) :
    SemialgebraicOfDegree 2 (hull (⋃ i, (P i : Set (Fin 3 → ℝ))) K hK)
```

In words: take three distinct planes in R^3 that contain a common line, and let D be their union. For every nonempty finite set K, the functional D-convex hull of K is semialgebraic, described by polynomials of degree at most 2.

It follows that the example predicted in the three-plane sentence following Randomstrasse 101 Conjecture 34 cannot occur (Conjecture 34 itself allows any cone and is not touched):

```lean
theorem no_example : ¬ ∃ (P : Fin 3 → Submodule ℝ (Fin 3 → ℝ)) (L : Submodule ℝ (Fin 3 → ℝ)),
    (∀ i, finrank ℝ (P i) = 2) ∧ Function.Injective P ∧ finrank ℝ L = 1 ∧
    (∀ i j, i ≠ j → P i ⊓ P j = L) ∧ ∃ (K : Finset (Fin 3 → ℝ)) (hK : K.Nonempty),
      ¬ Semialgebraic (hull (⋃ i, (P i : Set (Fin 3 → ℝ))) K hK)
```

The explicit form in the written remarks is `NH_cells` in [Hull/Cells.lean](Hull/Cells.lean), in normalised coordinates: over each of finitely many cells, the hull is the set where one quadratic is zero and the height lies between two quadratics.

## The definitions (Hull/Defs.lean)

- `DConvex D f`: for every point `x` and every `v` in `D`, the function `t ↦ f (x + t v)` is convex on the whole real line. No continuity is assumed.
- `hull D K hK`: the points `x` with `f x ≤ max_K f` for every `D`-convex `f : ℝ³ → ℝ`. This is the functional hull of the source (Definition 5.1), for finite `K`.
- `SemialgebraicOfDegree d S`: `S` is a finite union of sets, each given by finitely many equations `p = 0` and strict inequalities `p > 0` with real polynomials of total degree at most `d`. `Semialgebraic S` means this for some `d`.

## Checks that the statement is not empty (Hull/Check.lean)

- The theorem is applied to the planes `y = 0`, `x = 0`, `x = y` and every nonempty finite set.
- The hull contains `K` and every segment between two points of `K` in a direction of `D`, and every linear function is bounded on it by its maximum over `K`.
- `Semialgebraic` is a real restriction: `not_semialgebraic` shows that the set of points whose first coordinate is a natural number is not semialgebraic.

## Differences from the written proof

No result is cited; everything beyond Mathlib is proved here. No error was found in three-planes.md. The lattice argument (Lemmas 3 to 6), the passage to the limit, and Parts B and C follow the text, with these changes:

- **Limit** (`Limit.lean`): limits along an ultrafilter replace the Arzela-Ascoli theorem and subsequences.
- **Lemma 5(i)** (`Lattice.lean`): a shorter direct argument for the case where all three second differences vanish.
- **Gluing** (Lemmas 7 to 9): instead of gluing functions near the boundary of the triangle, `W_extend` in `Plane.lean` shows that each W_M extends to a directionally concave function on the whole plane.
- **Lemma 10** (`upper` in `HullB.lean`): a concave function passing below the given point is built directly, instead of letting λ tend to infinity.
- **Coordinates** (`Coord.lean`, `Main.lean`): the directions are (1,0), (0,1), (1,1), and the data are scaled into one fixed triangle. The reduction from general planes is proved.

## What is not proved in Lean

- Four or more planes through a line. [any-number-of-planes.md](../any-number-of-planes.md) uses another method that relies on cited regularity theorems for elliptic equations. The main README's claim for every finite number of planes stays on paper.
- One or two planes: the theorem is stated for exactly three distinct planes.
- The lamination hull, cones of any other kind, and Conjecture 34 of the Randomstrasse post, which allows any cone.
- Any statement about novelty or priority.

## Narrower public wording this supports

"For three distinct planes through a common line, the functional D-convex hull of every nonempty finite set in R^3 is semialgebraic, described by polynomials of degree at most 2. This case is verified in Lean. The result for every finite number of planes is a written proof only."

## Checking it

`MATHLIB_PACKAGES=<packages folder of a built Mathlib> RECHECK=1 ./build.sh` compiles every file and replays every module in Lean's kernel with leanchecker. The saved output of a clean run is [replay-log.txt](replay-log.txt). The theorems above depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `native_decide` or added axiom. The lakefile is included for convenience; only `build.sh` was tested.
