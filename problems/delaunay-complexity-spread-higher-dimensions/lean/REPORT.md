# Lean proof: Delaunay triangulations and spread

Written by an AI model (Claude Opus 5.6, Anthropic), 30 December 2026. No human mathematician has checked that the Lean statements say what the source says. No claim of novelty. Code Apache 2.0. It follows the idea of [proof.md](../proof.md) with a different construction, listed below. GPT Sol (gpt-6.2-sol) reviewed the statements and proof: pass with wording fixes. No human peer review.

## Result

The full claim is proved in Lean: Erickson's conjecture (arXiv cs/0110030, section 2.1), "the Delaunay triangulation of any d-dimensional point set with spread Delta has complexity O(Delta^d)", is false for **every** d >= 4.

| Lean theorem | What it says |
|---|---|
| `not_ericksonConjecture` | For every d >= 4 there is no constant C with complexity <= C Delta^d for all Delaunay triangulations of all sets in general position. |
| `every_dim` | For every d >= 3 there is c > 0 such that, for every B, some set in general position has spread Delta >= B and at least c Delta^(2d-3) edges in every Delaunay triangulation. |
| `dim_four` | In R^4, for every B, some set in general position has Delta >= B and at least 0.03 Delta^5 edges in every Delaunay triangulation. |
| `dim_four_explicit` | The theorem of proof.md: for every real r >= 4, a set with Delta <= 1.1 r and at least 0.05 r^5 edges. Also Delta >= r/4. |
| `dim_four_dense` | In R^4 there are arbitrarily large sets of n points in general position with spread between two constant multiples of n^(1/4) and at least a constant times n^(5/4) edges. |
| `IsDelaunayTriangulation.edge_mem` | An edge with a sphere through its ends and all other points strictly outside is in every Delaunay triangulation, however ties are broken. |
| `isDelaunayTriangulation_delaunayComplex` | Non-vacuity: every set of at least d + 1 points in general position has a Delaunay triangulation. |

## Definitions (`Statement.lean`)

- Space: `EuclideanSpace ℝ (Fin d)`. Spread: diameter divided by the least distance between distinct points.
- Delaunay triangulation of S: a geometric simplicial complex (Mathlib's `Geometry.SimplicialComplex`) with vertices in S, filling the convex hull of S, each face on a sphere with no point of S inside.
- Complexity: the number of nonempty faces of all dimensions. `numEdges` counts the faces with two vertices.
- General position: at most d + 1 points are always affinely independent, and no sphere contains d + 2 of the points. `EricksonConjecture` is stated only for such sets, so its negation is the stronger one.

## Differences from the written proof

- **Order of the perturbation.** The written proof fixes fast-growing lists of angles and radial pushes. Lean moves one point at a time by a single small amount t (height down by t, squared norm up by t^2), and shrinks the sphere of the remaining points slightly after each slice. Edges already made survive because their conditions are strict. No growth conditions are needed.
- **The separating function** uses the tangent plane at q to the whole sphere, not to the slice, so it is negative at all remaining points without estimates.
- **The starting points** are explicit grids, not maximal separated sets: slices at heights 2 apart, two copies (upper and lower half) of a grid of spacing 2 in each. The upper half plays the part of P, the lower half of Q. In R^4 the number of grid points in a disc is checked for small radii by the Lean kernel and bounded by a square for large ones.
- **Dense sets.** The extra points form a box of the grid 2Z^4 outside the sphere, not a full shell.
- Nothing was found wrong in the written proof.

## Files

`Statement` (definitions), `Core` (the perturbation), `General` (small moves, general position), `Triangulation` (edges in every Delaunay triangulation, existence), `Grid` (counting), `Config` (starting points), `Main` (theorems), `Audit` (printed statements, axioms and sanity checks).

## Not covered

- "Order Delta^(2d-3)" is proved as a lower bound for these sets. The largest possible number is not determined, and the page does not claim it.
- The remarks about Erickson's three-dimensional theorem and his unproved comments, the prior-art notes, and the scripts in `checks/`.
- `every_dim` gives some constant c for each d; it is not optimised.

## Checking

Lean 4.34.1, Mathlib commit d13f23b723. `MATHLIB_PACKAGES=<packages folder of a built Mathlib> RECHECK=1 ./build.sh` compiles every module and then replays each in the kernel with `leanchecker`. The saved output is [replay-log.txt](replay-log.txt). The build part prints the statements and axioms: only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no `native_decide`, no added axioms.
