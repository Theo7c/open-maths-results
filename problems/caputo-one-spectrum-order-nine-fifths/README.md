# AIM 397: a claimed counterexample to uniqueness from one Dirichlet spectrum

**PRELIMINARY release, second version (28 December 2026).** The same claim and the same 19 statements as the first version, with a shorter Lean proof. AIM has not accepted or checked either version.

**First version:** kept unchanged at [tag aim397-v1-20261227](https://github.com/Theo7c/open-maths-results/tree/aim397-v1-20261227/problems/caputo-one-spectrum-order-nine-fifths). It is the version reported to AIM.

**Submitted to AIM on 27 December 2026:** [issue 321](https://github.com/MColbrook/AIM/issues/321) and [pull request 322](https://github.com/MColbrook/AIM/pull/322). The pull request has the fuller package for the first version: the written proof, the AI review reports and the check logs. It has not been updated to this version.

**Status: Solution claimed. Not peer reviewed, not "Lean verified" in AIM's sense, and novelty is not guaranteed.**

**Credit.** AI-generated proof and Lean formalization (documented: Claude Opus 5.6 and Claude Sonnet 5.6). AI reviews by OpenAI GPT (including GPT Astra), Google Gemini (including Gemini 4 Neon) and Claude Opus 5.6; the Opus review is not independent, because Opus also wrote the proof. What each covered is in VERIFICATION.md. Theo Coates: research coordinator and human submitter. No human authorship of the proof is claimed, and no human has checked the mathematics.

## The question
The problem page: https://github.com/MColbrook/AIM/blob/29860350ae22fb3bd104cc0ba0c1051a9219b537/problems/397-can-one-dirichlet-spectrum-determine-a-caputo-potential.md (AIM reuses numbers, so the path and commit identify it).

For 1 < α < 2, a real, measurable, essentially bounded potential q on (0,1) and complex λ, let u be the continuous solution of

    u(x) = x + (1/Γ(α)) ∫₀ˣ (x−t)^(α−1) (q(t) − λ) u(t) dt ,

and Δ_q(λ) = u(1). Does the full family of zeros of Δ_q in ℂ, with multiplicities, determine q almost everywhere, for every such α?

## The claim: no
At α = 9/5 there is a continuous real p, not identically zero, with Δ_p = Δ_0. So p and 0 have the same complex zeros with the same multiplicities. One α refutes a statement about every α.

**Exact Lean statement:** `theorem theorem_N_not_target : ¬ Target397`, with `Target397` as in `aim397-boundary/AIM397/Definitions.lean`:

    ∀ α : ℝ, 1 < α → α < 2 → ∀ q₁ q₂, IsPotential q₁ → IsPotential q₂ →
      ∀ D₁ D₂, IsCharFun α q₁ D₁ → IsCharFun α q₂ D₂ →
        (∀ lam : ℂ, ord D₁ lam = ord D₂ lam) → PotentialEq q₁ q₂

**Not claimed:** anything about other orders; a formula or numerical values for p; anything about two spectra or extra data.

## Roadmap of the proof
Here α = 9/5. The idea is to find, near the zero potential, a whole set of potentials with the same Δ, using an implicit function theorem.
1. **Series form.** Write u as a resolvent series and Δ_q as Δ_0 plus terms f_n that are n-linear in q (`kernels`).
2. **Two functions.** On the negative real axis the basic kernels are an exponential minus a Laplace integral. This gives two analytic functions N_A, N_B with 0 < N_A < N_B on the positive axis (`kernels`).
3. **A nonreal zero.** N_B has a zero z off the real axis, with real part above 3/2 (`nonreal-zero`). It supplies two independent real modes.
4. **Function space.** Choose a zero-free vertical line and a weighted space X of continuous potentials on which the linearisation of q ↦ Δ_q − Δ_0 is described by multipliers (`bridge-s4`, `s5-s6`).
5. **All orders at once.** Each n-th term is rewritten as a measure, with bounds that grow only geometrically in n. So the map Φ built from them is continuously differentiable near 0 (`assembly`, `s5-s6`).
6. **The derivative.** It is onto and its kernel has dimension at least two, by a Fredholm argument and density of polynomials (`s7-s8`).
7. **Back to Δ.** A growth argument (Phragmén–Lindelöf and Liouville) shows that small solutions of Φ(p) = 0 really satisfy Δ_p = Δ_0 (`s9`).
8. **Conclusion.** The implicit function theorem gives a nonzero such p (`assembly`, `final`).

## About this version
The proofs were tidied after the first version: repeated lemmas are shared, and the two contour estimates use one argument. `Definitions.lean` and `Challenge.lean` are byte-for-byte the same, no definition elsewhere changed, and the 19 statements are the same. Checks and reviews listed in VERIFICATION.md under "Earlier version" were made on the first version, not on this one.

Comments in the Lean files cite "the paper", a hand proof that is not in this folder.

## Layout
| Folder | Lean modules | Content |
|---|---|---|
| `aim397-boundary` | `AIM397.Definitions`, `AIM397.Challenge` | the fixed definitions and the 19 statements |
| `aim397-proofs/foundations`, `isospectral` | `AIM397.Foundations`, `AIM397.Isospectral` | the equation, for every order; Theorems A to D |
| `aim397-proofs/nonreal-zero` | `NonrealZero.*` | the nonreal zero; also general facts on symbols (`Symbol`) and the contour (`Sides`) |
| `aim397-proofs/kernels` | `Kernels.*` | kernels, `N_A`, `N_B`, series |
| `aim397-proofs/assembly` | `AIM397.Interface`, `AIM397.Assembly`, `AIM397.Sanity` | statements of the sections, the space X, the implicit function step |
| `aim397-proofs/bridge-s4`, `s5-s6`, `s7-s8`, `s9` | `BridgeS4.*`, `S56.*`, `S78.*`, `S9.*` | proofs of the sections |
| `aim397-proofs/final` | `Final`, `Match` | the conclusion, and the comparison with `Challenge` |
| this folder | `Solution` | the 19 statements under the names used in `Challenge`, for AIM's Comparator (`comparator.json`) |

## Reproduce
Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and the other packages in `deps.pins`; `lakefile.toml` and `lake-manifest.json` pin the same revisions. With [elan](https://github.com/leanprover/elan) installed, in this folder:

    lake exe cache get
    PK=.lake/packages OUT=/new/empty/folder sh build.sh

The first line fetches the packages and Mathlib's official prebuilt files. `build.sh` checks the sources against `SHA256SUMS` and the packages against `deps.pins`, then compiles one module at a time. Success ends with nineteen "same statement, axioms [propext, Classical.choice, Quot.sound]" lines and `== done`.

`lake build` compiles the same modules, several at once, and prints the same nineteen lines. It does not check `SHA256SUMS`.

To repeat the Comparator check, use [AIM's instructions](https://github.com/MColbrook/AIM/blob/29860350ae22fb3bd104cc0ba0c1051a9219b537/tools/lean/HARNESS.md) on a clone of this repository, with this folder as the project. It needs Linux with user namespaces and took 14 minutes on 4 cores with 16 GB of memory.

See VERIFICATION.md for what was run and its limits, and RELATED-WORK.md for the literature.
