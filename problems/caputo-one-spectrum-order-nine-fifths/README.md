# AIM 397: a claimed counterexample to uniqueness from one Dirichlet spectrum

**PRELIMINARY release.** This version was prepared to accompany a "Solution claimed" report to AIM. AIM has not accepted or checked it.

**Submitted to AIM on 27 December 2026:** [issue 321](https://github.com/MColbrook/AIM/issues/321) and [pull request 322](https://github.com/MColbrook/AIM/pull/322). The pull request has the fuller package: the written proof, the AI review reports and the check logs.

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

## About the file comments
The Lean files are unchanged from what was checked. Their comments cite a hand proof, a specification and README files that are not in this folder, and some still say a step is open or unproved. They describe the state when written.

## Reproduce
Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and the other packages in `deps.pins`, from the official prebuilt cache. Make a project requiring that Mathlib revision, run `lake update` and `lake exe cache get`, then in this folder:

    PK=/path/to/that/project/.lake/packages OUT=/new/empty/folder sh build.sh

Success ends with nineteen "same statement, axioms [propext, Classical.choice, Quot.sound]" lines and `== done`. `SHA256SUMS` fixes the sources.

See VERIFICATION.md for what was run and its limits, and RELATED-WORK.md for the literature.
