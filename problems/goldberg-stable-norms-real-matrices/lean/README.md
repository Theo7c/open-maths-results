# Lean check: stable norms on real matrices

**Status: complete for both theorems.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statement

```lean
def Theorem1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ N : Mat n → ℝ, IsNorm N → (Stable N ↔ SpectrallyDominant N)

theorem theorem1 : Theorem1
```

The definitions are in [GOLDBERG/Defs.lean](GOLDBERG/Defs.lean) and the theorems in [GOLDBERG/Main.lean](GOLDBERG/Main.lean). `IsNorm` is a norm on the vector space of real n × n matrices, with no assumption about products. `Stable N` says that one constant σ gives N(A^k) ≤ σ N(A)^k for all A and all k ≥ 1. `SpectrallyDominant N` says that N(A) is at least the modulus of every complex eigenvalue of A.

`theorem2` is the quantitative form in the paper, with the bound C(n) δ^{−3}. The Kreiss matrix theorem, which the paper cites, is proved here with a weaker constant.

The files also contain `theorem2_sharper`, the same bound with δ^{−2}. It is not part of the written proof, and we have not checked whether it is new.

## Not covered by Lean

- **Steps 2 and 3 of the paper proof** (the Bernstein inequality, contour and spectral projection). Lean uses a different, shorter argument there, so it confirms the theorems but not those steps.
- The sharp constant in the Kreiss matrix theorem.
- The numerical illustration and the remark on proper subalgebras.
- Anything about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 10 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches |
