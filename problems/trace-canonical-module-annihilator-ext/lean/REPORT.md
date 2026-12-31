# Lean check of the criteria and the examples

The Lean code was written by an AI model (Claude, Anthropic). No human mathematician has checked it. A proof assistant checks that the proofs follow from the definitions; whether the definitions say what the paper says is a matter of reading.

**Outcome.** Theorems A, B and C, Corollary B1, the answers claimed for all six examples E1 to E6, the low-dimensional cases and the sharpness remark of the [written proof](../proof.md) are now proved in Lean. No error was found in the written proof. Two things stay on paper: that the example rings, which are given in Lean by explicit descriptions, are the quotient rings or completions named in the written proof, and that the definition of a canonical module used here agrees with the usual one (see "What is not proved").

## Claim by claim

| Claim in the written proof | Lean theorem | Before this work |
|---|---|---|
| Both parts of Question 2.16 have the answer no | `fullStatement` ([TRACE216/Main.lean](TRACE216/Main.lean)) | in Lean |
| Theorem A | `theoremA` ([CRIT/ThmA.lean](CRIT/ThmA.lean)) | not in Lean |
| Theorem B, and the equality at every prime | `theoremB`, `theoremB_all` ([CRIT/ThmB.lean](CRIT/ThmB.lean)) | not in Lean |
| Corollary B1, and the radical case | `corollaryB1`, `corollaryB1_radical` | not in Lean |
| Theorem C | `theoremC` ([CRIT/ThmC.lean](CRIT/ThmC.lean)) | not in Lean |
| E1: dimension 1, (2) no, (1) yes | `E1.main` ([CRIT/ExOneTwo.lean](CRIT/ExOneTwo.lean)) | (2) no, over the rationals |
| E2: dimension 1, (1) no, (2) yes | `E2.main` | (1) no, over the rationals |
| E3: domain, dimension 2, (1) no, (2) yes | `E3.main` ([CRIT/ExThree.lean](CRIT/ExThree.lean)) | not in Lean |
| E4: domain, dimension 2, (2) no, (1) yes | `E4.main` ([CRIT/ExFour.lean](CRIT/ExFour.lean)) | not in Lean |
| E5: normal domain, dimension 5, (2) no, (1) yes | `E5.main` ([CRIT/ExFive.lean](CRIT/ExFive.lean)) | not in Lean |
| E6: normal domain, dimension 6, (1) no | `E6.main` ([CRIT/ExSixB.lean](CRIT/ExSixB.lean)) | not in Lean |
| Both answers yes for d = 0; for generically Gorenstein R with d ≤ 1; for R Gorenstein in codimension 1 with d ≤ 2 | `lowDim_zero`, `lowDim_one`, `lowDim_two` ([CRIT/LowDim.lean](CRIT/LowDim.lean)) | not in Lean |
| The first two bounds are sharp | `E1.main`, `E2.main`; `sharp` ([CRIT/Final.lean](CRIT/Final.lean)) | not in Lean |

All examples are over an arbitrary field k (for E1 and E2 a field in Lean's lowest universe `Type`). E1 is stated for any irreducible element t of k[[t]], which is the uniformizer in its relations.

## Statements

`traceIdeal`, `annExt`, `IsCM`, `IsCanonical`, `IsGor`, `codimNG` and `IsTranspose` are in [TRACE216/Defs.lean](TRACE216/Defs.lean). `stAnn R Y` is the annihilator of End(Y) modulo the maps that factor through a finite free module, and `IsSyzygy R n X Y` says that Y is an n-th syzygy of X for some resolution by finite free modules ([CRIT/Stable.lean](CRIT/Stable.lean)). The ideal called 𝔞_j in the written proof is `stAnn R Y` for an `IsSyzygy R (j-1) W Y`.

R is a commutative noetherian local ring and W an R-module.

```lean
theorem theoremA {d : ℕ} (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W)
    (n : ℕ) (hY : IsSyzygy R n W Y) :
    (∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
      stAnn R Y ≤ annExt R N R (d + (n + 1))) ∧
    ∀ a ∉ stAnn R Y, ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module R N),
      IsFiniteLength R N ∧ a ∉ annExt R N R (d + (n + 1))

theorem theoremB (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W) :
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1)) ↔
    ∀ p : PrimeSpectrum R, p.asIdeal ∈ associatedPrimes R (R ⧸ traceIdeal R W) →
      ∀ (Y : Type u) [AddCommGroup Y] [Module (Localization.AtPrime p.asIdeal) Y],
        IsSyzygy (Localization.AtPrime p.asIdeal) (d - p.asIdeal.height.toNat)
          (LocalizedModule p.asIdeal.primeCompl W) Y →
        traceIdeal (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl W) =
          stAnn (Localization.AtPrime p.asIdeal) Y

theorem corollaryB1 (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W)
    (H : ∀ p : PrimeSpectrum R, p.asIdeal ∈ associatedPrimes R (R ⧸ traceIdeal R W) →
      p.asIdeal ≠ maximalIdeal R → maximalIdeal (Localization.AtPrime p.asIdeal) ≤
        traceIdeal (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl W)) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1)

theorem theoremC (hd : ringKrullDim R = d) (hCM : IsCM R) (hW : IsCanonical R d W)
    (hT : IsTranspose R W T) {h : ℕ} (hh : codimNG R = h) :
    (∀ p ∈ associatedPrimes R (ExtM R T R (h + 1)), p.height = h) ∧
    annExt R T R (h + 1) = heightPart (traceIdeal R W) h ∧
    (traceIdeal R W = annExt R T R (h + 1) ↔
      ∀ p ∈ associatedPrimes R (R ⧸ traceIdeal R W), p.height = h)
```

The examples all have the same form. For E5:

```lean
theorem E5.main (k : Type u) [Field k] :
    IsDomain (R k) ∧ IsIntegrallyClosed (R k) ∧ ringKrullDim (R k) = (5 : ℕ) ∧ IsCM (R k) ∧
    IsCanonical (R k) 5 (W k) ∧
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module (R k) M),
      Module.Finite (R k) M ∧ traceIdeal (R k) (W k) = annExt (R k) M (R k) (5 + 1)) ∧
    ∃ h : ℕ, codimNG (R k) = h ∧ ∀ (T : Type u) [AddCommGroup T] [Module (R k) T],
      IsTranspose (R k) (W k) T → traceIdeal (R k) (W k) ≠ annExt (R k) T (R k) (h + 1)
```

E6 has only the answer to part (1), as in the written proof. `CRIT/Final.lean` runs `#check` on the main declarations and prints their axioms.

## The example rings in Lean

E3 to E6 are rings of formal power series over k all of whose exponents lie in a given set S; the canonical module is the set of series with exponents in a set A.

| | Variables | Exponents allowed in the ring |
|---|---|---|
| E3 | t, z | the exponent of t is 0, 5, 6 or at least 10 |
| E4 | s, t | the products of s³, t³, s⁴t², s⁵t |
| E5 | x₁, x₂, y₁, y₂, y₃ | degree in x divisible by 3, degree in y divisible by 2 |
| E6 | s, t, y₁, …, y₄, u | degree in s, t equal to degree in y |

E1 and E2 are free modules of rank 6 over k[[t]] with explicit multiplication, meant as k[[t]][x, y]/(y², x²y, x³(x − t)) and k[[t]][x, y]/(x, y)³. In E1, z = x − t, up to the choice of the generator t.

## Differences from the written proof

- Theorems A, B and C are proved without Tor and without spectral sequences, by dimension shifting, regular sequences and Krull's intersection theorem. The facts cited from Dao, Kobayashi and Takahashi are proved where they are needed, not assumed.
- `heightPart I h` is the set of elements that lie in I after localising at every prime of height h. When, as here, no smaller prime contains I, this is the intersection of the primary components of I of height h.
- E3 and E6 use one element of 𝔞₂ outside tr ω (t⁵ in E3, t·y₁ in E6), not the full computation of 𝔞₂. That is enough for the answer no.
- The regular sequence and the canonical module in E6 are obtained by a filtration of the monomials, not from the theory of determinantal rings.
- Normality is proved from the exponents: power series rings over k are completely integrally closed, and the exponent set S is closed under differences that stay in ℕ^N, so the property passes to the subring.

## Checks against empty statements

- Each example satisfies every hypothesis of the general theorems, in dimensions 1, 2, 5 and 6.
- `exists_transpose`: every finitely generated module over a noetherian ring has a transpose, so the statements about every T are not empty.
- Existence of syzygies of every order is proved and used in Theorem B.

## What is not proved

- **Names of the rings.** Lean does not prove that the rings above are isomorphic to the quotient rings, completions or determinantal ring named in the written proof. The theorems do not need this: Lean proves the listed properties for the rings as described above.
- **Canonical modules.** A canonical module is defined by Ext^i(k, ω) = k for i = d and 0 otherwise, with ω finitely generated. That this agrees with other textbook definitions is not proved in Lean.
- **Side facts in the examples.** Statements such as the equality 𝔞₂ = m in E3 and E6, or the generators listed for tr ω, are not all stated in Lean, only what the answers need.
- The section "Computations" of the written proof is not covered; it is not part of any proof.
- For E1 and E2 the field k lives in the lowest universe `Type`; all else is for every universe.
- Lean says nothing about novelty or earlier work.

## Check it

    MATHLIB_PACKAGES=<packages folder of a built Mathlib> RECHECK=1 ./build.sh

Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. This compiles all 38 modules and replays each in Lean's kernel with `leanchecker`. The log of the final run from an empty build folder is [replay-log.txt](replay-log.txt). `lake build` itself was not run for this package.
