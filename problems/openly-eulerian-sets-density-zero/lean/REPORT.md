# Lean check: closed, openly Eulerian sets of density zero

The Lean code was written by an AI model (Claude, Anthropic). No human mathematician has checked it. A proof assistant checks that the proofs follow from the definitions; whether the definitions say what the paper says is a matter of reading.

## What is proved

The final theorems are in [DENSQ2/Main.lean](DENSQ2/Main.lean).

| Theorem | Content | Status |
|---|---|---|
| `main_a` | Theorem 1(a), every countable Dedekind domain with finite quotients and infinitely many primes | earlier work |
| `main_Z` | Theorem 1 over the integers in every dimension, and Theorem 2 | earlier work |
| `main_b` | Theorem 1(b), S-integers of every number field | earlier work |
| `main_b_ff` | Theorem 1(b), S-integers of every global function field, S any finite nonempty set of places | **new** |
| `places_complete` | the places used are all valuation rings of F other than F | **new** |
| `answer_line` | non-vacuity over k[X] | **new** |

Number fields and function fields together are all global fields, so Theorem 1(b) is now covered for every global Dedekind domain.

```lean
theorem main_b_ff (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F] [Algebra k⟮X⟯ F]
    [IsScalarTower k k⟮X⟯ F] [FunctionField k F] (S : Finset (Place F)) (hS : S.Nonempty)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ (_ : IsDedekindDomain (OF S)) (_ : IsFractionRing (OF S) F)
      (_ : Ring.HasFiniteQuotients (OF S)),
      Countable (OF S) ∧ Infinite (HeightOneSpectrum (OF S)) ∧ Theorem1bF S n

def Theorem1bF [IsDedekindDomain (OF S)] [IsFractionRing (OF S) F]
    [Ring.HasFiniteQuotients (OF S)] : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ X : Set (Fin n → OF S),
    IsClosedIn (Dp (OF S) F) X ∧ OpenlyEulerian (Dp (OF S) F) X ∧
    ENNReal.ofReal (1 - ε) ≤ haar (Dp (OF S) F) (hat (Dp (OF S) F) X) ∧
    ∀ B : Set (Fin n → FSF S), Bornology.IsBounded B →
      (∃ C : ℝ, ∀ r : F, 1 ≤ NF S r → (inBoxF X B r).Finite ∧
        ((inBoxF X B r).ncard : ℝ) ≤ C * (1 + Real.log (NF S r))) ∧
      (B1F B → HasDensityF X B 0)
```

How the definitions in [DENSQ2/FDefs.lean](DENSQ2/FDefs.lean) read:

- `FunctionField k F` is Mathlib's: F is a finite extension of k(X). Here k is a finite field. No separability is assumed.
- `Place F` is a discrete valuation ring with fraction field F and finite residue field. `places_complete` shows that these are all the valuation rings of F except F itself, so no place is missing.
- `Place.abv` is the normalised absolute value, q to the power minus the order, with q the size of the residue field.
- `OF S` is the ring of elements with |x| ≤ 1 at every place outside S. `FSF S` is the product of the completions at the places in S. `NF S r` is the product of the |r|_v over S.
- `inBoxF X B r` is X ∩ rB, `B1F` is the source's condition (B1), and `HasDensityF` is asymptotic density as the smallest |r|_v tends to infinity.

That `OF S` is a countable Dedekind domain with fraction field F, finite quotients and infinitely many primes is part of the conclusion, not a hypothesis.

**Non-vacuity.** `answer_line` takes F = k(X), S = {∞}, n = 1 and B the closed unit ball. It proves that (B1) holds (with constant |k|), that the limit is along a proper filter, and that the set X has density 0 while its closure has measure at least 1 − ε. `mem_OF_infty` shows that the ring is k[X] there.

## Differences from the written proof

- The written proof cites that D is a cocompact lattice in F_S to get an s in D that is large at every place of S. The Lean proof does not use this. It proves directly that some t in F has poles exactly at the places in S (`exists_poles`). The steps: choose w that vanishes at a given place v; find f with a pole at v and no other pole among the places where w is finite; F modulo (functions regular where w is finite) + (functions regular where w is infinite) is finite, so two powers of f agree modulo that sum; the difference gives a function with a pole at v only.
- Finite quotients come from a rank count (`finiteQuotients_of_rank`), so inseparable extensions need no special treatment.
- The bound on |X ∩ rB| and the passage to density 0 follow the written proof.
- For number fields and function fields there are separate definitions and separate theorems, because number fields have archimedean places.

- In (b) the sets E_j of part (a) do not appear, for number fields and function fields alike. The written proof of (b) uses them up for the height condition, so (b) should not be read as also allowing free E_j.
- The bound C(1 + log N(r)) is stated for N(r) ≥ 1.

No error was found in the written proof.

## Not covered

- The remarks in the written proof, and the comparisons with the source and with Araújo's example.
- That the statements answer (Q2) of the source paper. That is a matter of reading the source.
- (B1) is a hypothesis on B, as in the source. It is proved only for the interval [−1, 1] over the integers and the unit ball over k[X].
- The source's condition (B2) is not needed and does not appear.
- Anything about earlier work or novelty.
- The formal statement for function fields was compared with arXiv v6 by GPT 6.2 Sol (31 December 2026); no human has compared it, and the journal full text was not available.

## Check it

Lean 4.34.1 and a built Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`:

    MATHLIB_PACKAGES=<packages folder> RECHECK=1 ./build.sh

This compiles all 19 modules and then replays each one in Lean's kernel with `leanchecker`. The log of a clean run is [replay-log.txt](replay-log.txt). The package also has a `lakefile.toml`; `lake build` was not rerun after the function field modules were added.
