# Partial Lean check: both answers to Question 2.16

**Status: the answer "no" to each of the two parts of the published question is checked in full. The rest of the [written proof](../proof.md) is not.** The Lean code was written by Claude. The formal statement was compared with the paper by two AI models, one of them from another company, and not by a human.

## Statement proved

```lean
def Yes1 : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (d : ℕ)
    (W : Type u) [AddCommGroup W] [Module R W],
    ringKrullDim R = d → IsCM R → IsCanonical R d W →
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1)

def Yes2 : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (d h : ℕ)
    (W : Type u) [AddCommGroup W] [Module R W],
    ringKrullDim R = d → IsCM R → IsCanonical R d W → codimNG R = h →
    ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module R T),
      IsTranspose R W T ∧ traceIdeal R W = annExt R T R (h + 1)

theorem fullStatement : ¬ Yes1.{0} ∧ ¬ Yes2.{0}
```

`Yes1` and `Yes2` say that the two parts have the answer yes for every ring. The definitions are in [TRACE216/Defs.lean](TRACE216/Defs.lean) and the theorem in [TRACE216/Main.lean](TRACE216/Main.lean) (there stated through the name `FullStatement`). `Yes2` asks for the equality with only one choice of the transpose Tr ω, so its failure means that the equality fails for every choice.

There is one ring for each part, both of dimension 1 over D = ℚ[[t]], given by explicit multiplication rules on D⁶:

- **Part (1):** meant as D[x, y]/(x, y)³, the ring of example E2 of the written proof. No finitely generated module M works.
- **Part (2):** meant as D[x, y]/(y², x²y, x³(x − t)), the ring of example E1 with z = x − t. Here h = 0.

## Limits

- **Canonical modules.** Lean defines a canonical module ω of a d-dimensional ring as a finitely generated module with Ext^i(k, ω) equal to k for i = d and 0 for every other i, where k is the residue field. The two AI models argued on paper, from textbook facts, that such a module is canonical in the usual sense, which is the direction needed here. That is not proved in Lean.
- **The two rings.** Lean does not prove that they are isomorphic to the quotient rings written above. The two AI models compared the multiplication rules by hand. The theorem does not depend on this: it needs only that the rings have the properties in the statement, and Lean proves those.
- **Not in Lean:** Theorems A, B and C and Corollary B1 of the written proof, examples E3 to E6, the positive halves of E1 and E2 (that the other part holds there), and the remarks on sharp bounds. So Lean has no counterexample that is a domain or a normal domain. The Lean proof is direct and does not use Theorems A, B or C.
- Only modules that are finitely generated are treated, as in the source.
- That the statement is the question asked in the source paper is a matter of reading the source.
- Lean says nothing about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

Our own check called Lean directly on each file, in order, in a fresh folder; `lake build` itself has not been run for this package.

**Results, 29 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| Compiling all 15 files | passed |
| Replay of all 14 modules under `TRACE216/` in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Claude Sonnet and Gemini Helium (Google): matches, with the limits above |
