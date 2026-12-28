# Lean check: an IDF-domain with the D-property that is not MCD-finite

**Status: complete for the Theorem and its consequence for polynomial rings.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statement

```lean
def MainTheorem : Prop :=
  ∃ (R : Type) (_ : CommRing R), IsDomain R ∧ CharZero R ∧ Countable R ∧
    ComaximalOrCommonDivisor R ∧ DProperty R ∧
    Antimatter R ∧ IDF R ∧
    (∃ a : Fin 3 → R, (∀ i, a i ≠ 0) ∧
      ∃ d : ℕ → R, (∀ n, IsMCD a (d n)) ∧ ∀ m n, m ≠ n → ¬ Associated (d m) (d n)) ∧
    ¬ MCDFinite R ∧
    ¬ IDF (Polynomial R)
```

The definitions are in [IDFD/Defs.lean](IDFD/Defs.lean) and `mainTheorem` in [IDFD/Main.lean](IDFD/Main.lean). `IDF` says that each nonzero element has finitely many irreducible divisors up to associates, `IsMCD` that d is a maximal common divisor of a tuple, and `Antimatter` that there are no irreducibles.

The last line, on polynomials, uses one direction of a theorem of Eftekhari and Khorsandi. The written proof cites it; Lean proves that direction.

**The ring in Lean is a close variant of the one in the [written proof](../proof.md), not the same ring.** So Lean confirms the theorem, but not the written construction, which has been read by AI models only.

## Not covered by Lean

- Lemmas 1 and 2 of the written proof, as written.
- The other direction of the theorem of Eftekhari and Khorsandi, which is not needed.
- The consistency checks in Section 5.
- That the statement is the one asked for in the source paper. That is a matter of reading the source.
- Anything about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 11 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, with the limits above |
