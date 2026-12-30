# Lean proof: what it proves and what it does not

*Written by an AI model (Claude Opus 5.6). Not peer reviewed.* Lean 4.34.1, Mathlib commit d13f23b723.

## Result

Conjecture 3.3 of Dzhumadil'daev and Zusmanovich (arXiv:0907.4780), both clauses, is proved for the
Lie algebras given by a Chevalley basis of an irreducible root system of rank at least 2, over every
field `K` of characteristic 3, for all their quotients by proper ideals, and for all their forms. Theorem 1,
Theorem 2 and the forms section of [the written proof](../proof.md) are all covered. No root-system fact
is assumed: each is proved here or comes from Mathlib.

## Statements (`Coc33/Main.lean`)

Throughout, `P` is an irreducible, reduced, crystallographic finite root pairing over a field `F` of
characteristic 0, `b` a base of `P`, `C : ChevalleyBasis b F 𝔤` a Chevalley basis of a Lie algebra `𝔤`
over `F`, `2 ≤ b.support.card` (rank at least 2), `K` a field with `CharP K 3`, and
`C.algebra K = K ⊗[ℤ] C.Lattice`, where `C.Lattice` is the ℤ-span of the basis.

```lean
theorem theorem1 : commTwoCocycles K (C.algebra K) = symmInvariantForms K (C.algebra K)

theorem theorem1_quotient (I : LieIdeal K (C.algebra K)) :
    commTwoCocycles K (C.algebra K ⧸ I) = symmInvariantForms K (C.algebra K ⧸ I)

theorem theorem2 : finrank K (symmInvariantForms K (C.algebra K)) = 1

theorem theorem2_quotient (I : LieIdeal K (C.algebra K)) (hI : I ≠ ⊤) :
    finrank K (symmInvariantForms K (C.algebra K ⧸ I)) = 1

theorem conjecture (I : LieIdeal K (C.algebra K)) (hI : I ≠ ⊤) :
    commTwoCocycles K (C.algebra K ⧸ I) = symmInvariantForms K (C.algebra K ⧸ I) ∧
      finrank K (commTwoCocycles K (C.algebra K ⧸ I)) = 1

theorem forms {E L' : Type*} [Field E] [Algebra K E] [LieRing L'] [LieAlgebra K L']
    (I : LieIdeal E (C.algebra E)) (hI : I ≠ ⊤) (e : E ⊗[K] L' ≃ₗ⁅E⁆ (C.algebra E ⧸ I)) :
    commTwoCocycles K L' = symmInvariantForms K L' ∧
      finrank K (commTwoCocycles K L') = 1
```

`forms'` is the same with `C.algebra E` in place of the quotient. `E` is any extension field; an algebraic
closure is one case.

A commutative 2-cocycle is a symmetric bilinear `φ` with `φ([x,y],z) + φ([z,x],y) + φ([y,z],x) = 0`; a
symmetric invariant form is a symmetric bilinear `φ` with `φ([x,y],z) = φ(x,[y,z])` (`Coc33/Defs.lean`).

## The hypotheses can be met

`ChevalleyBasis` (`Coc33/Defs.lean`) is a structure listing Chevalley's relations, including structure
constants `±(r+1)`. It is not left abstract:

- `exists_chevalley`: for **every** irreducible reduced crystallographic root system over an algebraically
  closed field of characteristic 0, and every base, Geck's Lie algebra (from Mathlib) has a Chevalley
  basis. The constants `±(r+1)` are proved, not assumed.
- `all_types`: this happens for the root systems of Mathlib's Cartan matrices `A_n`, `B_n`, `C_n` (n ≥ 1),
  `D_n` (n ≥ 3), `E_6`, `E_7`, `E_8`, `F_4` and `G_2`, with a base of size `n`. Finite type is proved
  for each matrix by an explicit certificate.

## Files

| File | Content |
|---|---|
| `Defs` | cocycles, invariant forms, Chevalley bases |
| `Roots` | the facts on roots modulo 3 (F1, F2, F3 of the written proof) |
| `Vanish` | Theorem 1 for any algebra over `K` with a Chevalley basis, and its quotients |
| `Forms` | dimension at most 1; ideals; quotients |
| `Lattice` | the ℤ-span, change of scalars, a nonzero invariant form modulo 3 |
| `Strings`, `Exist` | root strings and existence of Chevalley bases |
| `Types` | the Cartan matrices are of finite type and indecomposable |
| `Descent` | passing to forms |
| `Main`, `Audit` | the statements above; axiom printout |

## Differences from the written proof

No error was found in the written proof. The Lean proof takes some other routes:

- No grading by the root lattice. The values of a cocycle on pairs of basis elements are computed directly.
- The nonzero invariant form is the Killing form on the ℤ-span divided by the largest possible power
  of 3, not the explicit form with `(e_α, e_{-α}) = 2/(α,α)`.
- The ideals are not classified. Instead: an ideal that is not inside the radical of a nonzero invariant
  form is the whole algebra. That is all Theorem 2 for quotients needs.
- Forms are treated over any extension field, not only an algebraic closure.
- Existence of a Chevalley basis is proved; the written proof cites it from Humphreys.

## What is not proved

- In `all_types`, the root system is the one Mathlib generates from simple roots with Cartan matrix
  `A`. The base used is some base of it of the right size. That its Cartan matrix is `A` again
  is standard, but is not proved here or in the Mathlib version used.
- `theorem2` and what depends on it are stated for `K ⊗ (ℤ-span)`. Theorem 1 is also proved
  (`ChevalleyBasis.cocycle_iff`) for any Lie algebra over `K` with a Chevalley basis over `K`.
- The remarks in the written proof on other isogeny types, Weil restrictions and the exception sl(2) are not
  formalised. Nor is the classification of ideals.
- That these algebras are the paper's "classical type" is a reading of the paper, not a Lean statement.

## Checking it

`MATHLIB_PACKAGES=<packages folder of a built Mathlib> RECHECK=1 ./build.sh` compiles every file,
prints the axioms of each theorem, and replays each file in the kernel with `leanchecker`. The recorded
run is in [replay-log.txt](replay-log.txt).
