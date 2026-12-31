# Lean report: robust self-testing from tilted CHSH, Conjecture 1 of arXiv:1902.00870v4

The row claims Conjecture 1 for every α in [0, 2). Before, Lean had the operator inequality only and the step from it to the conjecture (Section III of the source) was cited. That step is now in Lean too. AI-written; not peer reviewed; no novelty claim.

## Statement proved

```lean
def Conjecture1 : Prop :=
  ∀ (n p : Type) [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] (α β : ℝ) (ρ : Matrix (n × p) (n × p) ℂ)
    (A0 A1 : Matrix n n ℂ) (B0 B1 : Matrix p p ℂ) (u v : QubitBasis), 0 ≤ α → α < 2 → IsState ρ →
    IsObservable A0 → IsObservable A1 → IsObservable B0 → IsObservable B1 → (bellOp α A0 A1 B0 B1 * ρ).trace = β →
    s α * β + μ α ≤ extractability ρ (target α u v)

theorem conjecture1 : Conjecture1
```

Definitions are in `TCHSH/SelfTest.lean` and `TCHSH/Defs.lean`. Reading choices, compared with the source:

- Spaces are finite-dimensional, as the source assumes. States are arbitrary density matrices, pure or mixed.
- An observable is Hermitian with -1 ≤ A ≤ 1, so measurements need not be projective. `conjecture1_measurements` is the same statement for two-outcome measurements given by positive operators that sum to 1, and `IsObservable.measurement` shows that every observable arises that way.
- Extractability is the supremum of the fidelity F((Λ_A ⊗ Λ_B)(ρ), Φ^α) over pairs of quantum channels: completely positive (for every ancilla size k) and trace preserving. The source writes a maximum. `exists_channels` gives explicit channels whose fidelity is at least the bound (they need not be the best ones), so the choice does not matter here.
- The fidelity is ‖√A √B‖₁², as in the source; `fidelity_pure` proves that it equals tr(AΦ) for a pure Φ.
- The target is cos θ_α |u₀v₀⟩ + sin θ_α |u₁v₁⟩ with the source's θ_α and any orthonormal bases u, v. `Φ_eq` links it to the Pauli form in the source's appendix.
- s_α and μ_α are the source's constants.

## How the reduction is proved

`dec_all` (`TCHSH/Reduction.lean`): for any two observables A₀, A₁ there are finitely many maps V_i into a qubit and angles a_i in [0, π/2] with ∑ V_i*V_i = 1, ∑ V_i* A₀(a_i) V_i = A₀ and ∑ V_i* A₁(a_i) V_i = A₁, where A_r(a) = cos a X + (-1)^r sin a Z.

1. Dilation: A is the corner of the projective observable [[A, √(1-A²)], [√(1-A²), -A]]. This is done for one observable and then for the other.
2. For projective A₀, A₁ the operator C = (A₀A₁ + A₁A₀)/2 commutes with both. In an eigenbasis of C, with eigenvalues cos 2a_j, the maps V_j are written down directly. This plays the part of Jordan's lemma, and the 1 x 1 blocks (a = 0 or π/2) come out of the same formula.

`exists_channels` (`TCHSH/Conjecture.lean`) applies the source's qubit channels after the maps V_i, sums the operator inequality over all pairs of blocks, and takes the trace against ρ.

## Checks that the statement is not empty

`tight`: for each α in [0, 2) the state Φ_α with the ideal observables satisfies all the hypotheses, has violation √(8+2α²), there s_α β + μ_α = 1, and the extractability is exactly 1. `extractability_max`: any realisation with the maximal violation has extractability exactly 1. `tensorMap_kronecker`: the product of two channels acts correctly on product operators.

## Differences from the written proof

- The written proof cites Section III of the source; Lean proves what is needed from it, by the shorter route above.
- The operator inequality is unchanged: it uses polynomial enclosures checked by Lean's kernel in place of the interval programs (see README.md).

- The 14 enclosure files `BoxP1L*`, `BoxP1R*`, `BoxP2*` now use `staged_box` (`TCHSH/Stage.lean`), which cuts the same calculation into a chain of shorter theorems. As published, `BoxP1L0` alone needed more than 3 GB of memory; the others have the same form. The final statements are the same, each piece is checked by the kernel, and nothing in the command is trusted.

No error was found in the written proof or in the source's Section III reduction as used here.

## Not proved in Lean

- The source's other results, the infinite-dimensional case, and tightness of the bound below the maximal violation. The row does not claim them.
- Anything about earlier work.

## Check it

    MATHLIB_PACKAGES=<packages folder of a built Mathlib at commit d13f23b723> RECHECK=1 ./build.sh

Lean 4.34.1. It compiles all 162 modules and replays each one with `leanchecker`. The output of the last clean run is in replay-log.txt.
