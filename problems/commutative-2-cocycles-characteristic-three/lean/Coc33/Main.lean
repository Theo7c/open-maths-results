/-
The main theorems on Conjecture 3.3 of Dzhumadil'daev and Zusmanovich (arXiv:0907.4780) for the
Lie algebras given by a Chevalley basis, in characteristic 3. AI-written. Apache 2.0.
-/
import Coc33.Forms
import Coc33.Lattice
import Coc33.Exist
import Coc33.Types
import Coc33.Descent

open Module Set RootPairing TensorProduct RootPairing.GeckConstruction

namespace Coc33

section Main

variable {ι F M N 𝔤 : Type*} [Finite ι] [Field F] [CharZero F]
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  {P : RootPairing ι F M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  {b : P.Base} [LieRing 𝔤] [LieAlgebra F 𝔤]

/-- The Lie algebra over `K` given by a Chevalley basis: `K ⊗ 𝔤_ℤ`, where `𝔤_ℤ` is the integral
span of the basis. -/
abbrev ChevalleyBasis.algebra (C : ChevalleyBasis b F 𝔤) (K : Type*) [CommRing K] : Type _ :=
  K ⊗[ℤ] C.Lattice

variable (C : ChevalleyBasis b F 𝔤) (hb : 2 ≤ b.support.card) (K : Type*) [Field K] [CharP K 3]
include hb

/-- **Theorem 1.** On `L` the commutative 2-cocycles are exactly the symmetric invariant forms. -/
theorem theorem1 : commTwoCocycles K (C.algebra K) = symmInvariantForms K (C.algebra K) :=
  Submodule.ext fun φ => (C.latticeBasis.baseChange K).cocycle_iff hb φ

/-- **Theorem 1, quotients.** The same on every quotient of `L`. -/
theorem theorem1_quotient (I : LieIdeal K (C.algebra K)) :
    commTwoCocycles K (C.algebra K ⧸ I) = symmInvariantForms K (C.algebra K ⧸ I) :=
  Submodule.ext fun φ => (C.latticeBasis.baseChange K).cocycle_iff_quotient hb I φ

/-- **Theorem 2.** That space is one-dimensional for `L`. -/
theorem theorem2 : finrank K (symmInvariantForms K (C.algebra K)) = 1 := by
  have : Nonempty ι := ⟨(two_roots hb).choose⟩
  obtain ⟨φ, hφ, h0⟩ := C.latticeBasis.exists_form K
  exact (C.latticeBasis.baseChange K).finrank_eq_one' hφ hb h0

/-- **Theorem 2, quotients.** It is one-dimensional for every quotient by a proper ideal. -/
theorem theorem2_quotient (I : LieIdeal K (C.algebra K)) (hI : I ≠ ⊤) :
    finrank K (symmInvariantForms K (C.algebra K ⧸ I)) = 1 := by
  have : Nonempty ι := ⟨(two_roots hb).choose⟩
  obtain ⟨φ, hφ, h0⟩ := C.latticeBasis.exists_form K
  exact (C.latticeBasis.baseChange K).finrank_quotient hφ hb h0 I hI

/-- **Conjecture 3.3 for `L` and its quotients**: both clauses together. -/
theorem conjecture (I : LieIdeal K (C.algebra K)) (hI : I ≠ ⊤) :
    commTwoCocycles K (C.algebra K ⧸ I) = symmInvariantForms K (C.algebra K ⧸ I) ∧
      finrank K (commTwoCocycles K (C.algebra K ⧸ I)) = 1 :=
  ⟨theorem1_quotient C hb K I, by
    rw [theorem1_quotient C hb K I]; exact theorem2_quotient C hb K I hI⟩

/-- **Forms.** Let `L'` be a Lie algebra over `K` that becomes isomorphic, over some extension field
`E` (for instance an algebraic closure), to `L_E` or to a quotient of `L_E` by a proper ideal
(`I = ⊥` is allowed). Then both statements hold for `L'` over `K`. -/
theorem forms {E L' : Type*} [Field E] [Algebra K E] [LieRing L'] [LieAlgebra K L']
    (I : LieIdeal E (C.algebra E)) (hI : I ≠ ⊤) (e : E ⊗[K] L' ≃ₗ⁅E⁆ (C.algebra E ⧸ I)) :
    commTwoCocycles K L' = symmInvariantForms K L' ∧
      finrank K (commTwoCocycles K L') = 1 := by
  have : CharP E 3 := charP_of_injective_algebraMap (algebraMap K E).injective 3
  have h1 : commTwoCocycles K L' = symmInvariantForms K L' :=
    Submodule.ext fun φ => cocycle_iff_of_form e
      (fun ψ => ((C.latticeBasis.baseChange E).cocycle_iff_quotient hb I ψ).mp)
      (fun _ => isCommTwoCocycle_of_invariant) φ
  exact ⟨h1, by rw [h1]; exact finrank_of_form e (theorem2_quotient C hb E I hI)⟩

/-- **Forms**, for `L_E` itself. -/
theorem forms' {E L' : Type*} [Field E] [Algebra K E] [LieRing L'] [LieAlgebra K L']
    (e : E ⊗[K] L' ≃ₗ⁅E⁆ C.algebra E) :
    commTwoCocycles K L' = symmInvariantForms K L' ∧
      finrank K (commTwoCocycles K L') = 1 := by
  have : CharP E 3 := charP_of_injective_algebraMap (algebraMap K E).injective 3
  have h1 : commTwoCocycles K L' = symmInvariantForms K L' :=
    Submodule.ext fun φ => cocycle_iff_of_form e
      (fun ψ => ((C.latticeBasis.baseChange E).cocycle_iff hb ψ).mp)
      (fun _ => isCommTwoCocycle_of_invariant) φ
  exact ⟨h1, by rw [h1]; exact finrank_of_form e (theorem2 C hb E)⟩

end Main

/-! ### The hypotheses are met, for every irreducible root system and in every type -/

section Nonvacuous

/-- Every irreducible reduced crystallographic root system over an algebraically closed field of
characteristic zero, with any base, has a Lie algebra with a Chevalley basis: Geck's algebra. -/
theorem exists_chevalley {ι F M N : Type*} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    [IsAlgClosed F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    {P : RootPairing ι F M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    [P.IsRootSystem] (b : P.Base) : Nonempty (ChevalleyBasis b F (lieAlgebra b)) :=
  geck_chevalleyBasis b

/-- The root system of the Cartan matrix `A` has a base of size `n`, irreducibility, and a Lie
algebra with a Chevalley basis. -/
def Realised {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) : Prop :=
  ∃ hA : A.IsFiniteCartan, ∃ b : (hA.toRootPairing (AlgebraicClosure ℚ)).Base,
    (hA.toRootPairing (AlgebraicClosure ℚ)).IsIrreducible ∧
    b.support.card = Fintype.card n ∧
    ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra (AlgebraicClosure ℚ) 𝔤),
      Nonempty (ChevalleyBasis b (AlgebraicClosure ℚ) 𝔤)

lemma realised_of {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℤ}
    (hA : A.IsFiniteCartan) (hI : A.IsIndecomposable) : Realised A := by
  classical
  have h1 := hA.isIrreducible_toRootPairing (AlgebraicClosure ℚ) hI
  obtain ⟨b⟩ := (hA.toRootPairing (AlgebraicClosure ℚ)).nonempty_base
  have := Fintype.ofFinite (hA.toRealisation (hA.isUnit_map (AlgebraicClosure ℚ)).invertible).idx
  refine ⟨hA, b, h1, ?_, lieAlgebra b, inferInstance, inferInstance, exists_chevalley b⟩
  have h2 := finrank_eq_card_basis b.toWeightBasis
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
  exact h2.symm

open CartanMatrix

/-- All types: `A_n (n ≥ 1)`, `B_n (n ≥ 1)`, `C_n (n ≥ 1)`, `D_n (n ≥ 3)`, `E_6`, `E_7`, `E_8`,
`F_4`, `G_2`. Here `A n`, … are Mathlib's Cartan matrices, of size `n`. -/
theorem all_types :
    (∀ n, 1 ≤ n → Realised (A n)) ∧ (∀ n, 1 ≤ n → Realised (B n)) ∧
    (∀ n, 1 ≤ n → Realised (C n)) ∧ (∀ n, 3 ≤ n → Realised (D n)) ∧
    Realised (E 6) ∧ Realised (E 7) ∧ Realised (E 8) ∧ Realised F₄ ∧ Realised G₂ := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_,
    realised_of finite_E6 indec_E6, realised_of finite_E7 indec_E7,
    realised_of finite_E8 indec_E8, realised_of finite_F4 indec_F4,
    realised_of finite_G2 indec_G2⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact realised_of (finite_A n) (indec_A n hn)
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact realised_of (finite_B n) (indec_B n hn)
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact realised_of (finite_C n) (indec_C n hn)
  · have : Nonempty (Fin n) := ⟨⟨0, by lia⟩⟩
    exact realised_of (finite_D n hn) (indec_D n hn)

end Nonvacuous

end Coc33
