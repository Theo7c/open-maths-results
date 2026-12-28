import TORNIL.Defs

/-! Jordan basis of a nilpotent endomorphism, from Mathlib's structure theorem over `F[X]`. -/

namespace TORNIL
open Module Polynomial DirectSum

universe u
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Basis `1, X, ..., X ^ (e-1)` of `F[X] / (X ^ e)`. -/
lemma cyclic_basis (e : ℕ) : ∃ b : Basis (Fin e) F (F[X] ⧸ F[X] ∙ (X ^ e : F[X])),
    ∀ i : Fin e, (X : F[X]) • b i = if h : i.val + 1 < e then b ⟨i.val + 1, h⟩ else 0 := by
  have hm : (X ^ e : F[X]).Monic := monic_X_pow e
  have hd : (X ^ e : F[X]).natDegree = e := natDegree_X_pow e
  let b0 : Basis (Fin e) F (AdjoinRoot (X ^ e : F[X])) :=
    (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr (by simp))
  have hb0 : ∀ i : Fin e, b0 i = AdjoinRoot.mk (X ^ e : F[X]) (X ^ i.val) := by
    intro i
    simp [b0, AdjoinRoot.powerBasis'_gen]
  let b1 : Basis (Fin e) F (F[X] ⧸ F[X] ∙ (X ^ e : F[X])) := b0
  have hb1 : ∀ i : Fin e, b1 i = Submodule.Quotient.mk (X ^ i.val) := hb0
  refine ⟨b1, fun i => ?_⟩
  rw [hb1, ← Submodule.Quotient.mk_smul, smul_eq_mul, ← pow_succ']
  split_ifs with h
  · rw [hb1]
  · have : i.val + 1 = e := by omega
    rw [this, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton_self _

theorem jordan_basis (f : End F V) (hf : IsNilpotent f) :
    ∃ (d : ℕ) (e : Fin d → ℕ) (b : Basis (Σ i, Fin (e i)) F V),
      ∀ i (j : Fin (e i)), f (b ⟨i, j⟩) =
        if h : j.val + 1 < e i then b ⟨i, ⟨j.val + 1, h⟩⟩ else 0 := by
  classical
  obtain ⟨m, hm⟩ := hf
  have ht : Module.IsTorsion' (AEval' f) (Submonoid.powers (X : F[X])) := by
    intro x
    refine ⟨⟨X ^ m, m, rfl⟩, ?_⟩
    obtain ⟨x, rfl⟩ := (AEval'.of f).surjective x
    change (X ^ m : F[X]) • AEval'.of f x = 0
    rw [AEval'.X_pow_smul_of, hm]; simp
  obtain ⟨d, e, ⟨φ0⟩⟩ := torsion_by_prime_power_decomposition (irreducible_X (R := F)) ht
  choose b hb using fun i => cyclic_basis (F := F) (e i)
  let φ := φ0.trans (DirectSum.linearEquivFunOnFintype F[X] (Fin d)
    (fun i => F[X] ⧸ F[X] ∙ (X ^ e i : F[X])))
  let B : Basis (Σ i, Fin (e i)) F (∀ i : Fin d, F[X] ⧸ F[X] ∙ (X ^ e i : F[X])) := Pi.basis b
  have hB : ∀ i j, B ⟨i, j⟩ = Pi.single i (b i j) := fun i j => Pi.basis_apply b ⟨i, j⟩
  let Φ : V ≃ₗ[F] (∀ i : Fin d, F[X] ⧸ F[X] ∙ (X ^ e i : F[X])) :=
    (AEval'.of f).trans (φ.restrictScalars F)
  have hΦ : ∀ x, Φ (f x) = (X : F[X]) • Φ x := by
    intro x
    change φ (AEval'.of f (f x)) = X • φ (AEval'.of f x)
    rw [← map_smul, AEval'.X_smul_of]
  refine ⟨d, e, B.map Φ.symm, fun i j => ?_⟩
  apply Φ.injective
  rw [hΦ]
  simp only [Basis.map_apply, LinearEquiv.apply_symm_apply]
  rw [hB, ← Pi.single_smul, hb]
  split_ifs with h
  · rw [LinearEquiv.apply_symm_apply, hB]
  · simp
end TORNIL
