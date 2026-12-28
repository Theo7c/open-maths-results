import SYMB47X.Defs

/-! Small cases showing that the definitions behave as intended and that the hypotheses of `Question47` can hold. -/

open MvPolynomial

namespace SYMB47X

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `I^(0) = S`. -/
example {S : Type*} [CommRing S] (I : Ideal S) : symbolicPower I 0 = ⊤ := by
  simp [symbolicPower, Ideal.one_eq_top, Ideal.map_top]

/-- For a prime ideal, `P^(1) = P`. -/
example {S : Type*} [CommRing S] [IsNoetherianRing S] (Q : Ideal S) [hQ : Q.IsPrime] :
    symbolicPower Q 1 = Q := by
  have h := associatedPrimes.eq_singleton_of_isPrimary hQ.isPrimary
  rw [hQ.radical] at h
  apply le_antisymm
  · refine (iInf₂_le Q (h ▸ rfl)).trans ?_
    intro g hg
    rw [pow_one, Ideal.mem_comap,
      IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl] at hg
    obtain ⟨s, hs, hsg⟩ := hg
    exact (hQ.mem_or_mem hsg).resolve_left hs
  · refine le_iInf₂ fun _ _ => ?_
    rw [pow_one]
    exact Ideal.le_comap_map

/-- `α(S) = 0`. -/
example {σ k : Type*} [Field k] : alpha (⊤ : Ideal (MvPolynomial σ k)) = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨1, trivial, one_ne_zero, isHomogeneous_one _ _⟩)

/-- `α((x_0)) = 1`. -/
theorem alpha_X {k : Type*} [Field k] : alpha (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨X 0, Ideal.subset_span rfl, X_ne_zero _, isHomogeneous_X _ _⟩
  · refine le_csInf ⟨1, X 0, Ideal.subset_span rfl, X_ne_zero _, isHomogeneous_X _ _⟩ ?_
    rintro d ⟨F, hF, h0, hd⟩
    by_contra h
    obtain rfl : d = 0 := by omega
    obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton.1 hF
    have hG : G ≠ 0 := right_ne_zero_of_mul h0
    have := hd.totalDegree h0
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) hG, totalDegree_X] at this
    omega

/-- The hypotheses of `Question47` hold for `I = (x_0)` over any field, for example `F_2`. -/
example {k : Type*} [Field k] : IsGraded (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) ∧
    Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ≠ ⊥ ∧ Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ≠ ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · refine Ideal.homogeneous_span _ _ ?_
    rintro _ rfl
    exact ⟨1, isHomogeneous_X k 0⟩
  · rw [Ne, Ideal.span_singleton_eq_bot]
    exact X_ne_zero 0
  · intro h
    have h1 := alpha_X (k := k)
    rw [h, show alpha (⊤ : Ideal (MvPolynomial (Fin 2) k)) = 0 from
      Nat.sInf_eq_zero.2 (Or.inl ⟨1, trivial, one_ne_zero, isHomogeneous_one _ _⟩)] at h1
    omega

example : PerfectField (ZMod 2) := inferInstance

end SYMB47X
