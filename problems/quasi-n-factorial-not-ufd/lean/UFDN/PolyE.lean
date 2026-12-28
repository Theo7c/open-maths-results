import UFDN.Sub

/-! `R[x_j]` is a polynomial ring over `R`. -/

namespace UFDN
universe u
noncomputable section
variable {k : Type u} [Field k] {R : Subalgebra k (A k)} {j : Ix}

def Phi (R : Subalgebra k (A k)) (j : Ix) : Polynomial R →+* A k :=
  Polynomial.eval₂RingHom R.val.toRingHom (X j 1)

theorem Phi_monomial (n : ℕ) (r : R) : Phi R j (Polynomial.monomial n r) = (r : A k) * X j n := by
  simp [Phi, Polynomial.eval₂_monomial, X_pow]

theorem co_Phi (hF : Fresh R j) (p : Polynomial R) (i : ℤ) :
    co j i (Phi R j p) = if 0 ≤ i then ((p.coeff i.toNat : R) : A k) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, co_add, hp, hq]; split_ifs <;> simp
  | monomial n r =>
    rw [Phi_monomial, co_fr_X (hF (r : A k) r.2), Polynomial.coeff_monomial]
    by_cases h : i = n
    · subst h; simp
    · rw [ite_eq_right h]
      split_ifs with h1 h2
      · omega
      · rfl
      · rfl

theorem Phi_mem (hF : Fresh R j) (p : Polynomial R) : Phi R j p ∈ Poly R j := by
  refine mem_Poly.mpr ⟨fun i hi => ?_, fun i => ?_⟩ <;> rw [co_Phi hF]
  · rw [ite_eq_right (by omega)]
  · split_ifs
    · exact Subtype.property _
    · exact R.zero_mem

def polyHom (hF : Fresh R j) : Polynomial R →+* Poly R j :=
  (Phi R j).codRestrict (Poly R j) (Phi_mem hF)

theorem polyHom_bij (hF : Fresh R j) : Function.Bijective (polyHom hF) := by
  constructor
  · intro p q h
    have h' : Phi R j p = Phi R j q := congrArg Subtype.val h
    refine Polynomial.ext fun n => Subtype.ext ?_
    have := congrArg (co j (n : ℤ)) h'
    rw [co_Phi hF, co_Phi hF] at this
    simpa using this
  · rintro ⟨f, hf⟩
    refine ⟨∑ i ∈ exps j f, Polynomial.monomial i.toNat ⟨co j i f, hf.2 i⟩, Subtype.ext ?_⟩
    change Phi R j _ = f
    rw [map_sum]
    conv_rhs => rw [expand (Finset.Subset.refl (exps j f))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Phi_monomial]
    by_cases hi : i < 0
    · simp [hf.1 i hi]
    · rw [show ((i.toNat : ℕ) : ℤ) = i by omega]

def polyEquiv (hF : Fresh R j) : Polynomial R ≃+* Poly R j :=
  RingEquiv.ofBijective (polyHom hF) (polyHom_bij hF)

theorem Poly_ufd (hF : Fresh R j) [UniqueFactorizationMonoid R] :
    UniqueFactorizationMonoid (Poly R j) :=
  (polyEquiv hF).toMulEquiv.uniqueFactorizationMonoid inferInstance

theorem Poly_icl (hF : Fresh R j) [IsIntegrallyClosed R] : IsIntegrallyClosed (Poly R j) :=
  @IsIntegrallyClosed.of_equiv (Polynomial R) (Poly R j) _ _ (polyEquiv hF) _

theorem Poly_prime_X (hF : Fresh R j) :
    Prime (⟨X j 1, X_mem_Poly (by norm_num)⟩ : Poly R j) := by
  have h : polyEquiv hF Polynomial.X = ⟨X j 1, X_mem_Poly (by norm_num)⟩ := by
    apply Subtype.ext
    change Phi R j Polynomial.X = X j 1
    simp [Phi]
  rw [← h]
  exact (MulEquiv.prime_iff (polyEquiv hF).toMulEquiv).mpr Polynomial.prime_X
end
end UFDN
