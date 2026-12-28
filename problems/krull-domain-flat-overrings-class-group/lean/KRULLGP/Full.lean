import KRULLGP.Main
import KRULLGP.NotNoeth

/-! All of the written Theorem A: `Statement`, the flat clause, and `R` is not Noetherian. -/

universe u

namespace KRULLGP
open MvPolynomial

/-- The written Theorem A in full: over every field `k` there is a Krull domain `R`, a `k`-algebra, that is
globally perinormal, has class group `ℤ`, whose flat overrings are all localizations, and that is not
Noetherian. -/
def FullStatement : Prop :=
  ∀ (k : Type u) [Field k], ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R)
    (_ : IsKrullDomain R), GloballyPerinormal R ∧ Nonempty (DivisorClassGroup R ≃+ ℤ) ∧
      (∀ S : Subalgebra R (FractionRing R), Module.Flat R S → ∃ W : Submonoid R, IsLocalization W S) ∧
      ¬ IsNoetherianRing R

/-- Flat overrings satisfy going-down. -/
theorem GloballyPerinormal.flat {R : Type u} [CommRing R] [IsDomain R] (h : GloballyPerinormal R)
    (S : Subalgebra R (FractionRing R)) (_ : Module.Flat R S) : ∃ W : Submonoid R, IsLocalization W S :=
  h S Algebra.HasGoingDown.of_flat

section
variable (k : Type u) [Field k]

/-- The primes `a s + (b t)^(n+1)`, of degree zero. -/
noncomputable def uu (n : ℕ) : T0 k :=
  X (true, true) * X (false, true) + (X (true, false) * X (false, false)) ^ (n + 1)

theorem uu_hm (n : ℕ) : (G0 k).Hm 0 (uu k n) := by
  have h1 : (G0 k).Hm 0 (X (true, true) * X (false, true) : T0 k) := by
    simpa [sg] using (G0_hm k (true, true)).mul (G0_hm k (false, true))
  have h2 : (G0 k).Hm 0 (X (true, false) * X (false, false) : T0 k) := by
    simpa [sg] using (G0_hm k (true, false)).mul (G0_hm k (false, false))
  refine h1.add ?_
  generalize (X (true, false) * X (false, false) : T0 k) = z at h2
  induction n with
  | zero => simpa using h2
  | succ n ih => rw [pow_succ]; simpa using ih.mul h2

theorem uu_not_dvd (m n : ℕ) (h : m ≠ n) : ¬ uu k m ∣ uu k n := by
  intro hd
  let f : T0 k →+* Polynomial k := eval₂Hom Polynomial.C fun i =>
    if i = (true, false) then Polynomial.X else if i = (false, true) then -Polynomial.X ^ (m + 1) else 1
  have hf : ∀ n, f (uu k n) = Polynomial.X ^ (n + 1) - Polynomial.X ^ (m + 1) := by
    intro n; simp [f, uu]; ring
  have h1 := map_dvd f hd
  rw [hf, hf, sub_self, zero_dvd_iff, sub_eq_zero] at h1
  have := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at this
  omega

theorem uu_prime (n : ℕ) : Prime (uu k n) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine irreducible_mul_X_add _ _ (false, true) (X_ne_zero _) ?_ ?_ ?_
  · rw [vars_X]; simp
  · intro h
    have h1 := vars_mul _ _ (vars_pow _ _ h)
    rw [vars_X, vars_X] at h1
    simp at h1
  · refine (X_prime.irreducible.isRelPrime_iff_not_dvd).2 fun h => ?_
    rcases X_prime.dvd_or_dvd (X_prime.dvd_of_dvd_pow h) with h | h
    · exact X_not_dvd k (by simp) h
    · exact X_not_dvd k (by simp) h

theorem uu_bad (n : ℕ) : (X0 k).Bad (uu k n) := by
  refine ⟨⟨uu_prime k n, 0, uu_hm k n⟩, ?_, ?_⟩
  · change uu k n ∈ RingHom.ker (ρ k false)
    rw [RingHom.mem_ker, uu]; simp [ρ_X]
  · change uu k n ∈ RingHom.ker (ρ k true)
    rw [RingHom.mem_ker, uu]; simp [ρ_X]

/-- A5: the ring of the counterexample is not Noetherian. -/
theorem not_noetherian : ¬ IsNoetherianRing (theCox k).R := by
  obtain ⟨v, hv, hli⟩ := (X0 k).exists_indep (uu k) (uu_bad k) (uu_hm k) (uu_not_dvd k)
  exact (theCox k).not_noetherian (fun c hc => (X0 k).const_mod_P hc) v hv hli

end

/-- The written Theorem A in full. -/
theorem theoremA_full : FullStatement.{u} := fun k _ =>
  ⟨(theCox k).R, inferInstance, inferInstance, inferInstance, inferInstance,
    (theCox k).globallyPerinormal, (theCox k).classGroup, (theCox k).globallyPerinormal.flat,
    not_noetherian k⟩

end KRULLGP

#print axioms KRULLGP.theoremA_full
