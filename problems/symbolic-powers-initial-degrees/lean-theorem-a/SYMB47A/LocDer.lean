import SYMB47A.LocalThm
import SYMB47A.Root

/-! The partial derivatives on the local ring `S_P` of a polynomial ring, and Theorem 1 for the derivations that kill
one parameter. -/

open MvPolynomial

namespace SYMB47A

variable {σ k : Type*} [Field k]

section
variable {S : Type*} [CommRing S] [Algebra k S] (M : Submonoid S) (R : Type*) [CommRing R] [Algebra S R]
  [Algebra k R] [IsScalarTower k S R] [IsLocalization M R]

include M in
/-- A derivation of `S` extends to a localization. -/
theorem exists_extend (D : Derivation k S S) :
    ∃ D' : Derivation k R R, ∀ x, D' (algebraMap S R x) = algebraMap S R (D x) := by
  let l : Ω[S⁄k] →ₗ[S] R := (Algebra.linearMap S R) ∘ₗ D.liftKaehlerDifferential
  have hu : ∀ x : M, IsUnit ((algebraMap S (Module.End S R)) x) := fun x => by
    rw [Module.End.isUnit_iff]
    have := IsLocalization.map_units R x
    convert (this.unit.mulLeft_bijective) using 1
    ext y
    simp [Algebra.smul_def]
  let l' : Ω[R⁄k] →ₗ[S] R := IsLocalizedModule.lift M (KaehlerDifferential.map k k S R) l hu
  let l'' : Ω[R⁄k] →ₗ[R] R := LinearMap.extendScalarsOfIsLocalization M R l'
  refine ⟨l''.compDer (KaehlerDifferential.D k R), fun x => ?_⟩
  change l' (KaehlerDifferential.D k R (algebraMap S R x)) = _
  rw [← KaehlerDifferential.map_D k k S R, IsLocalizedModule.lift_apply]
  simp [l]

omit [Algebra k S] [IsScalarTower k S R] in
include M in
theorem derivation_eq_zero {E : Derivation k R R} (h : ∀ x, E (algebraMap S R x) = 0) (r : R) : E r = 0 := by
  obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj M r
  have h1 := congrArg E hx
  simp only at h1
  rw [E.leibniz, h, h, smul_zero, zero_add, smul_eq_mul] at h1
  exact (IsLocalization.map_units R s).mul_right_eq_zero.1 h1

end

variable [Fintype σ] (P : Ideal (MvPolynomial σ k)) [P.IsPrime]

/-- The partial derivative on `S_P`. -/
noncomputable def dl (i : σ) : Derivation k (Localization.AtPrime P) (Localization.AtPrime P) :=
  (exists_extend P.primeCompl (Localization.AtPrime P) (pderiv (R := k) i)).choose

omit [Fintype σ] in
theorem dl_apply (i : σ) (x : MvPolynomial σ k) :
    dl P i (algebraMap _ (Localization.AtPrime P) x) = algebraMap _ (Localization.AtPrime P) (pderiv i x) :=
  (exists_extend P.primeCompl (Localization.AtPrime P) (pderiv (R := k) i)).choose_spec x

theorem chain_rule (E : Derivation k (Localization.AtPrime P) (Localization.AtPrime P)) (r : Localization.AtPrime P) :
    E r = ∑ i, dl P i r * E (algebraMap (MvPolynomial σ k) _ (X i)) := by
  classical
  let G : Derivation k (Localization.AtPrime P) (Localization.AtPrime P) :=
    ∑ i, E (algebraMap (MvPolynomial σ k) _ (X i)) • dl P i
  have hG : ∀ r, G r = ∑ i, dl P i r * E (algebraMap (MvPolynomial σ k) _ (X i)) := by
    intro r
    let ev : Derivation k (Localization.AtPrime P) (Localization.AtPrime P) →+ Localization.AtPrime P :=
      AddMonoidHom.mk' (fun G => G r) fun _ _ => rfl
    change ev G = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← hG, ← sub_eq_zero, ← Derivation.sub_apply]
  refine derivation_eq_zero P.primeCompl (Localization.AtPrime P) (fun x => ?_) r
  have h1 : (E - G).compAlgebraMap (MvPolynomial σ k) = 0 := by
    refine MvPolynomial.derivation_ext fun i => ?_
    change (E - G) (algebraMap (MvPolynomial σ k) (Localization.AtPrime P) (X i)) = 0
    rw [Derivation.sub_apply, hG, sub_eq_zero, Finset.sum_eq_single i]
    · rw [dl_apply, pderiv_X_self, map_one, one_mul]
    · intro j _ hj
      rw [dl_apply, pderiv_X_of_ne hj.symm, map_zero, zero_mul]
    · simp
  exact DFunLike.congr_fun h1 x

section charP
variable [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

omit [Fintype σ] in
theorem root_mem {b : Ideal (MvPolynomial σ k)} {x : MvPolynomial σ k} (hx : x ∈ fr b p) : root p 1 x ∈ b := by
  have h0 : ∀ c g : MvPolynomial σ k, root p 1 (c ^ p * g) = c * root p 1 g := by
    intro c g; simpa using root_pow_mul p 1 c g
  have h : ∀ y, root p 1 (y * x) ∈ b := by
    refine Submodule.span_induction (p := fun x _ => ∀ y, root p 1 (y * x) ∈ b) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨c, hc, rfl⟩ y
      change root p 1 (y * c ^ p) ∈ b
      rw [mul_comm, h0]
      exact Ideal.mul_mem_right _ _ hc
    · intro y; rw [mul_zero, map_zero]; exact b.zero_mem
    · intro x y _ _ hx hy z; rw [mul_add, map_add]; exact b.add_mem (hx z) (hy z)
    · intro c x _ hx y; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  simpa using h 1

include p in
omit [Fintype σ] in
/-- Purity of Frobenius on `S_P`. -/
theorem pure_loc (B : Ideal (Localization.AtPrime P)) (x : Localization.AtPrime P) (hx : x ^ p ∈ fr B p) : x ∈ B := by
  set A := algebraMap (MvPolynomial σ k) (Localization.AtPrime P) with hA
  let b := B.comap A
  have h1 : fr B p ≤ (fr b p).map A := by
    rw [fr, Ideal.span_le]
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨⟨y, s⟩, hy⟩ := IsLocalization.surj P.primeCompl c
    simp only at hy
    have hs := IsLocalization.map_units (Localization.AtPrime P) s
    have hyb : y ∈ b := by
      change A y ∈ B
      rw [hA, ← hy]; exact B.mul_mem_right _ hc
    change c ^ p ∈ (fr b p).map A
    rw [← Ideal.mul_unit_mem_iff_mem _ (hs.pow p), ← mul_pow, hy, ← map_pow]
    exact Ideal.mem_map_of_mem _ (pow_mem_fr hyb p)
  obtain ⟨⟨y, s⟩, hy⟩ := IsLocalization.surj P.primeCompl x
  simp only at hy
  have hs := IsLocalization.map_units (Localization.AtPrime P) s
  have h2 : A (y ^ p) ∈ (fr b p).map A := by
    rw [map_pow, hA, ← hy, mul_pow]
    exact Ideal.mul_mem_right _ _ (h1 hx)
  rw [hA, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at h2
  obtain ⟨t, ht, h2⟩ := h2
  have h3 : (t * y) ^ p ∈ fr b p := by
    obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
    have : (t * y) ^ p = t ^ p' * (t * y ^ p) := by
      rw [mul_pow]; nth_rw 1 [hp']; ring
    rw [this]; exact Ideal.mul_mem_left _ _ h2
  have h4 := root_mem p h3
  have h5 := root_of_pow p 1 (t * y)
  rw [pow_one] at h5
  rw [h5] at h4
  have h6 : A (t * y) ∈ B := h4
  rw [map_mul, Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units (Localization.AtPrime P) (⟨t, ht⟩ : P.primeCompl)),
    hA, ← hy, Ideal.mul_unit_mem_iff_mem _ hs] at h6
  exact h6

omit [PerfectField k] in
/-- `∂_c - (∂_c z / ∂_a z) ∂_a` has `p`-th iterate zero. -/
theorem iterate_zero {z : Localization.AtPrime P} {a c : σ} (u : (Localization.AtPrime P)ˣ)
    (hu : (u : Localization.AtPrime P) = dl P a z) (r : Localization.AtPrime P) :
    (dl P c - (dl P c z * ↑u⁻¹) • dl P a)^[p] r = 0 := by
  classical
  have : CharP (Localization.AtPrime P) p :=
    charP_of_injective_algebraMap (algebraMap k (Localization.AtPrime P)).injective p
  set D := dl P c - (dl P c z * ↑u⁻¹) • dl P a with hD
  have hDz : D z = 0 := by
    rw [hD, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, ← hu, mul_assoc, Units.inv_mul, mul_one, sub_self]
  have hfix : ∀ n, 2 ≤ n → ∀ w, D (D w) = 0 → D^[n] w = 0 := by
    intro n hn w hw
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hw]
    exact Function.iterate_fixed (map_zero D) m
  have hp2 := (Fact.out : p.Prime).two_le
  have h1 : ∀ i, i ≠ a → iterDer p D (algebraMap (MvPolynomial σ k) _ (X i)) = 0 := by
    intro i hi
    have h2 : D (algebraMap (MvPolynomial σ k) _ (X i)) = if i = c then 1 else 0 := by
      rw [hD, Derivation.sub_apply, Derivation.smul_apply, dl_apply, dl_apply, pderiv_X_of_ne hi, map_zero, smul_zero,
        sub_zero]
      split_ifs with h
      · rw [h, pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne h, map_zero]
    have h3 : D (D (algebraMap (MvPolynomial σ k) _ (X i))) = 0 := by
      rw [h2]; split_ifs
      · exact D.map_one_eq_zero
      · exact map_zero D
    rw [iterDer_apply, hfix p hp2 _ h3]
  have h4 : iterDer p D (algebraMap (MvPolynomial σ k) _ (X a)) = 0 := by
    have h5 := chain_rule P (iterDer p D) z
    rw [Finset.sum_eq_single a (fun i _ hi => by rw [h1 i hi, mul_zero]) (by simp), iterDer_apply,
      hfix p hp2 z (by rw [hDz, map_zero]), ← hu] at h5
    exact (u.isUnit.mul_right_eq_zero).1 h5.symm
  rw [← iterDer_apply, chain_rule]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = a
  · rw [hi, h4, mul_zero]
  · rw [h1 i hi, mul_zero]

open IsLocalRing in
include p in
/-- Theorem 1 for the derivation `∂_c - (∂_c z / ∂_a z) ∂_a`. -/
theorem local_pivot [Infinite (ResidueField (Localization.AtPrime P))] {z : Localization.AtPrime P}
    (hz : z ∈ maximalIdeal (Localization.AtPrime P)) {a c : σ} (u : (Localization.AtPrime P)ˣ)
    (hu : (u : Localization.AtPrime P) = dl P a z)
    {D : ℕ} (hD : 0 < D) (y : Fin D → Localization.AtPrime P)
    (hy : Ideal.span (Set.range y) = maximalIdeal (Localization.AtPrime P))
    {J : Ideal (Localization.AtPrime P)} (hJ : J ≤ maximalIdeal _)
    {q n : ℕ} (hq : 0 < q) {h : Localization.AtPrime P} (hH : h ^ q ∈ J ^ n) :
    h ^ (q - 1) * (dl P c h - dl P c z * ↑u⁻¹ * dl P a h) ∈ J ^ (n + 1 - D) := by
  have : CharP (Localization.AtPrime P) p :=
    charP_of_injective_algebraMap (algebraMap k (Localization.AtPrime P)).injective p
  have : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  let D' := dl P c - (dl P c z * ↑u⁻¹) • dl P a
  let δ := (↑u⁻¹ : Localization.AtPrime P) • dl P a
  have h1 : D' z = 0 := by
    simp only [D', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    rw [← hu, mul_assoc, Units.inv_mul, mul_one, sub_self]
  have h2 : δ z = 1 := by
    simp only [δ, Derivation.smul_apply, smul_eq_mul]
    rw [← hu, Units.inv_mul]
  have h3 := local_general p (trop p D' δ) (trop_pow_mul p D' δ) (Fact.out : p.Prime).one_lt (pure_loc P p)
    (trop_formula p D' δ h1 h2 h (iterate_zero P p u hu h)) hz hD y hy hJ hq hH
  simpa [D'] using h3

end charP

end SYMB47A

#print axioms SYMB47A.local_pivot
