import SYMB47A.LocDer

/-! Two parameters of `S_P` with independent gradients when `D ≥ 2`, and Theorem 1 for all partial derivatives. -/

open MvPolynomial IsLocalRing TensorProduct

namespace SYMB47A

section
variable {σ k : Type*} [Field k] [Fintype σ] (M : Submonoid (MvPolynomial σ k)) {R : Type*} [CommRing R]
  [Algebra (MvPolynomial σ k) R] [Algebra k R] [IsScalarTower k (MvPolynomial σ k) R] [IsLocalization M R]
  (d : σ → Derivation k R R)
  (hd : ∀ i x, d i (algebraMap (MvPolynomial σ k) R x) = algebraMap (MvPolynomial σ k) R (pderiv i x))
include M hd

/-- The chain rule in the module of differentials. -/
theorem D_eq_sum (r : R) : KaehlerDifferential.D k R r =
    ∑ i, d i r • KaehlerDifferential.D k R (algebraMap (MvPolynomial σ k) _ (X i)) := by
  classical
  let G : Derivation k R (Ω[R⁄k]) :=
    ∑ i, (LinearMap.toSpanSingleton R _
      (KaehlerDifferential.D k R (algebraMap (MvPolynomial σ k) _ (X i)))).compDer (d i)
  have hG : ∀ r, G r = ∑ i, d i r • KaehlerDifferential.D k R (algebraMap (MvPolynomial σ k) _ (X i)) := by
    intro r
    let ev : Derivation k R (Ω[R⁄k]) →+ Ω[R⁄k] := AddMonoidHom.mk' (fun G => G r) fun _ _ => rfl
    change ev G = _
    rw [map_sum]
    rfl
  rw [← hG, ← sub_eq_zero, ← Derivation.sub_apply]
  set E := KaehlerDifferential.D k R - G with hE
  have h1 : E.compAlgebraMap (MvPolynomial σ k) = 0 := by
    refine MvPolynomial.derivation_ext fun i => ?_
    change E (algebraMap (MvPolynomial σ k) R (X i)) = 0
    rw [hE, Derivation.sub_apply, hG, sub_eq_zero, Finset.sum_eq_single i]
    · rw [hd, pderiv_X_self, map_one, one_smul]
    · intro j _ hj
      rw [hd, pderiv_X_of_ne hj.symm, map_zero, zero_smul]
    · simp
  have h2 : ∀ x, E (algebraMap (MvPolynomial σ k) R x) = 0 := DFunLike.congr_fun h1
  obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj M r
  have h3 := congrArg E hx
  simp only at h3
  rw [E.leibniz, h2, h2, smul_zero, zero_add] at h3
  exact (IsLocalization.map_units R s).smul_eq_zero.1 h3

/-- An element of the maximal ideal whose gradient vanishes at `P` lies in its square. -/
theorem mem_sq_aux [PerfectField k] [IsLocalRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (h : ∀ i, d i x ∈ maximalIdeal R) : x ∈ maximalIdeal R ^ 2 := by
  have hs : Function.Surjective (algebraMap R (ResidueField R)) := residue_surjective
  have h1 : Algebra.EssFiniteType (MvPolynomial σ k) R := Algebra.EssFiniteType.of_isLocalization _ M
  have h2 : Algebra.EssFiniteType k R := Algebra.EssFiniteType.comp k (MvPolynomial σ k) _
  have h3 : Algebra.EssFiniteType k (ResidueField R) := Algebra.EssFiniteType.comp k R _
  have h4 : Algebra.FormallySmooth (MvPolynomial σ k) R := Algebra.FormallySmooth.of_isLocalization M
  have h5 : Algebra.FormallySmooth k R := Algebra.FormallySmooth.comp k (MvPolynomial σ k) R
  have hinj := (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff (R := k) (P := R)
    (A := ResidueField R) hs).2 inferInstance
  have hk : RingHom.ker (algebraMap R (ResidueField R)) = maximalIdeal R := ker_residue
  have hx' : x ∈ RingHom.ker (algebraMap R (ResidueField R)) := by rw [hk]; exact hx
  have h0 : KaehlerDifferential.kerCotangentToTensor k R (ResidueField R) (Ideal.toCotangent _ ⟨x, hx'⟩) = 0 := by
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent, D_eq_sum M d hd, tmul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h6 : algebraMap R (ResidueField R) (d i x) = 0 := (residue_eq_zero_iff _).2 (h i)
    rw [tmul_smul, smul_tmul', Algebra.smul_def, h6, zero_mul, zero_tmul]
  have h7 := hinj (h0.trans (map_zero _).symm)
  rw [Ideal.toCotangent_eq_zero] at h7
  rw [← hk]; exact h7

end

variable {σ k : Type*} [Field k] [Fintype σ] (P : Ideal (MvPolynomial σ k)) [P.IsPrime]

theorem mem_sq [PerfectField k] {x : Localization.AtPrime P} (hx : x ∈ maximalIdeal (Localization.AtPrime P))
    (h : ∀ i, dl P i x ∈ maximalIdeal (Localization.AtPrime P)) : x ∈ maximalIdeal (Localization.AtPrime P) ^ 2 :=
  mem_sq_aux P.primeCompl (dl P) (dl_apply P) hx h

/-- Two parameters with independent gradients. -/
theorem exists_params [PerfectField k]
    (h : ∀ z ∈ maximalIdeal (Localization.AtPrime P), ¬ maximalIdeal (Localization.AtPrime P) ≤ Ideal.span {z}) :
    ∃ z₁ ∈ maximalIdeal (Localization.AtPrime P), ∃ z₂ ∈ maximalIdeal (Localization.AtPrime P), ∃ a b : σ,
      IsUnit (dl P a z₁) ∧ dl P a z₂ ∈ maximalIdeal (Localization.AtPrime P) ∧ IsUnit (dl P b z₂) := by
  have hN : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have key : ∀ z ∈ maximalIdeal (Localization.AtPrime P), ∃ w ∈ maximalIdeal (Localization.AtPrime P),
      w ∉ Ideal.span {z} ⊔ maximalIdeal (Localization.AtPrime P) ^ 2 := by
    intro z hz
    by_contra hc
    push Not at hc
    refine h z hz (Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal _) (IsNoetherian.noetherian _)
      (IsLocalRing.maximalIdeal_le_jacobson _) ?_)
    rw [smul_eq_mul, ← sq]
    exact hc
  have key2 : ∀ w ∈ maximalIdeal (Localization.AtPrime P), w ∉ maximalIdeal (Localization.AtPrime P) ^ 2 →
      ∃ i, IsUnit (dl P i w) := by
    intro w hw hw2
    by_contra hc
    push Not at hc
    exact hw2 (mem_sq P hw fun i => (mem_maximalIdeal _).2 (hc i))
  obtain ⟨z₁, h1, h1'⟩ := key 0 (Ideal.zero_mem _)
  obtain ⟨a, u, hu⟩ := key2 z₁ h1 fun h => h1' (Ideal.mem_sup_right h)
  obtain ⟨w, h2, h2'⟩ := key z₁ h1
  have h3 : w - dl P a w * ↑u⁻¹ * z₁ ∈ maximalIdeal (Localization.AtPrime P) :=
    Ideal.sub_mem _ h2 (Ideal.mul_mem_left _ _ h1)
  obtain ⟨b, hb⟩ := key2 _ h3 fun h => h2' (by
    have := Ideal.add_mem _ (Ideal.mem_sup_right h : _ ∈ Ideal.span {z₁} ⊔ _)
      (Ideal.mem_sup_left (Ideal.mul_mem_left _ (dl P a w * ↑u⁻¹) (Ideal.mem_span_singleton_self z₁)))
    simpa using this)
  refine ⟨z₁, h1, _, h3, a, b, ⟨u, hu⟩, ?_, hb⟩
  rw [map_sub, (dl P a).leibniz, smul_eq_mul, smul_eq_mul, ← hu]
  have : dl P a w - (dl P a w * ↑u⁻¹ * ↑u + z₁ * dl P a (dl P a w * ↑u⁻¹)) =
      -(z₁ * dl P a (dl P a w * ↑u⁻¹)) := by
    rw [mul_assoc, Units.inv_mul]; ring
  rw [this]
  exact Ideal.neg_mem_iff _ |>.2 (Ideal.mul_mem_right _ _ h1)

/-- Theorem 1 of the written proof for the partial derivatives on `S_P`, `D = dim S_P ≥ 2`. -/
theorem local_all [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Infinite (ResidueField (Localization.AtPrime P))]
    {D : ℕ} (hD : (maximalIdeal (Localization.AtPrime P)).spanFinrank = D) (hD2 : 2 ≤ D)
    {J : Ideal (Localization.AtPrime P)} (hJ : J ≤ maximalIdeal _)
    {q n : ℕ} (hq : 0 < q) {h : Localization.AtPrime P} (hH : h ^ q ∈ J ^ n) (c : σ) :
    h ^ (q - 1) * dl P c h ∈ J ^ (n + 1 - D) := by
  have hN : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hnp : ∀ z ∈ maximalIdeal (Localization.AtPrime P), ¬ maximalIdeal (Localization.AtPrime P) ≤ Ideal.span {z} := by
    intro z hz1 hz
    have h1 : maximalIdeal (Localization.AtPrime P) = Submodule.span _ {z} :=
      le_antisymm hz ((Ideal.span_singleton_le_iff_mem _).2 hz1)
    have h2 := Submodule.spanFinrank_span_le_ncard_of_finite (R := Localization.AtPrime P) (Set.finite_singleton z)
    rw [← h1, Set.ncard_singleton, hD] at h2
    omega
  obtain ⟨s, hs, hsp⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (Localization.AtPrime P)))
  rw [hD] at hs
  let y : Fin D → Localization.AtPrime P := fun i => (s.equivFinOfCardEq hs).symm i
  have hy : Ideal.span (Set.range y) = maximalIdeal (Localization.AtPrime P) := by
    rw [← hsp]
    have : Set.range y = (s : Set (Localization.AtPrime P)) := by
      change Set.range (Subtype.val ∘ (s.equivFinOfCardEq hs).symm) = _
      rw [(s.equivFinOfCardEq hs).symm.surjective.range_comp]
      exact Subtype.range_coe
    rw [this]
  obtain ⟨z₁, hz₁, z₂, hz₂, a, b, ⟨u, hu⟩, hm, ⟨v, hv⟩⟩ := exists_params P hnp
  have h1 : ∀ c, h ^ (q - 1) * (dl P c h - dl P c z₁ * ↑u⁻¹ * dl P a h) ∈ J ^ (n + 1 - D) := by
    intro c
    exact local_pivot P p hz₁ u hu (by omega) y hy hJ hq hH
  have h2 := local_pivot P p hz₂ (c := a) v hv (by omega) y hy hJ hq hH
  have h3 : h ^ (q - 1) * dl P a h ∈ J ^ (n + 1 - D) := by
    have hw : IsUnit (1 - dl P a z₂ * ↑v⁻¹ * (dl P b z₁ * ↑u⁻¹)) := by
      have : dl P a z₂ * ↑v⁻¹ * (dl P b z₁ * ↑u⁻¹) ∈ maximalIdeal (Localization.AtPrime P) := by
        rw [mul_assoc]; exact Ideal.mul_mem_right _ _ hm
      exact isUnit_one_sub_self_of_mem_nonunits _ ((mem_maximalIdeal _).1 this)
    rw [← Ideal.unit_mul_mem_iff_mem _ hw]
    have h4 := Ideal.add_mem _ h2 (Ideal.mul_mem_left _ (dl P a z₂ * ↑v⁻¹) (h1 b))
    convert h4 using 1
    ring
  have h5 := Ideal.add_mem _ (h1 c) (Ideal.mul_mem_left _ (dl P c z₁ * ↑u⁻¹) h3)
  convert h5 using 1
  ring

end SYMB47A

#print axioms SYMB47A.local_all
