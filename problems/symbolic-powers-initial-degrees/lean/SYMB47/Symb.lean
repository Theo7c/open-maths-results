import SYMB47.Defs

/-! `I` is `P`-primary, and `I^(n)` in elementary terms. -/

open MvPolynomial

namespace SYMB47

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {r : ℕ}

theorem mem_I {q e : ℕ} {g : Sr k r} : g ∈ I k r q e ↔ ∃ s ∉ P k r, s * g ∈ J k r q e := by
  rw [I, Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff (P k r).primeCompl]
  rfl

theorem J_le_I (q e : ℕ) : J k r q e ≤ I k r q e := Ideal.le_comap_map

theorem vx_mem : vx k r ∈ P k r := Ideal.subset_span (Or.inl rfl)
theorem vy_mem (j : Fin r) : vy k r j ∈ P k r := Ideal.subset_span (Or.inr ⟨j, rfl⟩)
theorem vw_notMem : vw k r ∉ P k r := by
  rw [P_eq_ker, RingHom.mem_ker, vw]
  change ¬ aeval _ _ = _
  rw [aeval_X, Fin.snoc_last]
  exact Polynomial.X_ne_zero

theorem prod_mem_radical {A : Ideal (Sr k r)} (hr : 0 < r) {e : ℕ} (he : 0 < e)
    (h : ∀ j, vy k r j ∈ A) : ∏ j, vy k r j ^ e ∈ A :=
  Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨0, hr⟩))
    (Ideal.pow_mem_of_mem _ (h _) _ he)

theorem J_le_P {q e : ℕ} (hr : 0 < r) (he : 0 < e) (hq : 0 < q) : J k r q e ≤ P k r := by
  rw [J, Ideal.span_le]
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ vx_mem) (prod_mem_radical hr he vy_mem)
  · exact Ideal.pow_mem_of_mem _ (vy_mem j) _ (Nat.mul_pos he hq)

theorem radical_map {q e : ℕ} (hr : 0 < r) (he : 0 < e) (hq : 0 < q) :
    ((J k r q e).map (algebraMap (Sr k r) (Localization.AtPrime (P k r)))).radical =
      IsLocalRing.maximalIdeal (Localization.AtPrime (P k r)) := by
  set L := Localization.AtPrime (P k r)
  set φ := algebraMap (Sr k r) L
  apply le_antisymm
  · refine (Ideal.IsPrime.radical_le_iff inferInstance).2 ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono (J_le_P hr he hq)
  · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    set A := ((J k r q e).map φ).radical.comap φ
    have hJ : J k r q e ≤ A := fun g hg => Ideal.le_radical (Ideal.mem_map_of_mem φ hg)
    have hy : ∀ j, vy k r j ∈ A := by
      intro j
      have h1 : vy k r j ^ (e * q) ∈ A := hJ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
      rw [Ideal.mem_comap, map_pow] at h1
      exact Ideal.mem_radical_of_pow_mem h1
    rw [P, Ideal.span_le]
    rintro _ (rfl | ⟨j, rfl⟩)
    · have h1 : f k r e ∈ A := hJ (Ideal.subset_span (Or.inl rfl))
      have h2 := (Ideal.add_mem_iff_left _ (prod_mem_radical hr he hy)).1 h1
      rw [Ideal.mem_comap, map_mul, mul_comm] at h2
      have hu : IsUnit (φ (vw k r ^ (r * e - 1))) :=
        IsLocalization.map_units L (⟨_, Submonoid.pow_mem _ vw_notMem _⟩ : (P k r).primeCompl)
      exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h2
    · exact hy j

theorem isPrimary_I {q e : ℕ} (hr : 0 < r) (he : 0 < e) (hq : 0 < q) :
    (I k r q e).IsPrimary := by
  refine Ideal.IsPrimary.comap (Ideal.isPrimary_of_isMaximal_radical ?_) _
  rw [radical_map hr he hq]
  infer_instance

theorem radical_I {q e : ℕ} (hr : 0 < r) (he : 0 < e) (hq : 0 < q) :
    (I k r q e).radical = P k r := by
  rw [I, ← Ideal.comap_radical, radical_map hr he hq]
  ext g
  rw [Ideal.mem_comap, ← not_iff_not]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
    IsLocalization.AtPrime.isUnit_to_map_iff _ (P k r)]
  rfl

theorem mem_symbolicPower {q e : ℕ} (hr : 0 < r) (he : 0 < e) (hq : 0 < q) (n : ℕ) (g : Sr k r) :
    g ∈ symbolicPower (I k r q e) n ↔ ∃ s ∉ P k r, s * g ∈ J k r q e ^ n := by
  have h := associatedPrimes.eq_singleton_of_isPrimary (isPrimary_I (k := k) hr he hq)
  rw [radical_I hr he hq] at h
  have h1 : ((I k r q e) ^ n).map (algebraMap (Sr k r) (Localization.AtPrime (P k r))) =
      (J k r q e ^ n).map (algebraMap (Sr k r) (Localization.AtPrime (P k r))) := by
    rw [Ideal.map_pow, Ideal.map_pow]
    congr 1
    exact IsLocalization.map_under (P k r).primeCompl _ _
  have h2 : g ∈ symbolicPower (I k r q e) n ↔
      g ∈ (((I k r q e) ^ n).map (algebraMap (Sr k r) (Localization.AtPrime (P k r)))).comap
        (algebraMap (Sr k r) (Localization.AtPrime (P k r))) := by
    rw [symbolicPower]
    simp only [Ideal.mem_iInf]
    constructor
    · intro H; exact H (P k r) (h ▸ rfl)
    · intro H Q hQ
      have : Q = P k r := by rw [h] at hQ; exact hQ
      subst this
      exact H
  rw [h2, h1, Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (P k r).primeCompl]
  rfl

theorem isGraded_J {q e : ℕ} (hre : 1 ≤ r * e) : IsGraded (J k r q e) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ (rfl | ⟨j, rfl⟩)
  · refine ⟨r * e, ?_⟩
    refine IsHomogeneous.add ?_ ?_
    · have := (isHomogeneous_X k (0 : Fin (r + 2))).mul
        ((isHomogeneous_X k (Fin.last (r + 1))).pow (r * e - 1))
      rwa [one_mul, Nat.add_sub_cancel' hre] at this
    · have := IsHomogeneous.prod Finset.univ (fun j => vy k r j ^ e) (fun _ => 1 * e)
        fun j _ => (isHomogeneous_X k _).pow e
      simpa using this
  · exact ⟨1 * (e * q), (isHomogeneous_X k _).pow _⟩

end SYMB47
