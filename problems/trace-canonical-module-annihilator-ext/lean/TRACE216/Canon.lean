import TRACE216.Dual

/-! `Om D R` is canonical, `dim R = 1` and `R` is Cohen-Macaulay, for `D` a discrete valuation ring
and `R` finite free over `D` with an augmentation `ε : R → D` whose kernel is nilpotent mod `t`. -/

open CategoryTheory Abelian IsLocalRing

set_option linter.unusedSectionVars false

namespace TRACE216

section
variable {D R : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [CommRing R]
  [Algebra D R] [Module.Finite D R] [Module.IsTorsionFree D R] (ε : R →ₐ[D] D) {t : D}
  (ht : Irreducible t)
include ht

lemma mem_mD (d : D) : d ∈ maximalIdeal D ↔ t ∣ d := by
  rw [ht.maximalIdeal_eq, Ideal.mem_span_singleton]

lemma eps_surj : Function.Surjective ε := fun d => ⟨algebraMap D R d, by simp⟩

lemma isLocal_of_aug (hnil : ∀ r, ε r = 0 → ∃ (n : ℕ) (q : R), r ^ n = algebraMap D R t * q) :
    IsLocalRing R := by
  have hs : Function.Surjective (ε : R →+* D) := eps_surj ε ht
  have hmax : ((maximalIdeal D).comap (ε : R →+* D)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hs
  refine .of_unique_max_ideal ⟨_, hmax, fun I hI => ?_⟩
  have h1 : (I.under D).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal I
  have h2 := eq_maximalIdeal h1
  have h3 : ∀ d ∈ maximalIdeal D, algebraMap D R d ∈ I := fun d hd => by
    rw [← h2] at hd; exact hd
  refine (hmax.eq_of_le hI.ne_top fun r hr => ?_).symm
  have h4 : r - algebraMap D R (ε r) ∈ I := by
    obtain ⟨n, q, hq⟩ := hnil (r - algebraMap D R (ε r)) (by simp)
    refine hI.isPrime.mem_of_pow_mem n ?_
    rw [hq]
    exact I.mul_mem_right _ (h3 _ ((mem_mD ht t).2 dvd_rfl))
  have := I.add_mem h4 (h3 _ hr)
  simpa using this

variable [IsLocalRing R]

lemma mem_mR (r : R) : r ∈ maximalIdeal R ↔ t ∣ ε r := by
  have hs : Function.Surjective (ε : R →+* D) := eps_surj ε ht
  have hmax : ((maximalIdeal D).comap (ε : R →+* D)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hs
  rw [← eq_maximalIdeal hmax, ← mem_mD ht]; rfl

include ε in
omit [IsLocalRing R] in
lemma dim_one : ringKrullDim R = 1 := by
  have h1 := IsDiscreteValuationRing.ringKrullDim_eq_one D
  refine le_antisymm ?_ ?_
  · rw [← h1]
    refine Order.krullDim_le_of_strictMono
      (fun p : PrimeSpectrum R => (⟨p.asIdeal.under D, inferInstance⟩ : PrimeSpectrum D)) ?_
    intro p q h
    exact Ideal.IsIntegral.under_lt_under (R := D) h
  · rw [← h1]
    exact ringKrullDim_le_of_surjective (ε : R →+* D) (eps_surj ε ht)

omit [IsDiscreteValuationRing D] [Module.Finite D R] [IsLocalRing R] in
lemma t_reg {x y : R} (h : algebraMap D R t * x = algebraMap D R t * y) : x = y := by
  rw [← Algebra.smul_def, ← Algebra.smul_def] at h
  exact smul_right_injective R ht.ne_zero h

include ε in
lemma isCM_aug : IsCM R := by
  have ht' : algebraMap D R t ∈ maximalIdeal R := (mem_mR ε ht _).2 (by simp)
  refine ⟨[algebraMap D R t], by simpa using ht', ⟨?_, ?_⟩, ?_⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact fun x y h => t_reg ht h
  · intro h
    have : (1 : R) ∈ (Ideal.ofList [algebraMap D R t] • ⊤ : Submodule R R) := by
      rw [← h]; trivial
    rw [Ideal.ofList_singleton, smul_eq_mul, Ideal.mul_top] at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2
      ((Ideal.span_singleton_le_iff_mem _).2 ht' this))
  · rw [dim_one ε ht]; rfl

/-- `t` as an element of the maximal ideal -/
def tm : maximalIdeal R := ⟨algebraMap D R t, (mem_mR ε ht _).2 (by simp)⟩

lemma tm_smul (m : maximalIdeal R) : (m : R) • tm ε ht = t • m :=
  Subtype.ext (by simp [tm, Algebra.smul_def, mul_comm])

/-- evaluation at `t`, modulo the maximal ideal -/
noncomputable def phi : (maximalIdeal R →ₗ[R] Om D R) →ₗ[R] ResidueField R where
  toFun f := residue R (algebraMap D R (f (tm ε ht) 1))
  map_add' a b := by simp
  map_smul' r f := by
    have hm : r - algebraMap D R (ε r) ∈ maximalIdeal R := (mem_mR ε ht _).2 (by simp)
    have h1 : f (tm ε ht) r = ε r * f (tm ε ht) 1 + t * f ⟨_, hm⟩ 1 := by
      have h2 : f (tm ε ht) (r - algebraMap D R (ε r)) = t * f ⟨_, hm⟩ 1 := by
        have h3 := congrArg f (tm_smul ε ht ⟨_, hm⟩)
        rw [map_smul, ← algebraMap_smul R t (⟨_, hm⟩ : maximalIdeal R), map_smul] at h3
        have h4 := DFunLike.congr_fun h3 1
        rw [Om.smul_apply, Om.smul_apply, mul_one, ← Algebra.smul_def, map_smul] at h4
        exact h4
      have h5 : f (tm ε ht) (algebraMap D R (ε r)) = ε r * f (tm ε ht) 1 := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul]; rfl
      rw [← h2, ← h5, ← map_add]; congr 1; ring
    have h6 : residue R r = residue R (algebraMap D R (ε r)) := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact hm
    have h7 : residue R (algebraMap D R t) = 0 := (residue_eq_zero_iff _).2 (tm ε ht).2
    simp only [LinearMap.smul_apply, Om.smul_apply, mul_one, RingHom.id_apply]
    rw [h1, Algebra.smul_def, ResidueField.algebraMap_eq, h6]
    simp [h7]

lemma phi_eq_zero (f : maximalIdeal R →ₗ[R] Om D R) :
    phi ε ht f = 0 ↔ t ∣ f (tm ε ht) 1 := by
  change residue R _ = 0 ↔ _
  rw [residue_eq_zero_iff, mem_mR ε ht]; simp

lemma phi_surj : Function.Surjective (phi (R := R) ε ht) := by
  have h : ∀ m : maximalIdeal R, ∃ c, ε m = t * c := fun m => (mem_mR ε ht _).1 m.2
  choose c hc using h
  let f0 : maximalIdeal R →ₗ[D] D :=
    { toFun := c
      map_add' := fun a b => mul_left_cancel₀ ht.ne_zero (by rw [← hc, mul_add, ← hc, ← hc]; simp)
      map_smul' := fun d a => mul_left_cancel₀ ht.ne_zero (by
        rw [← hc]; simp only [RingHom.id_apply, smul_eq_mul]; rw [mul_left_comm, ← hc]; simp) }
  have h1 : phi ε ht (toOm f0) ≠ 0 := by
    rw [Ne, phi_eq_zero, toOm_apply, one_smul]
    have : f0 (tm ε ht) = 1 := mul_left_cancel₀ ht.ne_zero (by
      rw [show f0 (tm ε ht) = c (tm ε ht) from rfl, ← hc]; simp [tm])
    rw [this]
    exact fun h => ht.not_isUnit (isUnit_of_dvd_one h)
  intro k
  obtain ⟨r, hr⟩ := residue_surjective (k / phi ε ht (toOm f0))
  refine ⟨r • toOm f0, ?_⟩
  rw [map_smul, Algebra.smul_def, ResidueField.algebraMap_eq, hr, div_mul_cancel₀ _ h1]

lemma phi_ker (f : maximalIdeal R →ₗ[R] Om D R) :
    phi ε ht f = 0 ↔ ∃ H : R →ₗ[R] Om D R, H ∘ₗ (maximalIdeal R).subtype = f := by
  constructor
  · intro h
    have h1 : ∀ r : R, ∃ c, f (tm ε ht) r = t * c := fun r => by
      have := (phi_eq_zero ε ht (r • f)).1 (by rw [map_smul, h, smul_zero])
      obtain ⟨c, hc⟩ := this
      exact ⟨c, by simpa using hc⟩
    choose c hc using h1
    let f0 : R →ₗ[D] D :=
      { toFun := c
        map_add' := fun a b => mul_left_cancel₀ ht.ne_zero (by
          rw [← hc, mul_add, ← hc, ← hc]; simp)
        map_smul' := fun d a => mul_left_cancel₀ ht.ne_zero (by
          rw [← hc]; simp only [RingHom.id_apply, smul_eq_mul]; rw [mul_left_comm, ← hc]; simp) }
    refine ⟨toOm f0, om_ext (LinearMap.ext fun m => mul_left_cancel₀ ht.ne_zero ?_)⟩
    have h2 : f (tm ε ht) m = t * f m 1 := by
      have h3 := congrArg f (tm_smul ε ht m)
      rw [map_smul, ← algebraMap_smul R t m, map_smul] at h3
      have h4 := DFunLike.congr_fun h3 1
      rw [Om.smul_apply, Om.smul_apply, mul_one, ← Algebra.smul_def, map_smul] at h4
      exact h4
    rw [ofOm_apply, ofOm_apply, ← h2, hc]
    simp [f0]
  · rintro ⟨H, rfl⟩
    rw [phi_eq_zero]
    refine ⟨H 1 1, ?_⟩
    have : H (algebraMap D R t) = algebraMap D R t • H 1 := by rw [← map_smul]; simp
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, tm]
    rw [this, Om.smul_apply, ← Algebra.smul_def, map_smul]; rfl

end
end TRACE216
