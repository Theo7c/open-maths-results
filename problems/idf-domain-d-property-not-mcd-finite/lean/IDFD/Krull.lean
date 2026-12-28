import IDFD.Defs

/-! In `κ[u₁,u₂,u₃]`, two polynomials vanishing at the origin do not cut out the origin alone. -/

namespace IDFD
open MvPolynomial

lemma exists_sum_of_constantCoeff {A : Type*} [CommRing A] (f : MvPolynomial (Fin 3) A)
    (h : constantCoeff f = 0) : ∃ e : Fin 3 → MvPolynomial (Fin 3) A, f = ∑ i, e i * X i := by
  have : f ∈ Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) A)) := by
    rw [← Set.image_univ, mem_ideal_span_X_image]
    intro m hm
    by_contra hc
    push Not at hc
    have : m = 0 := by ext i; exact hc i (Set.mem_univ i)
    rw [this, mem_support_iff] at hm
    exact hm h
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 this
  exact ⟨c, hc.symm⟩

variable {κ : Type*} [Field κ]

noncomputable def kil (κ : Type*) [Field κ] (j : ℕ) :
    MvPolynomial (Fin 3) κ →ₐ[κ] MvPolynomial (Fin 3) κ :=
  aeval fun i => if (i : ℕ) < j then 0 else X i

lemma kil_lt (j : Fin 3) : RingHom.ker (kil κ j) < RingHom.ker (kil κ (j + 1)) := by
  have hc : (kil κ (j + 1)).comp (kil κ j) = kil κ (j + 1) := by
    ext1 i
    simp only [kil, AlgHom.comp_apply, aeval_X]
    split_ifs with h1 h2 h2
    · simp
    · omega
    · rw [aeval_X, if_pos h2]
    · rw [aeval_X, if_neg h2]
  refine lt_of_le_of_ne (fun f hf => ?_) fun h => ?_
  · rw [RingHom.mem_ker] at hf ⊢
    rw [← hc, AlgHom.comp_apply, hf, map_zero]
  · have : (X j : MvPolynomial (Fin 3) κ) ∈ RingHom.ker (kil κ j) := by
      rw [h, RingHom.mem_ker]; simp [kil]
    rw [RingHom.mem_ker] at this
    simp [kil] at this

lemma three_le_height : 3 ≤ (RingHom.ker (kil κ 3)).height := by
  have p : ∀ j, (RingHom.ker (kil κ j)).IsPrime := fun j => RingHom.ker_isPrime _
  have h0 := Ideal.height_add_one_le_of_lt_of_isPrime (kil_lt (κ := κ) 0)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (kil_lt (κ := κ) 1)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (kil_lt (κ := κ) 2)
  norm_num at h0 h1 h2
  calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
    _ ≤ (RingHom.ker (kil κ 0)).height + 1 + 1 + 1 := by gcongr; exact zero_le
    _ ≤ (RingHom.ker (kil κ 1)).height + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker (kil κ 2)).height + 1 := by gcongr
    _ ≤ _ := h2

lemma mem_ker_kil {f : MvPolynomial (Fin 3) κ} :
    f ∈ RingHom.ker (kil κ 3) ↔ constantCoeff f = 0 := by
  have : kil κ 3 = (Algebra.ofId κ (MvPolynomial (Fin 3) κ)).comp
      (aeval (fun _ => (0 : κ))) := by
    ext1 i
    simp [kil]
  rw [RingHom.mem_ker, this, AlgHom.comp_apply, Algebra.ofId_apply]
  have h2 : aeval (fun _ => (0 : κ)) f = constantCoeff f := by
    simp
  rw [h2]
  exact map_eq_zero_iff _ (algebraMap κ (MvPolynomial (Fin 3) κ)).injective

theorem krull_three (a b : MvPolynomial (Fin 3) κ) (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0)
    (h : ∀ i, ∃ (k : ℕ) (τ f g : MvPolynomial (Fin 3) κ), constantCoeff τ ≠ 0 ∧
      X i ^ k * τ = f * a + g * b) : False := by
  have hp : (RingHom.ker (kil κ 3)).IsPrime := RingHom.ker_isPrime _
  have hmin : RingHom.ker (kil κ 3) ∈ (Ideal.span {a, b}).minimalPrimes := by
    refine ⟨⟨hp, ?_⟩, ?_⟩
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact mem_ker_kil.2 ha
      · exact mem_ker_kil.2 hb
    · rintro q ⟨hq, hle⟩ hq3 f hf
      obtain ⟨e, rfl⟩ := exists_sum_of_constantCoeff f (mem_ker_kil.1 hf)
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
      obtain ⟨k, τ, f, g, ht, hk⟩ := h i
      have : X i ^ k * τ ∈ q := by
        rw [hk]
        exact add_mem (Ideal.mul_mem_left _ _ (hle (Ideal.subset_span (by simp))))
          (Ideal.mul_mem_left _ _ (hle (Ideal.subset_span (by simp))))
      rcases hq.mem_or_mem this with h1 | h1
      · exact hq.mem_of_pow_mem _ h1
      · exact absurd (mem_ker_kil.1 (hq3 h1)) ht
  have h1 := Ideal.height_le_encard_of_mem_minimalPrimes_span hmin
  have h2 := (three_le_height (κ := κ)).trans (h1.trans ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton])))
  norm_num at h2

end IDFD
