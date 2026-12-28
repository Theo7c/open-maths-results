import SYMB47A.Symb

/-! Associated primes of a graded ideal lie in the irrelevant ideal, and when the irrelevant ideal is itself associated
the forms of `I^(n)` are those of `I^n`. -/

open MvPolynomial

namespace SYMB47A

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ k : Type*} [Field k]

/-- The irrelevant ideal `(x_0, ..., x_N)`: polynomials without constant term. -/
noncomputable def irr (σ k : Type*) [Field k] : Ideal (MvPolynomial σ k) :=
  RingHom.ker (constantCoeff : MvPolynomial σ k →+* k)

theorem mem_irr {f : MvPolynomial σ k} : f ∈ irr σ k ↔ constantCoeff f = 0 := RingHom.mem_ker

instance irr_isMaximal : (irr σ k).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun r => ⟨C r, constantCoeff_C _ r⟩

theorem hc_mul (f b : MvPolynomial σ k) {j : ℕ} (hb : b.IsHomogeneous j) (e : ℕ) :
    homogeneousComponent e (f * b) = if j ≤ e then homogeneousComponent (e - j) f * b else 0 := by
  have h := DirectSum.coe_decompose_mul_of_right_mem (homogeneousSubmodule σ k) (a := f) (b := b) (i := j) e
    ((mem_homogeneousSubmodule j b).2 hb)
  have h1 : ∀ (g : MvPolynomial σ k) (i : ℕ),
      (DirectSum.decompose (homogeneousSubmodule σ k) g i : MvPolynomial σ k) = homogeneousComponent i g :=
    fun g i => decomposition.decompose'_apply g i
  rwa [h1, h1] at h

/-- If the components of `x` below degree `e` are in `I`, then the component of `f x` in degree `e` is, modulo `I`,
the constant term of `f` times that of `x`. -/
theorem hc_mul_mem {I : Ideal (MvPolynomial σ k)} (f x : MvPolynomial σ k) (e : ℕ)
    (h : ∀ j < e, homogeneousComponent j x ∈ I) :
    homogeneousComponent e (f * x) - C (constantCoeff f) * homogeneousComponent e x ∈ I := by
  have h1 : homogeneousComponent e (f * x) =
      ∑ j ∈ Finset.range (x.totalDegree + e + 1), homogeneousComponent e (f * homogeneousComponent j x) := by
    rw [← map_sum, ← Finset.mul_sum]
    congr 2
    conv_lhs => rw [← sum_homogeneousComponent x]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    exact homogeneousComponent_eq_zero _ _ (by simpa using hj)
  rw [h1, ← Finset.sum_erase_add _ _ (Finset.mem_range.2 (show e < x.totalDegree + e + 1 by omega)),
    hc_mul f _ (homogeneousComponent_isHomogeneous e x), ite_eq_left le_rfl, Nat.sub_self, homogeneousComponent_zero]
  rw [show constantCoeff f = f.coeff 0 from rfl, add_sub_cancel_right]
  refine Ideal.sum_mem _ fun j hj => ?_
  rw [hc_mul f _ (homogeneousComponent_isHomogeneous j x)]
  split_ifs with hje
  · exact Ideal.mul_mem_left _ _ (h j (lt_of_le_of_ne hje (Finset.ne_of_mem_erase hj)))
  · exact Ideal.zero_mem _

theorem ass_le_irr [Finite σ] {I : Ideal (MvPolynomial σ k)} (hI : IsGraded I) {P : Ideal (MvPolynomial σ k)}
    (hP : P ∈ associatedPrimes (MvPolynomial σ k) (MvPolynomial σ k ⧸ I)) : P ≤ irr σ k := by
  obtain ⟨hprime, x, hx⟩ := isAssociatedPrime_iff.1 hP
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmem : ∀ f, f ∈ P ↔ f * x ∈ I := by
    intro f
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    rfl
  intro f hf
  rw [mem_irr]
  by_contra hc
  have hfx := (hmem f).1 hf
  have h1 : ∀ e, homogeneousComponent e x ∈ I := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      have h2 := Ideal.sub_mem _ ((mem_iff_homogeneousComponent_mem hI _).1 hfx e) (hc_mul_mem f x e ih)
      rw [sub_sub_cancel] at h2
      exact (Ideal.unit_mul_mem_iff_mem _ ((isUnit_iff_ne_zero.2 hc).map C)).1 h2
  have h3 : x ∈ I := (mem_iff_homogeneousComponent_mem hI x).2 h1
  exact hprime.ne_top ((Ideal.eq_top_iff_one P).2 ((hmem 1).2 (by rwa [one_mul])))

theorem pow_graded {I : Ideal (MvPolynomial σ k)} (hI : IsGraded I) (n : ℕ) : IsGraded (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Ideal.IsHomogeneous.top _
  | succ n ih => rw [pow_succ]; exact Ideal.IsHomogeneous.mul ih hI

theorem mem_pow_of_irr {I : Ideal (MvPolynomial σ k)} (hI : IsGraded I)
    (hP : irr σ k ∈ associatedPrimes (MvPolynomial σ k) (MvPolynomial σ k ⧸ I)) {n d : ℕ}
    {F : MvPolynomial σ k} (hF : F ∈ symbolicPower I n) (hd : F.IsHomogeneous d) : F ∈ I ^ n := by
  obtain ⟨s, hs, hsF⟩ := mem_symbolicPower.1 hF _ hP
  rw [mem_irr] at hs
  have h1 := (mem_iff_homogeneousComponent_mem (pow_graded hI n) _).1 hsF d
  rw [hc_mul s F hd, ite_eq_left le_rfl, Nat.sub_self, homogeneousComponent_zero] at h1
  exact (Ideal.unit_mul_mem_iff_mem _ ((isUnit_iff_ne_zero.2 hs).map C)).1 h1

/-- Elements of `I^n` have no components below `n α(I)`. -/
theorem hc_eq_zero {I : Ideal (MvPolynomial σ k)} (hI : IsGraded I) (n : ℕ) : ∀ F ∈ I ^ n, ∀ e < n * alpha I,
    homogeneousComponent e F = 0 := by
  have h0 : ∀ F ∈ I, ∀ e < alpha I, homogeneousComponent e F = 0 := by
    intro F hF e he
    by_contra hc
    exact absurd (alpha_le ((mem_iff_homogeneousComponent_mem hI F).1 hF e) hc
      (homogeneousComponent_isHomogeneous e F)) (not_le.2 he)
  induction n with
  | zero => intro F _ e he; simp at he
  | succ n ih =>
    intro F hF
    rw [pow_succ] at hF
    refine Submodule.mul_induction_on hF (fun a ha b hb e he => ?_) fun a b ha hb e he => ?_
    · rw [← sum_homogeneousComponent b, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hc_mul a _ (homogeneousComponent_isHomogeneous j b)]
      split_ifs with hj
      · by_cases hj2 : j < alpha I
        · rw [h0 b hb j hj2, mul_zero]
        · rw [ih a ha (e - j) (by rw [Nat.succ_mul] at he; omega), zero_mul]
      · rfl
    · rw [map_add, ha e he, hb e he, add_zero]

/-- The case where the irrelevant ideal is associated: `α(I^(n-1)) < α(I^(n))`. -/
theorem lt_of_irr [Finite σ] {I : Ideal (MvPolynomial σ k)} (hI : IsGraded I) (h : I ≠ ⊥) (h' : I ≠ ⊤)
    (hP : irr σ k ∈ associatedPrimes (MvPolynomial σ k) (MvPolynomial σ k ⧸ I)) {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ n - 1) : alpha (symbolicPower I m) < alpha (symbolicPower I n) := by
  obtain ⟨F, hF, hF0, hFd⟩ := alpha_spec hI h n
  have h1 : n * alpha I ≤ alpha (symbolicPower I n) := by
    by_contra hc
    have h2 := hc_eq_zero hI n F (mem_pow_of_irr hI hP hF hFd) _ (not_le.1 hc)
    rw [homogeneousComponent_eq_self hFd] at h2
    exact hF0 h2
  -- a form of least degree in `I`
  obtain ⟨F₀, hF₀, h0, d₀, hd₀⟩ := exists_form hI h
  obtain ⟨G, hG, hG0, hGd⟩ := Nat.sInf_mem (s := {d | ∃ F ∈ I, F ≠ 0 ∧ F.IsHomogeneous d}) ⟨d₀, F₀, hF₀, h0, hd₀⟩
  change G.IsHomogeneous (alpha I) at hGd
  have hpos : 0 < alpha I := by
    refine degree_pos h' one_pos (F := G) (pow_le_symbolicPower I 1 (by rwa [pow_one])) hG0 hGd
  have h3 : alpha (symbolicPower I m) ≤ alpha I * m :=
    alpha_le (pow_le_symbolicPower I m (Ideal.pow_mem_pow hG m)) (pow_ne_zero m hG0) (hGd.pow m)
  have h4 : alpha I * m < n * alpha I := by
    rw [mul_comm n]; exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  omega

end SYMB47A

#print axioms SYMB47A.ass_le_irr
#print axioms SYMB47A.lt_of_irr
