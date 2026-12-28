import SYMB47A.Defs

/-! `I^(n)` in elementary terms, forms in `I^(n)`, and the reduction of the question to one descent step. -/

open MvPolynomial

namespace SYMB47A

attribute [local instance] MvPolynomial.gradedAlgebra

theorem mem_symbolicPower {S : Type*} [CommRing S] {I : Ideal S} {n : ℕ} {g : S} :
    g ∈ symbolicPower I n ↔ ∀ P ∈ associatedPrimes S (S ⧸ I), ∃ s ∉ P, s * g ∈ I ^ n := by
  rw [symbolicPower]
  simp only [Ideal.mem_iInf]
  refine forall₂_congr fun P hP => ?_
  have : P.IsPrime := hP.isPrime
  rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl]
  rfl

theorem pow_le_symbolicPower {S : Type*} [CommRing S] (I : Ideal S) (n : ℕ) : I ^ n ≤ symbolicPower I n :=
  fun g hg => mem_symbolicPower.2 fun P hP =>
    ⟨1, fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one P).2 h), by rwa [one_mul]⟩

variable {σ k : Type*} [Field k]

theorem alpha_le {I : Ideal (MvPolynomial σ k)} {F : MvPolynomial σ k} {d : ℕ} (hF : F ∈ I) (h0 : F ≠ 0)
    (hd : F.IsHomogeneous d) : alpha I ≤ d := Nat.sInf_le ⟨F, hF, h0, hd⟩

/-- A nonzero graded ideal contains a nonzero form. -/
theorem exists_form {I : Ideal (MvPolynomial σ k)} (hI : IsGraded I) (h : I ≠ ⊥) :
    ∃ F ∈ I, F ≠ 0 ∧ ∃ d, F.IsHomogeneous d := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  by_contra hc
  push Not at hc
  apply hx0
  apply (DirectSum.decompose (homogeneousSubmodule σ k)).injective
  rw [DirectSum.decompose_zero]
  refine DFinsupp.ext fun d => Subtype.ext ?_
  by_contra h1
  exact hc _ (hI d hx) h1 d ((mem_homogeneousSubmodule d _).1 (DirectSum.decompose _ x d).2)

/-- `α(I^(n))` is reached by a form. -/
theorem alpha_spec {I : Ideal (MvPolynomial σ k)} (hI : IsGraded I) (h : I ≠ ⊥) (n : ℕ) :
    ∃ F ∈ symbolicPower I n, F ≠ 0 ∧ F.IsHomogeneous (alpha (symbolicPower I n)) := by
  obtain ⟨F, hF, h0, d, hd⟩ := exists_form hI h
  exact Nat.sInf_mem (s := {d | ∃ F ∈ symbolicPower I n, F ≠ 0 ∧ F.IsHomogeneous d})
    ⟨d * n, F ^ n, pow_le_symbolicPower I n (Ideal.pow_mem_pow hF n), pow_ne_zero n h0, hd.pow n⟩

/-- For `n ≥ 1` the ideal `I^(n)` contains no nonzero constant. -/
theorem degree_pos [Finite σ] {I : Ideal (MvPolynomial σ k)} (h : I ≠ ⊤) {n : ℕ} (hn : 0 < n)
    {F : MvPolynomial σ k} (hF : F ∈ symbolicPower I n) (h0 : F ≠ 0) {d : ℕ} (hd : F.IsHomogeneous d) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  swap
  · exact hpos
  exfalso
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hd
  have : Nontrivial (MvPolynomial σ k ⧸ I) := Ideal.Quotient.nontrivial_iff.2 h
  obtain ⟨P, hP⟩ := associatedPrimes.nonempty (MvPolynomial σ k) (MvPolynomial σ k ⧸ I)
  obtain ⟨s, hs, hsF⟩ := mem_symbolicPower.1 hF P hP
  have hIP : I ≤ P := by
    have := IsAssociatedPrime.annihilator_le hP
    rwa [Submodule.annihilator_top, Ideal.annihilator_quotient] at this
  rcases hP.isPrime.mem_or_mem (hIP (Ideal.pow_le_self hn.ne' hsF)) with h1 | h1
  · exact hs h1
  · rw [hd] at h1 h0
    have hc : F.coeff 0 ≠ 0 := fun hc => h0 (by rw [hc, C_0])
    exact hP.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 ((isUnit_iff_ne_zero.2 hc).map C))

/-- The question for `I` follows once each form of degree `d ≥ 1` in `I^(n)` gives one of degree `d-1` in `I^(n-A)`. -/
theorem alpha_lt [Finite σ] {I : Ideal (MvPolynomial σ k)} (hI : IsGraded I) (h : I ≠ ⊥) (h' : I ≠ ⊤) {n A : ℕ}
    (hn : 0 < n)
    (H : ∀ (F : MvPolynomial σ k) (d : ℕ), F ∈ symbolicPower I n → F ≠ 0 → F.IsHomogeneous d → 0 < d →
      ∃ L ∈ symbolicPower I (n - A), L ≠ 0 ∧ L.IsHomogeneous (d - 1)) :
    alpha (symbolicPower I (n - A)) < alpha (symbolicPower I n) := by
  obtain ⟨F, hF, h0, hd⟩ := alpha_spec hI h n
  have hpos := degree_pos h' hn hF h0 hd
  obtain ⟨L, hL, hL0, hLd⟩ := H F _ hF h0 hd hpos
  have := alpha_le hL hL0 hLd
  omega

end SYMB47A
