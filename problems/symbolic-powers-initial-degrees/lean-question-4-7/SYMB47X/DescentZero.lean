import SYMB47X.Symb

/-! The descent step in characteristic 0: a derivation maps `I^(n)` into `I^(n-1)`. -/

open MvPolynomial

namespace SYMB47X

variable {σ k : Type*} [Field k]

theorem derivation_pow_mem {S : Type*} [CommRing S] (D : Derivation ℤ S S) (I : Ideal S) (n : ℕ) :
    ∀ x ∈ I ^ (n + 1), D x ∈ I ^ n := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ, mul_comm b]
      exact Ideal.mul_mem_mul (ih a ha) hb
    · rw [map_add]; exact Ideal.add_mem _ ha hb

theorem derivation_symbolicPower {S : Type*} [CommRing S] (D : Derivation ℤ S S) {I : Ideal S} {n : ℕ} {F : S}
    (hF : F ∈ symbolicPower I n) : D F ∈ symbolicPower I (n - 1) := by
  rcases n with _ | n
  · exact pow_le_symbolicPower I 0 (by simp)
  rw [mem_symbolicPower] at hF ⊢
  intro P hP
  obtain ⟨s, hs, hsF⟩ := hF P hP
  have := hP.isPrime
  refine ⟨s * s, fun h => hs ((this.mem_or_mem h).elim id id), ?_⟩
  have h1 := derivation_pow_mem D I n _ hsF
  have h2 : s * s * D F = s * D (s * F) - D s * (s * F) := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [h2, Nat.add_sub_cancel]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h1)
    (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.le_succ n) hsF))

theorem descent_zero [Fintype σ] [CharZero k] {I : Ideal (MvPolynomial σ k)} {n : ℕ} (F : MvPolynomial σ k) (d : ℕ)
    (hF : F ∈ symbolicPower I n) (h0 : F ≠ 0) (hd : F.IsHomogeneous d) (hpos : 0 < d) :
    ∃ L ∈ symbolicPower I (n - 1), L ≠ 0 ∧ L.IsHomogeneous (d - 1) := by
  have h1 : ∃ i, pderiv i F ≠ 0 := by
    by_contra hc
    push Not at hc
    have h2 := hd.sum_X_mul_pderiv
    simp only [hc, mul_zero, Finset.sum_const_zero] at h2
    exact (smul_ne_zero hpos.ne' h0) h2.symm
  obtain ⟨i, hi⟩ := h1
  exact ⟨pderiv i F, derivation_symbolicPower ((pderiv i).restrictScalars ℤ) hF, hi, hd.pderiv⟩

end SYMB47X
