import Mathlib

/-! Lemma 2 of the written proof: the case `dim S_P = 1`. -/

open IsLocalRing

namespace SYMB47A

theorem height_one {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] [IsDomain R] [IsDiscreteValuationRing R]
    (E : Derivation k R R) {J : Ideal R} (hJ : J ≤ maximalIdeal R) (hJ0 : J ≠ ⊥) {q n : ℕ} (hq : 0 < q) {h : R}
    (hH : h ^ q ∈ J ^ n) : h ^ (q - 1) * E h ∈ J ^ (n - 1) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨c, rfl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ0 hπ
  rcases n with _ | n
  · simp
  by_cases h0 : h = 0
  · rw [h0, map_zero, mul_zero]; exact Ideal.zero_mem _
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ
  have hc : c ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.span_singleton_one] at hJ
    exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 hJ)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul] at hH ⊢
  have h1 : c * (n + 1) ≤ m * q := by
    rw [mul_pow, ← pow_mul, (u.isUnit.pow q).dvd_mul_left] at hH
    exact (pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit).1 hH
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
    rcases m with _ | m
    · have : 0 < c * (n + 1) := by positivity
      omega
    · rfl⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h2 : (↑u * π ^ (m' + 1)) ^ q' * E (↑u * π ^ (m' + 1)) =
      π ^ ((m' + 1) * q' + m') * (↑u ^ q' * (↑u * ((m' + 1 : ℕ) * E π) + π * E ↑u)) := by
    rw [E.leibniz, E.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul]
    simp only [smul_eq_mul]
    ring
  rw [h2]
  refine Dvd.dvd.mul_right (pow_dvd_pow _ ?_) _
  have h3 : (c' + 1) * (n + 1) = (c' + 1) * n + (c' + 1) := by ring
  have h4 : (m' + 1) * (q' + 1) = (m' + 1) * q' + m' + 1 := by ring
  omega

end SYMB47A

#print axioms SYMB47A.height_one
