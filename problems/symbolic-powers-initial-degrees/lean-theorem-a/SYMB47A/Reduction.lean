import SYMB47A.Relation

/-! A primary ideal of a Noetherian local ring with infinite residue field, whose maximal ideal has `D` generators,
has a reduction with `D` generators. -/

namespace SYMB47A

variable {R : Type*} [CommRing R]

/-- `K' K^(n-1)`, and `0` for `n = 0`. -/
def redIdeal (K' K : Ideal R) : ℕ → Ideal R
  | 0 => ⊥
  | n + 1 => K' * K ^ n

theorem redIdeal_mul (K' K : Ideal R) (n m : ℕ) : redIdeal K' K n * K ^ m ≤ redIdeal K' K (n + m) := by
  cases n with
  | zero => simp [redIdeal]
  | succ n =>
    rw [show n + 1 + m = (n + m) + 1 by ring, redIdeal, redIdeal, mul_assoc, ← pow_add]

theorem pow_sub_pow_mem {K' K : Ideal R} {a b : R} (ha : a ∈ K) (hb : b ∈ K) (hab : a - b ∈ K') (m : ℕ) :
    a ^ m - b ^ m ∈ redIdeal K' K m := by
  induction m with
  | zero => simp [redIdeal]
  | succ m ih =>
    have h : a ^ (m + 1) - b ^ (m + 1) = (a ^ m - b ^ m) * a ^ 1 + (a - b) * b ^ m := by ring
    rw [h]
    refine Ideal.add_mem _ (redIdeal_mul K' K m 1 (Ideal.mul_mem_mul ih (Ideal.pow_mem_pow ha 1))) ?_
    exact Ideal.mul_mem_mul hab (Ideal.pow_mem_pow hb m)

theorem prod_sub_prod_mem {ι : Type*} {K' K : Ideal R} {a b : ι → R} (ha : ∀ i, a i ∈ K) (hb : ∀ i, b i ∈ K)
    (hab : ∀ i, a i - b i ∈ K') (e : ι → ℕ) (s : Finset ι) :
    ∏ i ∈ s, a i ^ e i - ∏ i ∈ s, b i ^ e i ∈ redIdeal K' K (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [redIdeal]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h : a j ^ e j * ∏ i ∈ s, a i ^ e i - b j ^ e j * ∏ i ∈ s, b i ^ e i =
        (a j ^ e j - b j ^ e j) * ∏ i ∈ s, a i ^ e i + (∏ i ∈ s, a i ^ e i - ∏ i ∈ s, b i ^ e i) * b j ^ e j := by
      ring
    have hA : ∏ i ∈ s, a i ^ e i ∈ K ^ ∑ i ∈ s, e i := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (ha i) _
    rw [h]
    refine Ideal.add_mem _ (redIdeal_mul K' K _ _ (Ideal.mul_mem_mul (pow_sub_pow_mem (ha j) (hb j) (hab j) _) hA)) ?_
    rw [add_comm (e j)]
    exact redIdeal_mul K' K _ _ (Ideal.mul_mem_mul ih (Ideal.pow_mem_pow (hb j) _))

variable [IsLocalRing R]
open IsLocalRing

/-- A nonzero form over an infinite residue field takes a unit value at a point with one coordinate `1`. -/
theorem exists_point [Infinite (ResidueField R)] {ν n : ℕ} (hn : n ≠ 0)
    (x : (Finset.piAntidiag (Finset.univ : Finset (Fin ν)) n) → R) (hx : ∃ b, x b ∉ maximalIdeal R) :
    ∃ (d : Fin ν → R) (j : Fin ν), d j = 1 ∧ IsUnit (∑ b, x b * ∏ i, d i ^ (b : Fin ν → ℕ) i) := by
  classical
  let Φ : MvPolynomial (Fin ν) (ResidueField R) :=
    ∑ b : (Finset.piAntidiag (Finset.univ : Finset (Fin ν)) n), MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (b : Fin ν → ℕ)) (residue R (x b))
  have hΦ : Φ ≠ 0 := by
    obtain ⟨b, hb⟩ := hx
    intro h0
    have h1 := congrArg (fun F : MvPolynomial (Fin ν) (ResidueField R) => F.coeff (Finsupp.equivFunOnFinite.symm (b : Fin ν → ℕ))) h0
    simp only [Φ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, EmbeddingLike.apply_eq_iff_eq,
      AddMonoidAlgebra.coeff_zero] at h1
    rw [Finset.sum_eq_single b (fun b' _ hb' => ite_eq_right fun h => hb' (Subtype.ext h)) (by simp)] at h1
    simp only [ite_true] at h1
    exact hb ((residue_eq_zero_iff _).1 h1)
  obtain ⟨c, hc⟩ : ∃ c, MvPolynomial.eval c Φ ≠ 0 := by
    by_contra h
    push Not at h
    exact hΦ (MvPolynomial.funext fun c => by rw [h c, map_zero])
  have hev : ∀ c, MvPolynomial.eval c Φ = ∑ b, residue R (x b) * ∏ i, c i ^ (b : Fin ν → ℕ) i := by
    intro c
    simp only [Φ, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finsupp.prod_fintype _ _ (by simp)]
    rfl
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h
    push Not at h
    apply hc
    rw [hev]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hb := (Finset.mem_piAntidiag.1 b.2).1
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hb.trans_ne hn)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h i, zero_pow hi]), mul_zero]
  choose l hl using residue_surjective (R := R)
  have hu : IsUnit (l (c j)) := by
    rw [← residue_ne_zero_iff_isUnit, hl]; exact hj
  obtain ⟨u, hu⟩ := hu
  refine ⟨fun i => l (c i) * ↑u⁻¹, j, by simp only [← hu, Units.mul_inv], ?_⟩
  have h1 : ∑ b, x b * ∏ i, (l (c i) * ↑u⁻¹) ^ (b : Fin ν → ℕ) i =
      (↑u⁻¹ : R) ^ n * ∑ b, x b * ∏ i, l (c i) ^ (b : Fin ν → ℕ) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.1 b.2).1]
    ring
  rw [h1]
  refine ((u⁻¹).isUnit.pow n).mul ?_
  rw [← residue_ne_zero_iff_isUnit, map_sum]
  convert hc using 1
  rw [hev]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, map_prod]
  simp only [map_pow, hl]

/-- Drop one generator. -/
theorem drop_generator [IsNoetherianRing R] [Infinite (ResidueField R)] {D μ c : ℕ} (z : Fin D → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (g : Fin (μ + 1) → R)
    (hg : Ideal.span (Set.range g) ≤ maximalIdeal R) (hc : maximalIdeal R ^ c ≤ Ideal.span (Set.range g))
    (hν : D < μ + 1) :
    ∃ g' : Fin μ → R, Ideal.span (Set.range g') ≤ Ideal.span (Set.range g) ∧
      ∃ e, Ideal.span (Set.range g) ^ (e + 1) ≤ Ideal.span (Set.range g') * Ideal.span (Set.range g) ^ e := by
  obtain ⟨n, x, hx, hb⟩ := exists_relation z hz g hg hc hν
  rcases n with _ | e
  · exfalso
    obtain ⟨b, hb⟩ := hb
    apply hb
    have hz0 : ∀ b' : (Finset.piAntidiag (Finset.univ : Finset (Fin (μ + 1))) 0), ∀ i,
        (b' : Fin (μ + 1) → ℕ) i = 0 := fun b' i =>
      Finset.sum_eq_zero_iff.1 (Finset.mem_piAntidiag.1 b'.2).1 i (Finset.mem_univ i)
    have hb0 : ∀ b' : (Finset.piAntidiag (Finset.univ : Finset (Fin (μ + 1))) 0), b' = b := fun b' =>
      Subtype.ext (funext fun i => (hz0 b' i).trans (hz0 b i).symm)
    rw [Finset.sum_eq_single b (fun b' _ h => absurd (hb0 b') h) (by simp)] at hx
    simpa [hz0 b] using hx
  obtain ⟨d, j, hj, hu⟩ := exists_point (Nat.succ_ne_zero e) x hb
  set K := Ideal.span (Set.range g)
  let g' : Fin μ → R := fun i => g (j.succAbove i) - d (j.succAbove i) * g j
  have hgK : ∀ i, g i ∈ K := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hK' : Ideal.span (Set.range g') ≤ K := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    exact K.sub_mem (hgK _) (K.mul_mem_left _ (hgK _))
  have hdiff : ∀ i, g i - d i * g j ∈ Ideal.span (Set.range g') := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
    · rw [hj, one_mul, sub_self]; exact Ideal.zero_mem _
    · exact Ideal.subset_span ⟨i, rfl⟩
  refine ⟨g', hK', e, ?_⟩
  have key : ∀ b : (Finset.piAntidiag (Finset.univ : Finset (Fin (μ + 1))) (e + 1)),
      ∏ i, g i ^ (b : Fin (μ + 1) → ℕ) i - (∏ i, d i ^ (b : Fin (μ + 1) → ℕ) i) * g j ^ (e + 1) ∈
        Ideal.span (Set.range g') * K ^ e := by
    intro b
    have h1 := prod_sub_prod_mem hgK (fun i => K.mul_mem_left (d i) (hgK j)) hdiff b Finset.univ
    rw [(Finset.mem_piAntidiag.1 b.2).1] at h1
    simp only [mul_pow, Finset.prod_mul_distrib] at h1
    rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.1 b.2).1] at h1
    exact h1
  have hgj : g j ^ (e + 1) ∈ Ideal.span (Set.range g') * K ^ e ⊔ maximalIdeal R * K ^ (e + 1) := by
    rw [← Ideal.unit_mul_mem_iff_mem _ hu, Finset.sum_mul]
    have h2 : ∑ b, x b * ∏ i, g i ^ (b : Fin (μ + 1) → ℕ) i -
        ∑ b, x b * (∏ i, d i ^ (b : Fin (μ + 1) → ℕ) i) * g j ^ (e + 1) ∈ Ideal.span (Set.range g') * K ^ e := by
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun b _ => ?_
      rw [mul_assoc, ← mul_sub]
      exact Ideal.mul_mem_left _ _ (key b)
    have h3 := Ideal.sub_mem _ (Ideal.mem_sup_right hx : _ ∈ Ideal.span (Set.range g') * K ^ e ⊔ _)
      (Ideal.mem_sup_left h2)
    simpa using h3
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R) (IsNoetherian.noetherian _)
    (IsLocalRing.maximalIdeal_le_jacobson _) ?_
  change K ^ (e + 1) ≤ Ideal.span (Set.range g') * K ^ e ⊔ maximalIdeal R * K ^ (e + 1)
  conv_lhs => rw [span_pow_eq]
  rw [Ideal.span_le]
  rintro _ ⟨b, rfl⟩
  have h4 := Ideal.add_mem _ (Ideal.mem_sup_left (key b) : _ ∈ _ ⊔ maximalIdeal R * K ^ (e + 1))
    (Ideal.mul_mem_left _ (∏ i, d i ^ (b : Fin (μ + 1) → ℕ) i) hgj)
  simpa using h4

/-- `J` has a reduction with `D` generators. -/
theorem exists_reduction [IsNoetherianRing R] [Infinite (ResidueField R)] {D c : ℕ} (z : Fin D → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) {J : Ideal R}
    (hJ : J ≤ maximalIdeal R) (hc : maximalIdeal R ^ c ≤ J) :
    ∃ a : Fin D → R, Ideal.span (Set.range a) ≤ J ∧ ∃ e, ∀ m, J ^ (m + e) ≤ Ideal.span (Set.range a) ^ m := by
  have main : ∀ k, ∀ g : Fin (D + k) → R, Ideal.span (Set.range g) ≤ J →
      (∃ e, ∀ m, J ^ (m + e) ≤ Ideal.span (Set.range g) ^ m) →
      ∃ a : Fin D → R, Ideal.span (Set.range a) ≤ J ∧ ∃ e, ∀ m, J ^ (m + e) ≤ Ideal.span (Set.range a) ^ m := by
    intro k
    induction k with
    | zero => intro g h1 h2; exact ⟨g, h1, h2⟩
    | succ k ih =>
      rintro g h1 ⟨e, h2⟩
      have h3 : maximalIdeal R ^ (c * (1 + e)) ≤ Ideal.span (Set.range g) := by
        have := h2 1
        rw [pow_one] at this
        rw [pow_mul]; exact (Ideal.pow_right_mono hc _).trans this
      obtain ⟨g', h4, f, h5⟩ := drop_generator (μ := D + k) z hz g (h1.trans hJ) h3 (by omega)
      refine ih g' (h4.trans h1) ⟨f + e, fun m => ?_⟩
      rw [← add_assoc]
      refine (h2 (m + f)).trans ?_
      have h6 : ∀ m, Ideal.span (Set.range g) ^ (m + f) ≤
          Ideal.span (Set.range g') ^ m * Ideal.span (Set.range g) ^ f := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          calc Ideal.span (Set.range g) ^ (m + 1 + f)
              = Ideal.span (Set.range g) ^ m * Ideal.span (Set.range g) ^ (f + 1) := by rw [← pow_add]; congr 1; ring
            _ ≤ Ideal.span (Set.range g) ^ m * (Ideal.span (Set.range g') * Ideal.span (Set.range g) ^ f) :=
              Ideal.mul_mono_right h5
            _ = Ideal.span (Set.range g') * Ideal.span (Set.range g) ^ (m + f) := by rw [pow_add]; ring
            _ ≤ _ := by rw [pow_succ', mul_assoc]; exact Ideal.mul_mono_right ihm
      exact (h6 m).trans Ideal.mul_le_left
  obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  replace hg : Ideal.span (Set.range g) = J := hg
  -- pad the generators with zeros
  let g₁ : Fin (D + k) → R := Fin.append 0 g
  have h1 : Ideal.span (Set.range g₁) = J := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [g₁]
      · simp only [g₁, Fin.append_right]; rw [← hg]; exact Ideal.subset_span ⟨i, rfl⟩
    · rw [← hg, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨Fin.natAdd D i, by simp [g₁]⟩
  exact main k g₁ h1.le ⟨0, fun m => by rw [h1, add_zero]⟩

end SYMB47A

#print axioms SYMB47A.exists_reduction
