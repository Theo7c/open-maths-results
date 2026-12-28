import IDFD.Step
import IDFD.Unit
import IDFD.Limit
import IDFD.PolyIDF

/-! The final theorem. -/

namespace IDFD
open MvPolynomial

section
variable {L : Type} [Field L] [Algebra ℚ L] {R : Subalgebra ℚ (W L)}

lemma isUnit_sub {y : R} : IsUnit y ↔ ∃ z ∈ R, (y : W L) * z = 1 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z, z.2, by simpa using congrArg Subtype.val hz⟩
  · rintro ⟨z, hz, h⟩; exact ⟨⟨z, hz⟩, Subtype.ext h⟩

lemma Final.splitR (h : Final R) (a b : R) (hab : Ideal.span {a, b} ≠ ⊤) :
    ∃ x a' b' : R, a = x * a' ∧ b = x * b' ∧ ¬ IsUnit x ∧ ¬ IsUnit a' := by
  obtain ⟨x, hx, a', ha', b', hb', h1, h2, h3, h4⟩ := h.split a a.2 b b.2 (by
    rintro ⟨f, hf, g, hg, hfg⟩
    exact hab ((Ideal.eq_top_iff_one _).2
      (Ideal.mem_span_pair.2 ⟨⟨f, hf⟩, ⟨g, hg⟩, Subtype.ext hfg⟩)))
  exact ⟨⟨x, hx⟩, ⟨a', ha'⟩, ⟨b', hb'⟩, Subtype.ext h1, Subtype.ext h2,
    fun h => h3 (isUnit_sub.1 h), fun h => h4 (isUnit_sub.1 h)⟩

lemma Final.prop1 (h : Final R) : ComaximalOrCommonDivisor R := by
  intro a b _ _
  by_cases hab : Ideal.span {a, b} = ⊤
  · exact Or.inl hab
  · obtain ⟨x, a', b', h1, h2, h3, -⟩ := h.splitR a b hab
    exact Or.inr ⟨x, ⟨a', h1⟩, ⟨b', h2⟩, h3⟩

lemma Final.antimatter (h : Final R) : Antimatter R := by
  intro p hp
  obtain ⟨x, a', -, h1, -, h3, h4⟩ := h.splitR p p (by
    rw [Set.pair_eq_singleton, Ne, Ideal.span_singleton_eq_top]; exact hp.not_isUnit)
  exact (hp.isUnit_or_isUnit h1).elim h3 h4
end

lemma dProperty_of {R : Type*} [CommRing R] (h : ComaximalOrCommonDivisor R) : DProperty R := by
  intro a b c ha hb _ habc hco
  rcases h a b ha hb with h1 | ⟨x, h1, h2, h3⟩
  · obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 h1)
    have : c = a * (r * c) + s * (b * c) := by linear_combination (-c) * hrs
    rw [this]
    exact dvd_add (dvd_mul_right _ _) (habc.mul_left _)
  · exact absurd (hco x h1 h2) h3

lemma idf_of_antimatter {R : Type*} [CommRing R] (h : Antimatter R) : IDF R := by
  intro a _
  convert Set.finite_empty
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨p, hp, -⟩
  exact h p hp

lemma not_mcdFinite_of {R : Type*} [CommRing R] [IsDomain R] {a : Fin 3 → R} (ha : ∀ i, a i ≠ 0)
    {d : ℕ → R} (hd : ∀ n, IsMCD a (d n)) (hn : ∀ m n, m ≠ n → ¬ Associated (d m) (d n)) :
    ¬ MCDFinite R := by
  intro h
  refine Set.infinite_of_injective_forall_mem (s := mcdClasses a) (f := fun n => Associates.mk (d n)) ?_
    (fun n => ⟨d n, hd n, rfl⟩) (h 3 a (by norm_num) ha)
  intro m n hmn
  by_contra hne
  exact hn m n hne (Associates.mk_eq_mk_iff_associated.1 hmn)

lemma lu_eq {L : Type} [Field L] (t : L) (i : Fin 3) : lu t i = io (C (C t)) * lu 1 i := by
  rw [← lu_mul, mul_one]

lemma split_mul {L : Type} [Field L] {t : L} (ht : t ≠ 0) (i : Fin 3) :
    (lu 1 0 * lu 1 i : W L) = lu t⁻¹ 0 * lu t i := by
  have h2 : (io (C (C t⁻¹)) * io (C (C t)) : W L) = 1 := by
    rw [← map_mul, ← C_mul, ← C_mul, inv_mul_cancel₀ ht, C_1, C_1, map_one]
  rw [lu_eq t⁻¹, lu_eq t]
  linear_combination (-(lu 1 0 * lu 1 i)) * h2

lemma lu_one_ne {L : Type} [Field L] [Algebra ℚ L] (i : Fin 3) : (lu 1 i : W L) ≠ 0 := by
  intro h0
  rw [lu_one, ← map_zero (io (L := L))] at h0
  exact X_ne_zero i (io_injective h0)

/-- `n + θ` and `m + θ` have irrational ratio for `m ≠ n`. -/
lemma nat_eq_of_ratio {L : Type} [Field L] [Algebra ℚ L] {θ : L}
    (hθ : ∀ r : ℚ, algebraMap ℚ L r ≠ θ) {m n : ℕ} {r : ℚ}
    (hr : (n : L) + θ = algebraMap ℚ L r * (m + θ)) : m = n := by
  by_cases h1 : r = 1
  · rw [h1, map_one, one_mul] at hr
    have : CharZero L := algebraRat.charZero L
    exact (Nat.cast_injective (R := L) (add_right_cancel hr)).symm
  · exfalso
    have h2 : algebraMap ℚ L (1 - r) ≠ 0 := by
      rw [Ne, map_eq_zero]; exact fun h => h1 (by linarith)
    apply hθ ((r * m - n) / (1 - r))
    rw [map_div₀, div_eq_iff h2]
    simp only [map_sub, map_mul, map_natCast, map_one]
    linear_combination -hr

theorem Final.mcds {L : Type} [Field L] [Algebra ℚ L] {R : Subalgebra ℚ (W L)} (h : Final R)
    {θ : L} (hθ : ∀ r : ℚ, algebraMap ℚ L r ≠ θ) :
    ∃ a : Fin 3 → R, (∀ i, a i ≠ 0) ∧
      ∃ d : ℕ → R, (∀ n, IsMCD a (d n)) ∧ ∀ m n, m ≠ n → ¬ Associated (d m) (d n) := by
  have ht : ∀ n : ℕ, (n : L) + θ ≠ 0 := by
    intro n hn
    exact hθ (-n) (by rw [map_neg, map_natCast]; linear_combination -hn)
  let v : L → Fin 3 → R := fun t i => ⟨lu t i, h.u t i⟩
  refine ⟨fun i => v 1 0 * v 1 i, fun i h0 => ?_, fun n => v ((n : L) + θ)⁻¹ 0, fun n => ?_,
    fun m n hmn => ?_⟩
  · exact mul_ne_zero (lu_one_ne 0) (lu_one_ne i) (congrArg Subtype.val h0)
  · refine ⟨v ((n : L) + θ), fun i => Subtype.ext (split_mul (ht n) i), fun y hy => ?_⟩
    choose z hz using hy
    exact isUnit_sub.2 (unit_of_dvd h.u h.s h.rat y.2 (z := fun i => (z i : W L))
      (fun i => (z i).2) (ht n) fun i => (congrArg Subtype.val (hz i)).symm)
  · rintro has
    obtain ⟨w, hw⟩ := has.symm
    have h1 : lu ((n : L) + θ)⁻¹ 0 * ((w : R) : W L) = lu ((m : L) + θ)⁻¹ 0 :=
      congrArg Subtype.val hw
    obtain ⟨r, hr⟩ := ratio_rat h.rat (ht m) (ht n) (w : R).2 h1.symm
    exact hmn (nat_eq_of_ratio hθ hr)

/-- `ℚ(√2)` -/
noncomputable abbrev Q2 : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {√2}

instance : Algebra.IsAlgebraic ℚ Q2 := by
  apply IntermediateField.isAlgebraic_adjoin
  rintro x rfl
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.monic_X_pow_sub_C 2 two_ne_zero, ?_⟩
  simp

instance : Countable Q2 := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ Q2).trans (by simp)

theorem polynomialIDFImpliesMCDFinite : PolynomialIDFImpliesMCDFinite :=
  fun _ _ _ => mcdFinite_of_idf_polynomial

theorem mainTheorem : MainTheorem := by
  obtain ⟨R, h⟩ := exists_final (L := Q2) fun _ _ hS a b ha hb hab => hS.next a b ha hb hab
  have hmcd := h.mcds (θ := ⟨√2, IntermediateField.subset_adjoin ℚ _ rfl⟩) (by
    intro r hr
    exact irrational_sqrt_two ⟨r, by simpa using congrArg Subtype.val hr⟩)
  have hn : ¬ MCDFinite R := by
    obtain ⟨a, ha, d, hd, hd'⟩ := hmcd
    exact not_mcdFinite_of ha hd hd'
  exact ⟨R, inferInstance, inferInstance, algebraRat.charZero R, Subtype.countable, h.prop1,
    dProperty_of h.prop1, h.antimatter, idf_of_antimatter h.antimatter, hmcd, hn,
    fun hp => hn (mcdFinite_of_idf_polynomial hp)⟩

end IDFD

#print axioms IDFD.mainTheorem
#print axioms IDFD.polynomialIDFImpliesMCDFinite
