import BTQ42.Defs

/-! Degree and order on `K[M_r]`; monomials; units. -/
namespace BTQ42
open Finset

variable {K : Type*} [Field K] {r : ℚ}

instance : IsDomain (KM K r) := inferInstance

lemma supp_nonempty {f : KM K r} (hf : f ≠ 0) : f.coeff.support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]; simpa using hf

lemma le_deg {f : KM K r} {s : M r} (hs : s ∈ f.coeff.support) : (s : ℚ) ≤ deg f := by
  rw [deg, dite_eq_left ⟨s, hs⟩]; exact Finset.le_sup' (fun s : M r => (s : ℚ)) hs

lemma ord_le {f : KM K r} {s : M r} (hs : s ∈ f.coeff.support) : ord f ≤ (s : ℚ) := by
  rw [ord, dite_eq_left ⟨s, hs⟩]; exact Finset.inf'_le (fun s : M r => (s : ℚ)) hs

lemma exists_deg {f : KM K r} (hf : f ≠ 0) : ∃ s ∈ f.coeff.support, (s : ℚ) = deg f := by
  have h := supp_nonempty hf
  obtain ⟨s, hs, h'⟩ := Finset.exists_mem_eq_sup' h (fun s : M r => (s : ℚ))
  exact ⟨s, hs, by rw [deg, dite_eq_left h, h']⟩

lemma exists_ord {f : KM K r} (hf : f ≠ 0) : ∃ s ∈ f.coeff.support, (s : ℚ) = ord f := by
  have h := supp_nonempty hf
  obtain ⟨s, hs, h'⟩ := Finset.exists_mem_eq_inf' h (fun s : M r => (s : ℚ))
  exact ⟨s, hs, by rw [ord, dite_eq_left h, h']⟩

lemma mem_supp_mul {f g : KM K r} {x : M r} (hx : x ∈ (f * g).coeff.support) :
    ∃ a ∈ f.coeff.support, ∃ b ∈ g.coeff.support, a + b = x := by
  classical
  exact Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset f g hx)

lemma add_mem_supp {f g : KM K r} {a b : M r} (ha : a ∈ f.coeff.support)
    (hb : b ∈ g.coeff.support) (h : UniqueAdd f.coeff.support g.coeff.support a b) :
    a + b ∈ (f * g).coeff.support := by
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd h]
  exact mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb)

lemma deg_mul {f g : KM K r} (hf : f ≠ 0) (hg : g ≠ 0) : deg (f * g) = deg f + deg g := by
  apply le_antisymm
  · obtain ⟨x, hx, h⟩ := exists_deg (mul_ne_zero hf hg)
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_supp_mul hx
    rw [← h]; exact add_le_add (le_deg ha) (le_deg hb)
  · obtain ⟨a, ha, h⟩ := exists_deg hf
    obtain ⟨b, hb, h'⟩ := exists_deg hg
    rw [← h, ← h']
    refine le_deg (add_mem_supp ha hb fun c d hc hd e => ?_)
    have e' : (c : ℚ) + d = a + b := by exact_mod_cast congrArg Subtype.val e
    have := le_deg hc; have := le_deg hd
    constructor <;> apply Subtype.ext <;> linarith

lemma ord_mul {f g : KM K r} (hf : f ≠ 0) (hg : g ≠ 0) : ord (f * g) = ord f + ord g := by
  apply le_antisymm
  · obtain ⟨a, ha, h⟩ := exists_ord hf
    obtain ⟨b, hb, h'⟩ := exists_ord hg
    rw [← h, ← h']
    refine ord_le (add_mem_supp ha hb fun c d hc hd e => ?_)
    have e' : (c : ℚ) + d = a + b := by exact_mod_cast congrArg Subtype.val e
    have := ord_le hc; have := ord_le hd
    constructor <;> apply Subtype.ext <;> linarith
  · obtain ⟨x, hx, h⟩ := exists_ord (mul_ne_zero hf hg)
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_supp_mul hx
    rw [← h]; exact add_le_add (ord_le ha) (ord_le hb)

lemma ord_le_deg {f : KM K r} (hf : f ≠ 0) : ord f ≤ deg f := by
  obtain ⟨a, ha, h⟩ := exists_ord hf
  rw [← h]; exact le_deg ha

lemma eq_single_of {f : KM K r} (hf : f ≠ 0) (h : ¬ NonMonomial f) :
    ∃ s a, a ≠ 0 ∧ f = AddMonoidAlgebra.single s a := by
  have h1 : f.coeff.support.card = 1 := by
    have := (supp_nonempty hf).card_pos
    unfold NonMonomial at h; omega
  obtain ⟨s, a, ha, h2⟩ := Finsupp.card_support_eq_one'.1 h1
  exact ⟨s, a, ha, by ext1; simpa using h2⟩

lemma supp_single {s : M r} {a : K} (ha : a ≠ 0) :
    (AddMonoidAlgebra.single s a : KM K r).coeff.support = {s} := by
  rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.support_single _ ha

lemma deg_single {s : M r} {a : K} (ha : a ≠ 0) :
    deg (AddMonoidAlgebra.single s a : KM K r) = s := by
  obtain ⟨t, ht, h⟩ := exists_deg (AddMonoidAlgebra.single_ne_zero.2 ha : (AddMonoidAlgebra.single s a : KM K r) ≠ 0)
  rw [supp_single ha, Finset.mem_singleton] at ht
  rw [← h, ht]

lemma ord_single {s : M r} {a : K} (ha : a ≠ 0) :
    ord (AddMonoidAlgebra.single s a : KM K r) = s := by
  obtain ⟨t, ht, h⟩ := exists_ord (AddMonoidAlgebra.single_ne_zero.2 ha : (AddMonoidAlgebra.single s a : KM K r) ≠ 0)
  rw [supp_single ha, Finset.mem_singleton] at ht
  rw [← h, ht]

lemma nonMonomial_iff {f : KM K r} (hf : f ≠ 0) : NonMonomial f ↔ ord f < deg f := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
    rcases lt_or_gt_of_ne hab with h | h
    · exact (ord_le ha).trans_lt (lt_of_lt_of_le h (le_deg hb))
    · exact (ord_le hb).trans_lt (lt_of_lt_of_le h (le_deg ha))
  · intro h
    by_contra hn
    obtain ⟨s, a, ha, rfl⟩ := eq_single_of hf hn
    rw [deg_single ha, ord_single ha] at h
    exact lt_irrefl _ h

/-- Divisors of monomials are monomials. -/
lemma mono_of_mul {f g : KM K r} {s : M r} {a : K} (ha : a ≠ 0)
    (h : f * g = AddMonoidAlgebra.single s a) : ¬ NonMonomial f ∧ ¬ NonMonomial g := by
  have h0 : f * g ≠ 0 := by rw [h]; exact AddMonoidAlgebra.single_ne_zero.2 ha
  have hf := left_ne_zero_of_mul h0
  have hg := right_ne_zero_of_mul h0
  have h1 := deg_mul hf hg
  have h2 := ord_mul hf hg
  rw [h, deg_single ha] at h1
  rw [h, ord_single ha] at h2
  have := ord_le_deg hf; have := ord_le_deg hg
  rw [nonMonomial_iff hf, nonMonomial_iff hg]
  constructor <;> linarith

lemma single_zero_isUnit {a : K} (ha : a ≠ 0) :
    IsUnit (AddMonoidAlgebra.single 0 a : KM K r) := by
  refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single 0 a⁻¹) ?_
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]; simp [ha]

section pos
variable (hr : 0 < r)
include hr

lemma M_nonneg' (s : M r) : (0 : ℚ) ≤ s := by
  obtain ⟨x, hx⟩ := s
  show 0 ≤ x
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; positivity
  | zero => exact le_rfl
  | add x y _ _ hx hy => exact add_nonneg hx hy

lemma deg_nonneg (f : KM K r) : 0 ≤ deg f := by
  by_cases hf : f = 0
  · subst hf; simp [deg]
  · obtain ⟨s, _, h⟩ := exists_deg hf
    rw [← h]; exact M_nonneg' hr s

lemma isUnit_iff_deg {f : KM K r} (hf : f ≠ 0) : IsUnit f ↔ deg f = 0 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_right_inv
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg
    have h1 := deg_mul hf hg0
    rw [hg, AddMonoidAlgebra.one_def, deg_single one_ne_zero] at h1
    have := deg_nonneg hr f; have := deg_nonneg hr g
    simp only [ZeroMemClass.coe_zero] at h1
    linarith
  · intro h
    have hm : ¬ NonMonomial f := by
      rw [nonMonomial_iff hf, h, not_lt]
      obtain ⟨s, _, h⟩ := exists_ord hf
      rw [← h]; exact M_nonneg' hr s
    obtain ⟨s, a, ha, rfl⟩ := eq_single_of hf hm
    rw [deg_single ha] at h
    have : s = 0 := Subtype.ext h
    subst this
    exact single_zero_isUnit ha

lemma deg_multiset {t : Multiset (KM K r)} (h0 : t.prod ≠ 0) {c : ℚ} (h : ∀ a ∈ t, c ≤ deg a) :
    t.card * c ≤ deg t.prod := by
  induction t using Multiset.induction_on with
  | empty => simpa using deg_nonneg hr _
  | cons a t ih =>
    rw [Multiset.prod_cons] at h0 ⊢
    rw [deg_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), Multiset.card_cons]
    have h1 := ih (right_ne_zero_of_mul h0) fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have h2 := h a (Multiset.mem_cons_self _ _)
    push_cast; linarith

end pos
end BTQ42
