/-
!! UNCOMPILED SOURCE DRAFT. NOT PROVED. Never run through Lean (laptop rule). Do not cite as checked. !!

Section 1, "Local test", of `contact-theorem.md` (SHA-256 a63888920f3b87c2656ae877f6bc3b4cf0a03e124a45f9c2b928a21f547e2218).
Every proof below is a full attempt with no placeholder, but until Lean accepts it each one is only a pseudoproof.
Needs `CONTACT/Section4.lean` = the compiled file, byte for byte (SHA-256 63432bfc...520a), for `noncontact` and `deg`.
-/
import CONTACT.Section4
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

open Finset ContactSection4

namespace ContactSection1

/-- At most `d + 1` vectors of `ℝ^d` have pairwise strictly negative inner products. -/
theorem card_le_of_pairwise_inner_neg {d : ℕ} (t : Finset (EuclideanSpace ℝ (Fin d)))
    (h : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → inner ℝ x y < 0) : t.card ≤ d + 1 := by
  classical
  by_contra hc
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 < t.card := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨f, h1, h2, h3⟩ := Module.exists_nontrivial_relation_sum_zero_of_finrank_succ_lt_card hfr
  obtain ⟨a, ha, hfa⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero f h2 h3
  obtain ⟨b, hb, hfb⟩ : ∃ b ∈ t, f b < 0 := by
    by_contra hn
    have h0 : ∀ x ∈ t, 0 ≤ f x := fun x hx => not_lt.1 fun hh => hn ⟨x, hx, hh⟩
    have := Finset.single_le_sum h0 ha
    linarith
  obtain ⟨I, hI⟩ : ∃ I : Finset (EuclideanSpace ℝ (Fin d)), I = t.filter fun x => 0 < f x :=
    ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset (EuclideanSpace ℝ (Fin d)), J = t.filter fun x => ¬ 0 < f x :=
    ⟨_, rfl⟩
  have mI : ∀ x, x ∈ I ↔ x ∈ t ∧ 0 < f x := fun x => by rw [hI, Finset.mem_filter]
  have mJ : ∀ x, x ∈ J ↔ x ∈ t ∧ ¬ 0 < f x := fun x => by rw [hJ, Finset.mem_filter]
  have hsplit : ∑ x ∈ I, f x • x + ∑ x ∈ J, f x • x = 0 := by
    rw [hI, hJ, Finset.sum_filter_add_sum_filter_not, h1]
  have hw : ∑ x ∈ I, f x • x = ∑ y ∈ J, (-f y) • y := by
    simp only [neg_smul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hsplit
  have hexp : inner ℝ (∑ x ∈ I, f x • x) (∑ y ∈ J, (-f y) • y) =
      ∑ x ∈ I, ∑ y ∈ J, f x * (-f y) * inner ℝ x y := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hterm : ∀ x ∈ I, ∀ y ∈ J, f x * (-f y) * inner ℝ x y ≤ 0 := by
    intro x hx y hy
    have px := ((mI x).1 hx).2
    have py := not_lt.1 ((mJ y).1 hy).2
    have hxy : x ≠ y := fun H => by rw [H] at px; linarith
    have hin := h x ((mI x).1 hx).1 y ((mJ y).1 hy).1 hxy
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg px.le (by linarith)) hin.le
  have haI : a ∈ I := (mI a).2 ⟨ha, hfa⟩
  have hbJ : b ∈ J := (mJ b).2 ⟨hb, by linarith⟩
  have hab : f a * (-f b) * inner ℝ a b < 0 := by
    have hne : a ≠ b := fun H => by rw [H] at hfa; linarith
    exact mul_neg_of_pos_of_neg (mul_pos hfa (by linarith)) (h a ha b hb hne)
  have hneg : ∑ x ∈ I, ∑ y ∈ J, f x * (-f y) * inner ℝ x y < 0 :=
    Finset.sum_neg' (fun x hx => Finset.sum_nonpos (hterm x hx))
      ⟨a, haI, Finset.sum_neg' (hterm a haI) ⟨b, hbJ, hab⟩⟩
  have hpos : 0 ≤ inner ℝ (∑ x ∈ I, f x • x) (∑ y ∈ J, (-f y) • y) := by
    rw [← hw]; exact real_inner_self_nonneg
  rw [hexp] at hpos
  linarith

/-- Weighted parallel-axis identity. With `z` a common contact it gives `‖z - c‖^2 = 1 - V`. -/
theorem weighted_dist {σ E : Type*} [Fintype σ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Y : σ → E) (b : σ → ℝ) (hb : ∑ x, b x = 1) (z : E) :
    ∑ x, b x * ‖z - Y x‖ ^ 2 = ‖z - ∑ x, b x • Y x‖ ^ 2 +
      1 / 2 * ∑ x, ∑ y, b x * b y * ‖Y x - Y y‖ ^ 2 := by
  have n1 : ‖∑ x, b x • Y x‖ ^ 2 = ∑ x, ∑ y, b x * b y * inner ℝ (Y x) (Y y) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have n2 : inner ℝ z (∑ x, b x • Y x) = ∑ x, b x * inner ℝ z (Y x) := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun x _ => real_inner_smul_right _ _ _
  have s0 : ∑ x, b x * ‖z‖ ^ 2 = ‖z‖ ^ 2 := by rw [← Finset.sum_mul, hb, one_mul]
  have s1 : ∑ x, ∑ y, b x * ‖Y x‖ ^ 2 * b y = ∑ x, b x * ‖Y x‖ ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hb, mul_one]
  have s2 : ∑ x, ∑ y, b x * (b y * ‖Y y‖ ^ 2) = ∑ y, b y * ‖Y y‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ (b x)).symm, ← Finset.sum_mul, hb,
      one_mul]
  have s3 : ∑ x, ∑ y, 2 * (b x * b y * inner ℝ (Y x) (Y y)) =
      2 * ∑ x, ∑ y, b x * b y * inner ℝ (Y x) (Y y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  have n3 : ∑ x, ∑ y, b x * b y * ‖Y x - Y y‖ ^ 2 =
      ∑ x, ∑ y, b x * ‖Y x‖ ^ 2 * b y - ∑ x, ∑ y, 2 * (b x * b y * inner ℝ (Y x) (Y y)) +
        ∑ x, ∑ y, b x * (b y * ‖Y y‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [norm_sub_sq_real]
    ring
  have n4 : ∑ x, b x * ‖z - Y x‖ ^ 2 =
      ∑ x, b x * ‖z‖ ^ 2 - 2 * ∑ x, b x * inner ℝ z (Y x) + ∑ x, b x * ‖Y x‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_sub_sq_real]
    ring
  rw [n4, n3, norm_sub_sq_real z, n2, n1, s0, s1, s2, s3]
  ring

variable {P : Type*} [Fintype P] [DecidableEq P] {d : ℕ}

lemma one_sub_noncontact_apply (X : P → EuclideanSpace ℝ (Fin d)) (x y : P) :
    (1 - noncontact X) x y = 1 - ‖X x - X y‖ ^ 2 := by
  rw [Matrix.sub_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [noncontact]
  · rw [Matrix.one_apply_ne hxy]
    simp only [noncontact, if_neg hxy]
    ring

/-- **Local test, first form.** `d + 2` common contacts of `S` make `I - N[S]` positive semidefinite.
"Outside `S`" in the draft is automatic: a point at distance one from every point of `S` is not in `S`
(for empty `S` the claim is trivial and the word is not needed). -/
theorem posSemidef_of_common_contacts (X : P → EuclideanSpace ℝ (Fin d))
    (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) (S C : Finset P) (hC : d + 2 ≤ C.card)
    (hCS : ∀ z ∈ C, ∀ x ∈ S, ‖X z - X x‖ = 1) :
    ((1 - noncontact X).submatrix (fun x : S => (x : P)) (fun x : S => (x : P))).PosSemidef := by
  classical
  have hent := one_sub_noncontact_apply X
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · refine Matrix.IsHermitian.ext fun x y => ?_
    rw [star_trivial, Matrix.submatrix_apply, Matrix.submatrix_apply, hent, hent, norm_sub_rev]
  have hform : star v ⬝ᵥ ((1 - noncontact X).submatrix (fun x : S => (x : P))
      (fun x : S => (x : P))).mulVec v =
      ∑ x : S, ∑ y : S, v x * v y * (1 - ‖X x - X y‖ ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, hent]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hform]
  by_contra hcon
  have hneg := not_le.1 hcon
  -- absolute values can only decrease the form
  have habs : ∑ x : S, ∑ y : S, |v x| * |v y| * (1 - ‖X x - X y‖ ^ 2) ≤
      ∑ x : S, ∑ y : S, v x * v y * (1 - ‖X x - X y‖ ^ 2) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hxy : x = y
    · rw [hxy, abs_mul_abs_self]
    · have hne : (x : P) ≠ y := fun H => hxy (Subtype.ext H)
      have h1 := one_le_pow₀ (hsep x y hne) (n := 2)
      have h2 : v x * v y ≤ |v x| * |v y| := by rw [← abs_mul]; exact le_abs_self _
      exact mul_le_mul_of_nonpos_right h2 (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ x : S, |v x| := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact Finset.sum_nonneg fun x _ => abs_nonneg _
  have hmpos : 0 < m := by
    refine lt_of_le_of_ne hm0 fun h0 => ?_
    have hz : ∀ x : S, v x = 0 := fun x => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg (v x))).1
        (hm.symm.trans h0.symm) x (Finset.mem_univ x)
      exact abs_eq_zero.1 this
    have : ∑ x : S, ∑ y : S, v x * v y * (1 - ‖X x - X y‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by rw [hz x]; ring
    linarith
  obtain ⟨b, hb⟩ : ∃ b : S → ℝ, ∀ x, b x = m⁻¹ * |v x| := ⟨_, fun _ => rfl⟩
  have hb1 : ∑ x, b x = 1 := by
    simp only [hb]
    rw [← Finset.mul_sum, ← hm, inv_mul_cancel₀ hmpos.ne']
  have hbform : ∑ x, ∑ y, b x * b y * (1 - ‖X x - X y‖ ^ 2) < 0 := by
    have e : ∑ x, ∑ y, b x * b y * (1 - ‖X x - X y‖ ^ 2) =
        (m⁻¹ * m⁻¹) * ∑ x : S, ∑ y : S, |v x| * |v y| * (1 - ‖X x - X y‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hb, hb]
      ring
    rw [e]
    have hi := inv_pos.2 hmpos
    exact mul_neg_of_pos_of_neg (mul_pos hi hi) (lt_of_le_of_lt habs hneg)
  -- weighted mean squared distance exceeds one half
  have hone : ∑ x : S, ∑ y : S, b x * b y = 1 := by
    rw [← Finset.sum_mul_sum, hb1, one_mul]
  have hV : 1 < ∑ x, ∑ y, b x * b y * ‖X x - X y‖ ^ 2 := by
    have e : ∑ x, ∑ y, b x * b y * (1 - ‖X x - X y‖ ^ 2) =
        ∑ x : S, ∑ y : S, b x * b y - ∑ x, ∑ y, b x * b y * ‖X x - X y‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e, hone] at hbform
    linarith
  obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℝ (Fin d), c = ∑ x : S, b x • X x := ⟨_, rfl⟩
  have hball : ∀ z ∈ C, ‖X z - c‖ ^ 2 < 1 / 2 := by
    intro z hz
    have h1 := weighted_dist (fun x : S => X x) b hb1 (X z)
    have h2 : ∑ x : S, b x * ‖X z - X x‖ ^ 2 = 1 := by
      rw [← hb1]
      exact Finset.sum_congr rfl fun x _ => by rw [hCS z hz x x.2]; ring
    have h1' : ∑ x : S, b x * ‖X z - X x‖ ^ 2 = ‖X z - c‖ ^ 2 +
        1 / 2 * ∑ x : S, ∑ y : S, b x * b y * ‖X x - X y‖ ^ 2 := by rw [hc]; exact h1
    linarith
  have hinj : Set.InjOn (fun z => X z - c) (C : Set P) := by
    intro z _ z' _ hzz
    by_contra hne
    have h1 := hsep z z' hne
    have h2 : X z = X z' := sub_left_injective hzz
    rw [h2, sub_self, norm_zero] at h1
    linarith
  have hT := card_le_of_pairwise_inner_neg (C.image fun z => X z - c) (by
    intro p hp q hq hpq
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hq
    have hne : z ≠ z' := fun H => hpq (by rw [H])
    have h1 := hball z hz
    have h2 := hball z' hz'
    have h3 := one_le_pow₀ (hsep z z' hne) (n := 2)
    have h4 := norm_sub_sq_real (X z - c) (X z' - c)
    rw [sub_sub_sub_cancel_right] at h4
    linarith)
  rw [Finset.card_image_of_injOn hinj] at hT
  omega

/-- **Local test, degree-sum form**: exactly hypothesis `hlocal` of `section4_points`, for all `S` at once.
`hcard` is where the draft uses "under the assumptions of Theorem B": there `|P| = 2d + j`, `j ≥ 4`.
It cannot simply be dropped: two points at distance 10 with `d ≥ 4` have degree sum 4 and `I - N` not psd. -/
theorem local_test (X : P → EuclideanSpace ℝ (Fin d))
    (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) (hcard : 2 * d + 2 ≤ Fintype.card P) :
    ∀ S : Finset P, ∑ x ∈ S, (deg (noncontact X) x + 1) ≤ d →
      ((1 - noncontact X).submatrix (fun x : S => (x : P)) (fun x : S => (x : P))).PosSemidef := by
  classical
  intro S hS
  obtain ⟨U, hU⟩ : ∃ U : Finset P, U = S.biUnion fun x =>
      insert x (univ.filter fun y => noncontact X x y ≠ 0) := ⟨_, rfl⟩
  have hUc : U.card ≤ d := by
    rw [hU]
    refine (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => ?_)).trans hS
    refine (Finset.card_insert_le _ _).trans (le_of_eq ?_)
    first
      | rfl
      | (unfold deg; congr!)
  refine posSemidef_of_common_contacts X hsep S (univ \ U) ?_ ?_
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
    omega
  · intro z hz x hx
    have hzU : z ∉ U := (Finset.mem_sdiff.1 hz).2
    have hz2 : z ∉ insert x (univ.filter fun y => noncontact X x y ≠ 0) := fun H =>
      hzU (by rw [hU]; exact Finset.mem_biUnion.2 ⟨x, hx, H⟩)
    have hne : x ≠ z := fun H => hz2 (by rw [H]; exact Finset.mem_insert_self _ _)
    have hzero : noncontact X x z = 0 := by
      by_contra H
      exact hz2 (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, H⟩))
    simp only [noncontact, if_neg hne] at hzero
    have hsq : ‖X x - X z‖ ^ 2 = 1 := by linarith
    rw [norm_sub_rev]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq

/-- Section 4 for points with the local test discharged. Only the Section 3 pair data remains assumed. -/
theorem section4_points_of_pairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : 320 ^ 2 ≤ d) (X : P → EuclideanSpace ℝ (Fin d))
    (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) (hcard : 2 * d + 2 ≤ Fintype.card P)
    (e : ι × Bool → P) (he : Function.Injective e)
    (hheavy : ∀ i, 3 / 4 < noncontact X (e (i, false)) (e (i, true)))
    (hdeg : ∀ p, (deg (noncontact X) (e p) : ℝ) + 1 ≤ Real.sqrt d / 2)
    (hQ : (1.68 : ℝ) * d < 2 * (Fintype.card ι : ℝ)) :
    ∃ i, ‖X (e (i, false)) - X (e (i, true))‖ ^ 2 = 2 :=
  section4_points d hd X hsep (local_test X hsep hcard) e he hheavy hdeg hQ

end ContactSection1

#print axioms ContactSection1.card_le_of_pairwise_inner_neg
#print axioms ContactSection1.weighted_dist
#print axioms ContactSection1.posSemidef_of_common_contacts
#print axioms ContactSection1.local_test
#print axioms ContactSection1.section4_points_of_pairs
