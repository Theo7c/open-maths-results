/-
Section 3 of `contact-theorem.md` with GAP 1 to GAP 6 of `Section3Interface.lean`
(SHA-256 5879d515...01c8) filled in. Every statement and definition is unchanged from that file; only proofs and
helper lemmas were added. Still PARTIAL: `exact_pair_of_section2` ASSUMES the output of Section 2 (`hR`, `hF`) and
facts from Theorem B's setting. Nothing here proves Theorem A, B or C or answers Erdos problem 1084.
-/
import CONTACT.LocalTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

open Finset ContactSection4

namespace ContactSection3

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- `r_x`, summed over the REMAINING points `R` only. -/
noncomputable def rr (N : Matrix P P ℝ) (R : Finset P) (x : P) : ℝ := ∑ y ∈ R, N x y ^ 2

/-- `b_x = (1 - r_x)^2 + r_x^2 - ∑ N_xy^4`, over `R`. -/
noncomputable def bb (N : Matrix P P ℝ) (R : Finset P) (x : P) : ℝ :=
  (1 - rr N R x) ^ 2 + rr N R x ^ 2 - ∑ y ∈ R, N x y ^ 4

/-- `F = ‖N[R]^2 - I‖_F^2`, written out on `R`. -/
noncomputable def frob (N : Matrix P P ℝ) (R : Finset P) : ℝ :=
  ∑ x ∈ R, ∑ z ∈ R, ((∑ y ∈ R, N x y * N y z) - if x = z then 1 else 0) ^ 2

/-- Heavy neighbours of `x` inside `R`. -/
noncomputable def hv (N : Matrix P P ℝ) (R : Finset P) (x : P) : Finset P := by
  classical exact R.filter fun y => 3 / 4 < N x y

/-! ### Helper lemmas (not in the received outline) -/

lemma mem_hv {N : Matrix P P ℝ} {R : Finset P} {x y : P} :
    y ∈ hv N R x ↔ y ∈ R ∧ 3 / 4 < N x y := by
  unfold hv
  exact Finset.mem_filter

lemma sum_sq_le_sq_sum' {κ : Type*} (s : Finset κ) (f : κ → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  have h : ∀ i ∈ s, f i ^ 2 ≤ f i * ∑ j ∈ s, f j := fun i hi => by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)
  calc ∑ i ∈ s, f i ^ 2 ≤ ∑ i ∈ s, f i * ∑ j ∈ s, f j := Finset.sum_le_sum h
    _ = (∑ i ∈ s, f i) ^ 2 := by rw [← Finset.sum_mul, pow_two]

lemma sum_four_le (N : Matrix P P ℝ) (R : Finset P) (x : P) :
    ∑ y ∈ R, N x y ^ 4 ≤ rr N R x ^ 2 := by
  have h := sum_sq_le_sq_sum' R (fun y => N x y ^ 2) fun y _ => sq_nonneg _
  have e : ∑ y ∈ R, N x y ^ 4 = ∑ y ∈ R, (N x y ^ 2) ^ 2 :=
    Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  exact h

/-- A fixed-point-free involution `f` of `G` splits `G` into pairs `(a, f a)`. -/
lemma split_involution (G : Finset P) (f : P → P) (hG : ∀ x ∈ G, f x ∈ G)
    (hff : ∀ x ∈ G, f (f x) = x) (hne : ∀ x ∈ G, f x ≠ x) :
    ∃ (Q : ℕ) (e : Fin Q × Bool → P), Function.Injective e ∧ (∀ p, e p ∈ G) ∧
      (∀ i, e (i, true) = f (e (i, false))) ∧ G.card = 2 * Q := by
  classical
  let g := Fintype.equivFin P
  obtain ⟨A, hA⟩ : ∃ A : Finset P, A = G.filter fun x => g x < g (f x) := ⟨_, rfl⟩
  have mA : ∀ x, x ∈ A ↔ x ∈ G ∧ g x < g (f x) := fun x => by rw [hA, Finset.mem_filter]
  have hcard : (G.filter fun x => ¬ g x < g (f x)).card = A.card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      have hx' := Finset.mem_filter.1 hx
      refine (mA _).2 ⟨hG x hx'.1, ?_⟩
      rw [hff x hx'.1]
      exact lt_of_le_of_ne (not_lt.1 hx'.2) fun H => hne x hx'.1 (g.injective H)
    · intro x hx y hy hxy
      rw [← hff x (Finset.mem_filter.1 hx).1, ← hff y (Finset.mem_filter.1 hy).1, hxy]
    · intro y hy
      have hy' := (mA y).1 hy
      refine ⟨f y, Finset.mem_filter.2 ⟨hG y hy'.1, ?_⟩, hff y hy'.1⟩
      rw [hff y hy'.1]
      exact not_lt.2 hy'.2.le
  have hsum := Finset.card_filter_add_card_filter_not (s := G) (fun x => g x < g (f x))
  let t := A.equivFin.symm
  have tA : ∀ i, (t i : P) ∈ G ∧ g (t i) < g (f (t i)) := fun i => (mA _).1 (t i).2
  refine ⟨A.card, fun p => cond p.2 (f (t p.1)) (t p.1), ?_, ?_, fun i => rfl, ?_⟩
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hi := tA i
    have hj := tA j
    cases b <;> cases c
    · have h' : (t i : P) = t j := h
      rw [t.injective (Subtype.ext h')]
    · have h' : (t i : P) = f (t j) := h
      exfalso
      have h1 := hi.2
      rw [h', hff _ hj.1] at h1
      exact lt_asymm h1 hj.2
    · have h' : f (t i : P) = t j := h
      exfalso
      have h1 := hj.2
      rw [← h', hff _ hi.1] at h1
      exact lt_asymm h1 hi.2
    · have h' : f (t i : P) = f (t j) := h
      have h1 : (t i : P) = t j := by rw [← hff _ hi.1, ← hff _ hj.1, h']
      rw [t.injective (Subtype.ext h1)]
  · rintro ⟨i, b⟩
    cases b
    · exact (tA i).1
    · exact hG _ (tA i).1
  · rw [← hsum, hcard, ← hA]; ring

/-- GAP 1. Diagonal terms give `(1 - r_x)^2`. Off the diagonal keep only the squares in `(N^2)_{yz}^2`
(entries are nonnegative): `∑_{y≠z} ∑_x N_xy^2 N_xz^2 = ∑_x (r_x^2 - ∑_y N_xy^4)`. -/
theorem sum_bb_le_frob (N : Matrix P P ℝ) (R : Finset P) (hsym : ∀ x y, N x y = N y x)
    (hnn : ∀ x y, 0 ≤ N x y) : ∑ x ∈ R, bb N R x ≤ frob N R := by
  have hr : ∀ x, ∑ y ∈ R, N x y * N y x = rr N R x := fun x =>
    Finset.sum_congr rfl fun y _ => by rw [hsym y x]; ring
  have hterm : ∀ x ∈ R, ∀ z ∈ R,
      (∑ y ∈ R, (N x y * N y z) ^ 2) +
        (if x = z then (1 - rr N R x) ^ 2 - ∑ y ∈ R, N x y ^ 4 else 0) ≤
      ((∑ y ∈ R, N x y * N y z) - if x = z then 1 else 0) ^ 2 := by
    intro x _ z _
    by_cases hxz : x = z
    · subst hxz
      have e : ∑ y ∈ R, (N x y * N y x) ^ 2 = ∑ y ∈ R, N x y ^ 4 :=
        Finset.sum_congr rfl fun y _ => by rw [hsym y x]; ring
      simp only [if_true]
      rw [e, hr]
      apply le_of_eq
      ring
    · simp only [hxz, if_false, add_zero, sub_zero]
      exact sum_sq_le_sq_sum' R _ fun y _ => mul_nonneg (hnn _ _) (hnn _ _)
  have hsq : ∑ x ∈ R, ∑ z ∈ R, ∑ y ∈ R, (N x y * N y z) ^ 2 = ∑ y ∈ R, rr N R y ^ 2 := by
    have e1 : ∀ x ∈ R, ∑ z ∈ R, ∑ y ∈ R, (N x y * N y z) ^ 2 =
        ∑ y ∈ R, N y x ^ 2 * rr N R y := by
      intro x _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [rr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [hsym x y]; ring
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, pow_two]
    rfl
  have hL : ∑ x ∈ R, bb N R x = ∑ x ∈ R, ∑ z ∈ R, ((∑ y ∈ R, (N x y * N y z) ^ 2) +
      (if x = z then (1 - rr N R x) ^ 2 - ∑ y ∈ R, N x y ^ 4 else 0)) := by
    simp only [Finset.sum_add_distrib]
    rw [hsq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_ite_eq, if_pos hx, bb]
    ring
  rw [hL]
  exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun z hz => hterm x hx z hz

/-- GAP 2. `∑ a_y^2 ≤ (∑ a_y)^2` for `a_y = N_xy^2 ≥ 0`. Needed because every vertex enters the count. -/
theorem bb_nonneg (N : Matrix P P ℝ) (R : Finset P) (x : P) : 0 ≤ bb N R x := by
  have h := sum_four_le N R x
  have h2 := sq_nonneg (1 - rr N R x)
  unfold bb
  linarith

/-- GAP 3. No heavy neighbour: `N_xy^4 ≤ (9/16) N_xy^2`, so `b_x ≥ 1 - (41/16) r + 2 r^2 ≥ 367/2048 > 1/6`. -/
theorem bb_isolated (N : Matrix P P ℝ) (R : Finset P) (x : P) (hnn : ∀ x y, 0 ≤ N x y)
    (h : hv N R x = ∅) : 1 / 6 < bb N R x := by
  have h4 : ∑ y ∈ R, N x y ^ 4 ≤ 9 / 16 * rr N R x := by
    rw [rr, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have h1 : N x y ≤ 3 / 4 := by
      by_contra hc
      have : y ∈ hv N R x := mem_hv.2 ⟨hy, not_le.1 hc⟩
      rw [h] at this
      exact Finset.notMem_empty y this
    have h2 : N x y ^ 2 ≤ 9 / 16 := by nlinarith [hnn x y]
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (N x y))
    calc N x y ^ 4 = N x y ^ 2 * N x y ^ 2 := by ring
      _ ≤ _ := h3
  unfold bb
  nlinarith [sq_nonneg (rr N R x - 41 / 64)]

/-- GAP 4. `ℓ ≥ 2` heavy neighbours: `r^2 - ∑ a_y^2 = ∑ a_y (r - a_y) ≥ ℓ (ℓ - 1) (9/16)^2 ≥ (ℓ + 1)/6`. -/
theorem bb_multi (N : Matrix P P ℝ) (R : Finset P) (x : P) (h : 2 ≤ (hv N R x).card) :
    (((hv N R x).card : ℝ) + 1) / 6 ≤ bb N R x := by
  have hsub : hv N R x ⊆ R := fun y hy => (mem_hv.1 hy).1
  have ha : ∀ y ∈ hv N R x, 9 / 16 ≤ N x y ^ 2 := fun y hy => by
    have := (mem_hv.1 hy).2
    nlinarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = ((hv N R x).card : ℝ) := ⟨_, rfl⟩
  have hl2 : 2 ≤ l := by rw [hl]; exact_mod_cast h
  have hle : ∀ y ∈ R, N x y ^ 2 ≤ rr N R x := fun y hy =>
    Finset.single_le_sum (f := fun y => N x y ^ 2) (fun z _ => sq_nonneg _) hy
  have hrest : ∀ y ∈ hv N R x, (l - 1) * (9 / 16) ≤ rr N R x - N x y ^ 2 := by
    intro y hy
    have h1 := Finset.add_sum_erase (hv N R x) (fun y => N x y ^ 2) hy
    have h2 := Finset.card_nsmul_le_sum ((hv N R x).erase y) (fun y => N x y ^ 2) (9 / 16)
      fun z hz => ha z (Finset.mem_of_mem_erase hz)
    have h3 : (((hv N R x).erase y).card : ℝ) = l - 1 := by
      have := Finset.card_erase_add_one hy
      have h5 : (((hv N R x).erase y).card : ℝ) + 1 = l := by rw [hl]; exact_mod_cast this
      linarith
    rw [nsmul_eq_mul, h3] at h2
    have h4 : ∑ y ∈ hv N R x, N x y ^ 2 ≤ rr N R x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => sq_nonneg _
    have h1' : N x y ^ 2 + ∑ z ∈ (hv N R x).erase y, N x z ^ 2 = ∑ z ∈ hv N R x, N x z ^ 2 := h1
    linarith
  have hmain : l * (9 / 16 * ((l - 1) * (9 / 16))) ≤
      ∑ y ∈ R, N x y ^ 2 * (rr N R x - N x y ^ 2) := by
    have h1 := Finset.card_nsmul_le_sum (hv N R x)
      (fun y => N x y ^ 2 * (rr N R x - N x y ^ 2)) (9 / 16 * ((l - 1) * (9 / 16)))
      fun y hy => mul_le_mul (ha y hy) (hrest y hy) (by nlinarith) (sq_nonneg _)
    rw [nsmul_eq_mul, ← hl] at h1
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ =>
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hle y hy)))
  have he : ∑ y ∈ R, N x y ^ 2 * (rr N R x - N x y ^ 2) =
      rr N R x ^ 2 - ∑ y ∈ R, N x y ^ 4 := by
    have h1 : ∀ y ∈ R, N x y ^ 2 * (rr N R x - N x y ^ 2) =
        N x y ^ 2 * rr N R x - N x y ^ 4 := fun y _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, pow_two (rr N R x)]
    rfl
  rw [he] at hmain
  rw [← hl]
  have h2 := sq_nonneg (1 - rr N R x)
  unfold bb
  nlinarith [mul_nonneg (sub_nonneg.2 hl2) (sub_nonneg.2 hl2)]

/-- GAP 5 (combinatorial core). From a point set with few losses, extract disjoint heavy pairs whose endpoints
both satisfy `low`. Plan: `G` = points `x ∈ R` with `hv x = {y}`, `hv y = {x}`, `low x`, `low y`.
* `x ↦ y` is an involution of `G` without fixed points (`N x x = 0`), so `G` splits into pairs; choose the smaller
  endpoint for a classical linear order as the `false` end, giving `2 Q = |G|`.
* `R \ G` is covered by: isolated points (each costs `1 < 6 b_x`); closed heavy neighbourhoods of points with
  `ℓ ≥ 2` (each costs `ℓ + 1 ≤ 6 b_x`); and, among clean pairs, pairs hit by a non-`low` point (each such point costs
  at most two). If `hv x = {y}` and `x` is not covered by a neighbourhood then `hv y = {x}` by symmetry. -/
theorem exists_pairs (N : Matrix P P ℝ) (R : Finset P) (low : P → Prop) [DecidablePred low]
    (hsym : ∀ x y, N x y = N y x) (hdiag : ∀ x, N x x = 0) (hnn : ∀ x y, 0 ≤ N x y) :
    ∃ (Q : ℕ) (e : Fin Q × Bool → P), Function.Injective e ∧
      (∀ i, 3 / 4 < N (e (i, false)) (e (i, true))) ∧ (∀ p, low (e p)) ∧
      (R.card : ℝ) - 6 * ∑ x ∈ R, bb N R x - 2 * ((R.filter fun x => ¬ low x).card : ℝ) ≤
        2 * (Q : ℝ) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : P → P, ∀ x y, hv N R x = {y} → f x = y := by
    refine ⟨fun x => if h : (hv N R x).Nonempty then h.choose else x, fun x y h => ?_⟩
    have hn : (hv N R x).Nonempty := by rw [h]; exact Finset.singleton_nonempty y
    have h1 := hn.choose_spec
    have h2 : hn.choose = y := by
      have h3 : hn.choose ∈ ({y} : Finset P) := by rw [← h]; exact h1
      exact Finset.mem_singleton.1 h3
    simp only [dif_pos hn]
    exact h2
  obtain ⟨G, hG⟩ : ∃ G : Finset P, ∀ x, x ∈ G ↔
      x ∈ R ∧ ∃ y, hv N R x = {y} ∧ hv N R y = {x} ∧ low x ∧ low y :=
    ⟨R.filter fun x => ∃ y, hv N R x = {y} ∧ hv N R y = {x} ∧ low x ∧ low y,
      fun x => Finset.mem_filter⟩
  have hmem : ∀ x y, hv N R x = {y} → y ∈ R ∧ 3 / 4 < N x y := fun x y h =>
    mem_hv.1 (by rw [h]; exact Finset.mem_singleton_self y)
  obtain ⟨Q, e, he, heG, hef, hcard⟩ := split_involution G f
    (fun x hx => by
      obtain ⟨_, y, h1, h2, h3, h4⟩ := (hG x).1 hx
      rw [hf x y h1]
      exact (hG y).2 ⟨(hmem x y h1).1, x, h2, h1, h4, h3⟩)
    (fun x hx => by
      obtain ⟨_, y, h1, h2, _⟩ := (hG x).1 hx
      rw [hf x y h1, hf y x h2])
    (fun x hx H => by
      obtain ⟨_, y, h1, _⟩ := (hG x).1 hx
      rw [hf x y h1] at H
      have h3 := (hmem x y h1).2
      rw [H, hdiag] at h3
      linarith)
  refine ⟨Q, e, he, fun i => ?_, fun p => ?_, ?_⟩
  · obtain ⟨_, y, h1, _⟩ := (hG _).1 (heG (i, false))
    rw [hef, hf _ y h1]
    exact (hmem _ y h1).2
  · obtain ⟨_, y, _, _, h3, _⟩ := (hG _).1 (heG p)
    exact h3
  obtain ⟨K, hK⟩ : ∃ K : P → Finset P, ∀ x, K x = if hv N R x = ∅ then {x} else
      if 2 ≤ (hv N R x).card then insert x (hv N R x) else ∅ := ⟨_, fun _ => rfl⟩
  have hKc : ∀ x, ((K x).card : ℝ) ≤ 6 * bb N R x := by
    intro x
    rw [hK]
    by_cases h0 : hv N R x = ∅
    · rw [if_pos h0, Finset.card_singleton]
      have := bb_isolated N R x hnn h0
      push_cast
      linarith
    · rw [if_neg h0]
      by_cases h2 : 2 ≤ (hv N R x).card
      · rw [if_pos h2]
        have h3 := bb_multi N R x h2
        have h4 : ((insert x (hv N R x)).card : ℝ) ≤ ((hv N R x).card : ℝ) + 1 := by
          exact_mod_cast Finset.card_insert_le x (hv N R x)
        linarith
      · rw [if_neg h2, Finset.card_empty]
        have := bb_nonneg N R x
        push_cast
        linarith
  obtain ⟨B, hB⟩ : ∃ B : Finset P, B = R.filter fun x => ¬ low x := ⟨_, rfl⟩
  have mB : ∀ x, x ∈ B ↔ x ∈ R ∧ ¬ low x := fun x => by rw [hB, Finset.mem_filter]
  have hcover : R ⊆ G ∪ (R.biUnion K ∪ (B ∪ B.image f)) := by
    intro x hx
    by_cases h0 : hv N R x = ∅
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, ?_⟩))
      rw [hK, if_pos h0]
      exact Finset.mem_singleton_self x
    by_cases h2 : 2 ≤ (hv N R x).card
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, ?_⟩))
      rw [hK, if_neg h0, if_pos h2]
      exact Finset.mem_insert_self x _
    have hpos := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show (hv N R x).card = 1 by omega)
    have hyR := hmem x y hy
    have hxy : x ∈ hv N R y := mem_hv.2 ⟨hx, by rw [hsym y x]; exact hyR.2⟩
    have hy0 : hv N R y ≠ ∅ := Finset.ne_empty_of_mem hxy
    by_cases h3 : 2 ≤ (hv N R y).card
    · refine Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨y, hyR.1, ?_⟩))
      rw [hK, if_neg hy0, if_pos h3]
      exact Finset.mem_insert_of_mem hxy
    have hpos' := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hy0)
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (hv N R y).card = 1 by omega)
    have hzx : hv N R y = {x} := by
      rw [hz] at hxy ⊢
      rw [Finset.mem_singleton.1 hxy]
    by_cases lx : low x
    · by_cases ly : low y
      · exact Finset.mem_union_left _ ((hG x).2 ⟨hx, y, hy, hzx, lx, ly⟩)
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_image.2 ⟨y, (mB y).2 ⟨hyR.1, ly⟩, hf y x hzx⟩
    · exact Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_left _ ((mB x).2 ⟨hx, lx⟩)))
  have c1 : R.card ≤ G.card + ((R.biUnion K).card + (B.card + B.card)) := by
    have u1 := Finset.card_le_card hcover
    have u2 := Finset.card_union_le G (R.biUnion K ∪ (B ∪ B.image f))
    have u3 := Finset.card_union_le (R.biUnion K) (B ∪ B.image f)
    have u4 := Finset.card_union_le B (B.image f)
    have u5 : (B.image f).card ≤ B.card := Finset.card_image_le
    omega
  have c2 : ((R.biUnion K).card : ℝ) ≤ 6 * ∑ x ∈ R, bb N R x := by
    have u1 : ((R.biUnion K).card : ℝ) ≤ ∑ x ∈ R, ((K x).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    rw [Finset.mul_sum]
    exact u1.trans (Finset.sum_le_sum fun x _ => hKc x)
  have c3 : (R.card : ℝ) ≤ 2 * (Q : ℝ) + (((R.biUnion K).card : ℝ) + ((B.card : ℝ) + B.card)) := by
    rw [hcard] at c1
    exact_mod_cast c1
  rw [← hB]
  linarith

/-- GAP 6 (arithmetic). Display (3) of the draft. `htot`: at most `s d` noncontact PAIRS, so degrees sum to at
most `2 s d`. Each non-`low` point has degree above `√d/2 - 1`; then
`1.99 - 720/4096 - 8/(64 (1 - 2/320)) > 1.68`. Uses `√d ≥ 64 s ≥ 320`. -/
theorem pair_count (s d p Q F bad : ℝ) (hs : 5 ≤ s) (hd : 4096 * s ^ 2 ≤ d)
    (hp : 1.99 * d ≤ p) (hF : F ≤ 120 * s ^ 2)
    (hbad : bad * (Real.sqrt d / 2 - 1) ≤ 2 * s * d)
    (hQ : p - 6 * F - 2 * bad ≤ 2 * Q) : 1.68 * d < 2 * Q := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt d := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have htt : t ^ 2 = d := by rw [ht]; exact Real.sq_sqrt hd0
  have hts : 64 * s ≤ t := by
    rw [ht]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  rw [← ht, ← htt] at hbad
  have ht0 : 0 < t := by linarith
  have hb : bad ≤ 10 / 159 * t ^ 2 := by
    by_contra hc
    have hc := not_le.1 hc
    have hbpos : 0 < bad := lt_of_le_of_lt (by positivity) hc
    have h1 : 159 / 320 * t ≤ t / 2 - 1 := by linarith
    have h2 : bad * (159 / 320 * t) ≤ bad * (t / 2 - 1) := mul_le_mul_of_nonneg_left h1 hbpos.le
    have h3 : 2 * s * t ^ 2 ≤ t / 32 * t ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
    have h4 : 10 / 159 * t ^ 2 * (159 / 320 * t) < bad * (159 / 320 * t) :=
      mul_lt_mul_of_pos_right hc (by positivity)
    have h5 : 10 / 159 * t ^ 2 * (159 / 320 * t) = t / 32 * t ^ 2 := by ring
    linarith
  rw [htt] at hb
  have hdpos : 0 < d := by rw [← htt]; positivity
  linarith

/-- Glue: Section 2 output implies an exact pair. Hypotheses `hR`, `hF` are the output of Section 2 (`q^4 = s^2`);
`hcard`, `hs`, `hd`, `htot` come from Theorem B (`|P| = 2d + j`, `j ≥ 4`, `s ≥ j + 1`). -/
theorem exact_pair_of_section2 {d s : ℕ} (X : P → EuclideanSpace ℝ (Fin d))
    (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) (hcard : 2 * d + 2 ≤ Fintype.card P)
    (hs : 5 ≤ s) (hd : 4096 * s ^ 2 ≤ d)
    (htot : ∑ x, deg (noncontact X) x ≤ 2 * (s * d))
    (R : Finset P) (hR : (1.99 : ℝ) * d ≤ R.card)
    (hF : frob (noncontact X) R ≤ 120 * (s : ℝ) ^ 2) :
    ∃ x y, x ≠ y ∧ (deg (noncontact X) x : ℝ) + 1 ≤ Real.sqrt d / 2 ∧
      (deg (noncontact X) y : ℝ) + 1 ≤ Real.sqrt d / 2 ∧ ‖X x - X y‖ ^ 2 = 2 := by
  classical
  have hsym : ∀ x y, noncontact X x y = noncontact X y x := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy]
    · simp only [noncontact, if_neg hxy, if_neg (Ne.symm hxy), norm_sub_rev (X x) (X y)]
  have hdiag : ∀ x, noncontact X x x = 0 := fun x => if_pos rfl
  have hnn : ∀ x y, 0 ≤ noncontact X x y := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy, hdiag]
    · simp only [noncontact, if_neg hxy]
      have := one_le_pow₀ (hsep x y hxy) (n := 2)
      linarith
  have hd1 : 320 ^ 2 ≤ d := by nlinarith
  have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hd' : 4096 * (s : ℝ) ^ 2 ≤ d := by exact_mod_cast hd
  obtain ⟨Q, e, he, hheavy, hlow, hcount⟩ := exists_pairs (noncontact X) R
    (fun x => (deg (noncontact X) x : ℝ) + 1 ≤ Real.sqrt d / 2) hsym hdiag hnn
  have hb := (sum_bb_le_frob (noncontact X) R hsym hnn).trans hF
  have hbad : ((R.filter fun x => ¬ (deg (noncontact X) x : ℝ) + 1 ≤ Real.sqrt d / 2).card : ℝ) *
      (Real.sqrt d / 2 - 1) ≤ 2 * s * d := by
    have h1 := Finset.card_nsmul_le_sum
      (R.filter fun x => ¬ (deg (noncontact X) x : ℝ) + 1 ≤ Real.sqrt d / 2)
      (fun x => (deg (noncontact X) x : ℝ)) (Real.sqrt d / 2 - 1)
      (fun x hx => by
        have := not_le.1 (Finset.mem_filter.1 hx).2
        linarith)
    rw [nsmul_eq_mul] at h1
    have h2 : ∑ x ∈ R.filter (fun x => ¬ (deg (noncontact X) x : ℝ) + 1 ≤ Real.sqrt d / 2),
        (deg (noncontact X) x : ℝ) ≤ ∑ x, (deg (noncontact X) x : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => Nat.cast_nonneg _
    have h3 : ∑ x, (deg (noncontact X) x : ℝ) ≤ 2 * (s * d) := by exact_mod_cast htot
    linarith
  have hQ := pair_count s d R.card Q _ _ hs' hd' hR hb hbad hcount
  obtain ⟨i, hi⟩ := ContactSection1.section4_points_of_pairs hd1 X hsep hcard e he hheavy hlow
    (by rw [Fintype.card_fin]; exact hQ)
  exact ⟨e (i, false), e (i, true),
    fun H => Bool.false_ne_true (congrArg Prod.snd (he H)), hlow _, hlow _, hi⟩

end ContactSection3

#print axioms ContactSection3.sum_bb_le_frob
#print axioms ContactSection3.bb_nonneg
#print axioms ContactSection3.bb_isolated
#print axioms ContactSection3.bb_multi
#print axioms ContactSection3.split_involution
#print axioms ContactSection3.exists_pairs
#print axioms ContactSection3.pair_count
#print axioms ContactSection3.exact_pair_of_section2
