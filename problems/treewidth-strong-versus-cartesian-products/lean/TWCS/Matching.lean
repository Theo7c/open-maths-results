import TWCS.Entropy

/-! The four-variable part of Lemma 2. The prescribed pairs form the 4-cycle `x - y - w - z - x`. -/

open Finset Real

namespace TWCS

local notation "η" => Real.negMulLog

variable {X Y Z W : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

/-- Same marginals on the pairs `(x,y)`, `(y,w)`, `(z,w)`, `(x,z)`. -/
def SameMarg (p q : X → Y → Z → W → ℝ) : Prop :=
  (∀ x y, ∑ z, ∑ w, q x y z w = ∑ z, ∑ w, p x y z w) ∧
  (∀ y w, ∑ x, ∑ z, q x y z w = ∑ x, ∑ z, p x y z w) ∧
  (∀ z w, ∑ x, ∑ y, q x y z w = ∑ x, ∑ y, p x y z w) ∧
  (∀ x z, ∑ y, ∑ w, q x y z w = ∑ y, ∑ w, p x y z w)

omit [Fintype X] in
theorem sum_rot (f : Y → Z → W → ℝ) : ∑ y, ∑ z, ∑ w, f y z w = ∑ w, ∑ y, ∑ z, f y z w := by
  rw [sum_comm (s := (univ : Finset W))]
  exact sum_congr rfl fun y _ => sum_comm

/-- Resampling `y` and `z` independently given `(x,w)`. -/
theorem resample (p : X → Y → Z → W → ℝ) (hp : ∀ x y z w, 0 ≤ p x y z w) :
    ∃ q : X → Y → Z → W → ℝ, (∀ x y z w, 0 ≤ q x y z w) ∧ SameMarg p q ∧
      ∑ x, ∑ y, ∑ z, ∑ w, η (q x y z w) =
        ∑ x, ∑ w, (∑ y, η (∑ z, p x y z w) + ∑ z, η (∑ y, p x y z w) - η (∑ y, ∑ z, p x y z w)) := by
  set r : X → W → Y → ℝ := fun x w y => ∑ z, p x y z w with hr
  set c : X → W → Z → ℝ := fun x w z => ∑ y, p x y z w with hc
  set t : X → W → ℝ := fun x w => ∑ y, ∑ z, p x y z w with ht
  have hr0 : ∀ x w y, 0 ≤ r x w y := fun x w y => sum_nonneg fun _ _ => hp _ _ _ _
  have hc0 : ∀ x w z, 0 ≤ c x w z := fun x w z => sum_nonneg fun _ _ => hp _ _ _ _
  have hrt : ∀ x w, ∑ y, r x w y = t x w := fun _ _ => rfl
  have hct : ∀ x w, ∑ z, c x w z = t x w := fun x w => by simp only [hc, ht]; rw [sum_comm]
  have ht0 : ∀ x w, 0 ≤ t x w := fun x w => sum_nonneg fun y _ => hr0 x w y
  have hr1 : ∀ x w y, t x w = 0 → r x w y = 0 := fun x w y h =>
    (sum_eq_zero_iff_of_nonneg fun a _ => hr0 x w a).1 ((hrt x w).trans h) y (mem_univ y)
  have hc1 : ∀ x w z, t x w = 0 → c x w z = 0 := fun x w z h =>
    (sum_eq_zero_iff_of_nonneg fun a _ => hc0 x w a).1 ((hct x w).trans h) z (mem_univ z)
  have qz : ∀ x y w, ∑ z, r x w y * c x w z / t x w = ∑ z, p x y z w := by
    intro x y w
    rw [← sum_div, ← mul_sum, hct]
    by_cases h : t x w = 0
    · rw [h, div_zero]; exact (hr1 x w y h).symm
    · rw [mul_div_cancel_right₀ _ h]
  have qy : ∀ x z w, ∑ y, r x w y * c x w z / t x w = ∑ y, p x y z w := by
    intro x z w
    rw [← sum_div, ← sum_mul, hrt]
    by_cases h : t x w = 0
    · rw [h, div_zero]; exact (hc1 x w z h).symm
    · rw [mul_div_cancel_left₀ _ h]
  refine ⟨fun x y z w => r x w y * c x w z / t x w, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y z w
    have := hr0 x w y; have := hc0 x w z; have := ht0 x w; positivity
  · intro x y
    rw [sum_comm, sum_comm (f := fun z w => p x y z w)]
    exact sum_congr rfl fun w _ => qz x y w
  · intro y w
    exact sum_congr rfl fun x _ => qz x y w
  · intro z w
    exact sum_congr rfl fun x _ => qy x z w
  · intro x z
    rw [sum_comm, sum_comm (f := fun y w => p x y z w)]
    exact sum_congr rfl fun w _ => qy x z w
  · refine sum_congr rfl fun x _ => ?_
    rw [sum_rot]
    exact sum_congr rfl fun w _ => ent_indep _ _ _ (hr0 x w) (hc0 x w) (hrt x w) (hct x w)

theorem exists_max (p : X → Y → Z → W → ℝ) (hp : ∀ x y z w, 0 ≤ p x y z w) :
    ∃ q : X → Y → Z → W → ℝ, (∀ x y z w, 0 ≤ q x y z w) ∧ SameMarg p q ∧
      ∀ q' : X → Y → Z → W → ℝ, (∀ x y z w, 0 ≤ q' x y z w) → SameMarg p q' →
        ∑ x, ∑ y, ∑ z, ∑ w, η (q' x y z w) ≤ ∑ x, ∑ y, ∑ z, ∑ w, η (q x y z w) := by
  let K : Set (X → Y → Z → W → ℝ) := {q | (∀ x y z w, 0 ≤ q x y z w) ∧ SameMarg p q}
  have hcl : IsClosed K := by
    have e : K = {q | ∀ x y z w, 0 ≤ q x y z w} ∩ ({q | ∀ x y, ∑ z, ∑ w, q x y z w = ∑ z, ∑ w, p x y z w} ∩
        ({q | ∀ y w, ∑ x, ∑ z, q x y z w = ∑ x, ∑ z, p x y z w} ∩
        ({q | ∀ z w, ∑ x, ∑ y, q x y z w = ∑ x, ∑ y, p x y z w} ∩
        {q | ∀ x z, ∑ y, ∑ w, q x y z w = ∑ y, ∑ w, p x y z w}))) := rfl
    rw [e]
    simp only [Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
        isClosed_iInter fun w => isClosed_le (by fun_prop) (by fun_prop)
    all_goals
      exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : K ⊆ Set.Icc 0 (fun x y _ _ => ∑ z, ∑ w, p x y z w) := by
    rintro q ⟨h0, h1, -⟩
    refine ⟨h0, fun x y z w => ?_⟩
    change q x y z w ≤ ∑ z, ∑ w, p x y z w
    rw [← h1 x y]
    exact (single_le_sum (f := fun w => q x y z w) (fun w _ => h0 x y z w) (mem_univ w)).trans
      (single_le_sum (f := fun z => ∑ w, q x y z w)
        (fun z _ => sum_nonneg fun w _ => h0 x y z w) (mem_univ z))
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset hcl hsub
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨p, hp, by simp [SameMarg]⟩
    (f := fun q => ∑ x, ∑ y, ∑ z, ∑ w, η (q x y z w)) (Continuous.continuousOn (by
      refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun w _ => ?_
      exact Real.continuous_negMulLog.comp (by fun_prop)))
  exact ⟨q, hq.1, hq.2, fun q' h1 h2 => hmax ⟨h1, h2⟩⟩

/-- The inequality `H(x,w) + H(y,z) ≥ H(x,y) + H(z,w)` for some weight with the given marginals. -/
theorem exists_ineq (p : X → Y → Z → W → ℝ) (hp : ∀ x y z w, 0 ≤ p x y z w) :
    ∃ q : X → Y → Z → W → ℝ, (∀ x y z w, 0 ≤ q x y z w) ∧ SameMarg p q ∧
      ∑ x, ∑ y, η (∑ z, ∑ w, q x y z w) + ∑ z, ∑ w, η (∑ x, ∑ y, q x y z w) ≤
      ∑ x, ∑ w, η (∑ y, ∑ z, q x y z w) + ∑ y, ∑ z, η (∑ x, ∑ w, q x y z w) := by
  obtain ⟨q, h0, hm, hmax⟩ := exists_max p hp
  refine ⟨q, h0, hm, ?_⟩
  obtain ⟨a, a0, am, ae⟩ := resample q h0
  have A := hmax a a0 ⟨fun x y => (am.1 x y).trans (hm.1 x y), fun x y => (am.2.1 x y).trans (hm.2.1 x y),
    fun x y => (am.2.2.1 x y).trans (hm.2.2.1 x y), fun x y => (am.2.2.2 x y).trans (hm.2.2.2 x y)⟩
  rw [ae] at A
  obtain ⟨b, b0, bm, be⟩ := resample (fun y x w z => q x y z w) (fun y x w z => h0 x y z w)
  have B := hmax (fun x y z w => b y x w z) (fun x y z w => b0 y x w z)
    ⟨fun x y => by rw [← hm.1 x y, sum_comm, bm.1 y x, sum_comm],
     fun y w => by rw [← hm.2.1 y w]; exact bm.2.2.2 y w,
     fun z w => by rw [← hm.2.2.1 z w, sum_comm, bm.2.2.1 w z, sum_comm],
     fun x z => by rw [← hm.2.2.2 x z]; exact bm.2.1 x z⟩
  have be' : ∑ x, ∑ y, ∑ z, ∑ w, η (b y x w z) = ∑ y, ∑ x, ∑ w, ∑ z, η (b y x w z) := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_comm
  rw [be', be] at B
  have C := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) =>
    ent_sub (fun z w => q x y z w) (fun z w => h0 x y z w)
  have D := sum_le_sum fun z (_ : z ∈ univ) => sum_le_sum fun w (_ : w ∈ univ) =>
    ent_sub (fun x y => q x y z w) (fun x y => h0 x y z w)
  simp only [sum_add_distrib, sum_sub_distrib] at A B C D
  have e1 : ∑ z, ∑ w, ∑ x, ∑ y, η (q x y z w) = ∑ x, ∑ y, ∑ z, ∑ w, η (q x y z w) := by
    rw [sum_rot (fun z w x => ∑ y, η (q x y z w))]
    exact sum_congr rfl fun x _ => sum_rot (fun z w y => η (q x y z w))
  have e2 : ∑ x, ∑ y, ∑ w, η (∑ z, q x y z w) = ∑ x, ∑ w, ∑ y, η (∑ z, q x y z w) :=
    sum_congr rfl fun x _ => sum_comm
  have e3 : ∑ x, ∑ y, ∑ z, η (∑ w, q x y z w) = ∑ y, ∑ z, ∑ x, η (∑ w, q x y z w) :=
    (sum_rot (fun y z x => η (∑ w, q x y z w))).symm
  have e4 : ∑ z, ∑ w, ∑ x, η (∑ y, q x y z w) = ∑ x, ∑ w, ∑ z, η (∑ y, q x y z w) := by
    rw [sum_rot]; exact sum_congr rfl fun x _ => sum_comm
  have e5 : ∑ z, ∑ w, ∑ y, η (∑ x, q x y z w) = ∑ y, ∑ z, ∑ w, η (∑ x, q x y z w) := sum_rot _
  rw [e1, e4, e5] at D
  rw [e2, e3] at C
  linarith

/-- Entropy bound by the size of the support, unnormalised, in the case that is used. -/
theorem sum_ent_le {A : Type*} [Fintype A] (q : A → ℝ) (h0 : ∀ a, 0 ≤ q a) (S : Finset A)
    (hS : ∀ a, a ∉ S → q a = 0) (m n : ℝ) (hm : 0 < m) (hn : 0 < n) (hSn : (#S : ℝ) ≤ n)
    (ht : ∑ a, q a = m) : ∑ a, η (q a) ≤ -(m * log (m / n)) := by
  have hmn : 0 < m / n := by positivity
  have h1 : ∑ a, η (q a) = ∑ a ∈ S, η (q a) :=
    (sum_subset (subset_univ S) fun a _ ha => by simp [hS a ha]).symm
  have h2 : ∑ a ∈ S, q a = m := by
    rw [← ht]; exact sum_subset (subset_univ S) fun a _ ha => hS a ha
  have key : ∀ a ∈ S, η (q a) ≤ m / n - q a - q a * log (m / n) := by
    intro a _
    rcases (h0 a).eq_or_lt with h | h
    · rw [← h]; simp; exact hmn.le
    · have h4 := Real.log_le_sub_one_of_pos (x := m / n / q a) (by positivity)
      rw [Real.log_div hmn.ne' h.ne'] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 h.le
      have h6 : q a * (m / n / q a - 1) = m / n - q a := by field_simp
      rw [h6] at h5
      simp only [Real.negMulLog]
      linarith
  rw [h1]
  refine (sum_le_sum key).trans ?_
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, h2, sum_const, nsmul_eq_mul]
  have : (#S : ℝ) * (m / n) ≤ m := by
    calc (#S : ℝ) * (m / n) ≤ n * (m / n) := by gcongr
      _ = m := by field_simp
  linarith

theorem pull (f : X → Y → Z → ℝ) : ∑ x, ∑ y, ∑ z, f x y z = ∑ z, ∑ x, ∑ y, f x y z := sum_rot f

/-- Lemma 2, abstract form. -/
theorem matching_le {I : Type*} [Fintype I] (fx : I → X) (fy : I → Y) (fz : I → Z) (fw : I → W)
    (h1 : ∀ i j, fx i = fx j → fy i = fy j → i = j) (h2 : ∀ i j, fz i = fz j → fw i = fw j → i = j)
    (S₁ : Finset (X × W)) (S₂ : Finset (Y × Z)) (n : ℕ) (hS₁ : #S₁ ≤ n) (hS₂ : #S₂ ≤ n)
    (H : ∀ x y z w, (∃ i, fx i = x ∧ fy i = y) → (∃ i, fz i = z ∧ fw i = w) → (∃ i, fx i = x ∧ fz i = z) →
      (∃ i, fy i = y ∧ fw i = w) → (x, w) ∈ S₁ ∧ (y, z) ∈ S₂) :
    Fintype.card I ≤ n := by
  classical
  by_cases hI : IsEmpty I
  · simp
  rw [not_isEmpty_iff] at hI
  obtain ⟨i0⟩ := hI
  let p : X → Y → Z → W → ℝ := fun x y z w => ∑ i, (if fx i = x then 1 else 0) *
    ((if fy i = y then 1 else 0) * ((if fz i = z then 1 else 0) * (if fw i = w then (1:ℝ) else 0)))
  have hp : ∀ x y z w, 0 ≤ p x y z w := fun x y z w => sum_nonneg fun i _ => by positivity
  have pxy : ∀ x y, ∑ z, ∑ w, p x y z w = ∑ i, if fx i = x ∧ fy i = y then (1:ℝ) else 0 := by
    intro x y; simp only [p]; rw [pull]; refine sum_congr rfl fun i _ => ?_
    simp [ite_and]; try split_ifs <;> rfl
  have pyw : ∀ y w, ∑ x, ∑ z, p x y z w = ∑ i, if fy i = y ∧ fw i = w then (1:ℝ) else 0 := by
    intro y w; simp only [p]; rw [pull]; refine sum_congr rfl fun i _ => ?_
    simp [ite_and]; try split_ifs <;> rfl
  have pzw : ∀ z w, ∑ x, ∑ y, p x y z w = ∑ i, if fz i = z ∧ fw i = w then (1:ℝ) else 0 := by
    intro z w; simp only [p]; rw [pull]; refine sum_congr rfl fun i _ => ?_
    simp [ite_and]; try split_ifs <;> rfl
  have pxz : ∀ x z, ∑ y, ∑ w, p x y z w = ∑ i, if fx i = x ∧ fz i = z then (1:ℝ) else 0 := by
    intro x z; simp only [p]; rw [pull]; refine sum_congr rfl fun i _ => ?_
    simp [ite_and]; try split_ifs <;> rfl
  obtain ⟨q, q0, ⟨mxy, myw, mzw, mxz⟩, hq⟩ := exists_ineq p hp
  have ex : ∀ (P : I → Prop) [DecidablePred P], 0 < ∑ i, (if P i then (1:ℝ) else 0) → ∃ i, P i := by
    intro P _ h
    by_contra hc
    push Not at hc
    simp [hc] at h
  -- support
  have supp : ∀ x y z w, 0 < q x y z w → (x, w) ∈ S₁ ∧ (y, z) ∈ S₂ := by
    intro x y z w h
    apply H
    · apply ex; rw [← pxy, ← mxy]
      exact h.trans_le ((single_le_sum (f := fun w => q x y z w) (fun _ _ => q0 _ _ _ _) (mem_univ w)).trans
        (single_le_sum (f := fun z => ∑ w, q x y z w) (fun _ _ => sum_nonneg fun _ _ => q0 _ _ _ _) (mem_univ z)))
    · apply ex; rw [← pzw, ← mzw]
      exact h.trans_le ((single_le_sum (f := fun y => q x y z w) (fun _ _ => q0 _ _ _ _) (mem_univ y)).trans
        (single_le_sum (f := fun x => ∑ y, q x y z w) (fun _ _ => sum_nonneg fun _ _ => q0 _ _ _ _) (mem_univ x)))
    · apply ex; rw [← pxz, ← mxz]
      exact h.trans_le ((single_le_sum (f := fun w => q x y z w) (fun _ _ => q0 _ _ _ _) (mem_univ w)).trans
        (single_le_sum (f := fun y => ∑ w, q x y z w) (fun _ _ => sum_nonneg fun _ _ => q0 _ _ _ _) (mem_univ y)))
    · apply ex; rw [← pyw, ← myw]
      exact h.trans_le ((single_le_sum (f := fun z => q x y z w) (fun _ _ => q0 _ _ _ _) (mem_univ z)).trans
        (single_le_sum (f := fun x => ∑ z, q x y z w) (fun _ _ => sum_nonneg fun _ _ => q0 _ _ _ _) (mem_univ x)))
  -- the two prescribed uniform marginals have entropy zero
  have zero : ∀ (P : I → Prop) [DecidablePred P], (∀ i j, P i → P j → i = j) →
      η (∑ i, (if P i then (1:ℝ) else 0)) = 0 := by
    intro P _ hP
    by_cases h : ∃ i, P i
    · obtain ⟨i, hi⟩ := h
      have : ∀ j, (if P j then (1:ℝ) else 0) = if j = i then 1 else 0 := by
        intro j
        by_cases hj : j = i
        · simp [hj, hi]
        · rw [if_neg hj, if_neg fun h => hj (hP j i h hi)]
      simp [this]
    · push Not at h
      simp [h]
  have z1 : ∑ x, ∑ y, η (∑ z, ∑ w, q x y z w) = 0 := sum_eq_zero fun x _ => sum_eq_zero fun y _ => by
    rw [mxy, pxy]
    exact zero _ fun i j hi hj => h1 i j (hi.1.trans hj.1.symm) (hi.2.trans hj.2.symm)
  have z2 : ∑ z, ∑ w, η (∑ x, ∑ y, q x y z w) = 0 := sum_eq_zero fun x _ => sum_eq_zero fun y _ => by
    rw [mzw, pzw]
    exact zero _ fun i j hi hj => h2 i j (hi.1.trans hj.1.symm) (hi.2.trans hj.2.symm)
  rw [z1, z2] at hq
  have tot : ∑ x, ∑ y, ∑ z, ∑ w, q x y z w = Fintype.card I := by
    simp_rw [mxy, pxy]
    rw [pull]
    simp [ite_and]
  have mpos : (0:ℝ) < Fintype.card I := by
    have : 0 < Fintype.card I := Fintype.card_pos_iff.2 ⟨i0⟩
    exact_mod_cast this
  have npos : (0:ℝ) < n := by
    have := (H (fx i0) (fy i0) (fz i0) (fw i0) ⟨i0, rfl, rfl⟩ ⟨i0, rfl, rfl⟩ ⟨i0, rfl, rfl⟩ ⟨i0, rfl, rfl⟩).1
    have h : 0 < #S₁ := card_pos.2 ⟨_, this⟩
    exact_mod_cast h.trans_le hS₁
  have b1 := sum_ent_le (fun a : X × W => ∑ y, ∑ z, q a.1 y z a.2)
    (fun a => sum_nonneg fun _ _ => sum_nonneg fun _ _ => q0 _ _ _ _) S₁ (by
      rintro ⟨x, w⟩ ha
      refine sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
      by_contra h
      exact ha (supp x y z w ((q0 _ _ _ _).lt_of_ne' h)).1) (Fintype.card I) n mpos npos
      (by exact_mod_cast hS₁) (by
        rw [Fintype.sum_prod_type, ← tot]
        exact sum_congr rfl fun x _ => (sum_rot (fun y z w => q x y z w)).symm)
  have b2 := sum_ent_le (fun a : Y × Z => ∑ x, ∑ w, q x a.1 a.2 w)
    (fun a => sum_nonneg fun _ _ => sum_nonneg fun _ _ => q0 _ _ _ _) S₂ (by
      rintro ⟨y, z⟩ ha
      refine sum_eq_zero fun x _ => sum_eq_zero fun w _ => ?_
      by_contra h
      exact ha (supp x y z w ((q0 _ _ _ _).lt_of_ne' h)).2) (Fintype.card I) n mpos npos
      (by exact_mod_cast hS₂) (by
        rw [Fintype.sum_prod_type, ← tot]
        exact sum_rot (fun y z x => ∑ w, q x y z w))
  rw [Fintype.sum_prod_type] at b1 b2
  have h3 : (Fintype.card I : ℝ) * log (Fintype.card I / n) ≤ 0 := by
    simp only at b1 b2
    linarith
  have h4 : log ((Fintype.card I : ℝ) / n) ≤ 0 := by
    by_contra h
    push Not at h
    have := mul_pos mpos h
    linarith
  have h5 : (Fintype.card I : ℝ) / n ≤ 1 := by
    by_contra h
    push Not at h
    have := Real.log_pos h
    linarith
  rw [div_le_one npos] at h5
  exact_mod_cast h5

end TWCS
