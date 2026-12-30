import PINKUSSTP.Defs

/-! Elementary facts about the two sign-change counts. -/

namespace PINKUSSTP

variable {n : ℕ} {x : Fin n → ℝ} {p : ℕ}

theorem Alternates.lt (h : Alternates x p) : p < n + 1 := by
  obtain ⟨f, hf, _⟩ := h
  have := Fintype.card_le_of_injective f hf.injective
  simp at this
  omega

theorem alternates_bdd (x : Fin n → ℝ) : BddAbove {p | Alternates x p} :=
  ⟨n, fun _ h => Nat.lt_succ_iff.mp h.lt⟩

theorem Alternates.le_Sminus (h : Alternates x p) : p ≤ Sminus x :=
  le_csSup (alternates_bdd x) h

theorem Sminus_le {b : ℕ} (h : ∀ p, Alternates x p → p ≤ b) : Sminus x ≤ b :=
  csSup_le' h

theorem Sminus_le_pred (x : Fin n → ℝ) : Sminus x ≤ n - 1 := by
  refine Sminus_le fun p ⟨f, hf, _⟩ => ?_
  have := Fintype.card_le_of_injective f hf.injective
  simp at this
  omega

theorem alternates_one {i j : Fin n} (hij : i < j) (h : x i * x j < 0) : Alternates x 1 := by
  refine ⟨![i, j], ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro a
    fin_cases a
    simpa using h

theorem alternates_two {i j l : Fin n} (hij : i < j) (hjl : j < l) (h1 : x i * x j < 0)
    (h2 : x j * x l < 0) : Alternates x 2 := by
  refine ⟨![i, j, l], ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
    exact hij.trans hjl
  · intro a
    fin_cases a
    · simpa using h1
    · simpa using h2

/-- A vector with fewer than two sign changes is of one sign, then of the other. -/
theorem split_of_Sminus_le_one (hx : x ≠ 0) (h : Sminus x ≤ 1) :
    ∃ (σ : ℝ) (q : ℕ) (i : Fin n), (σ = 1 ∨ σ = -1) ∧ IsFirst x i ∧ 0 < σ * x i ∧
      (∀ j : Fin n, j.val < q → 0 ≤ σ * x j) ∧ (∀ j : Fin n, q ≤ j.val → σ * x j ≤ 0) := by
  classical
  have hne : (Finset.univ.filter fun j => x j ≠ 0).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact ⟨j, by simpa using hj⟩
  set i := (Finset.univ.filter fun j => x j ≠ 0).min' hne with hi
  have hxi : x i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hfirst : IsFirst x i := by
    refine ⟨hxi, fun j hj => ?_⟩
    by_contra hc
    exact absurd (Finset.min'_le _ j (by simpa using hc)) (not_le.mpr hj)
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * x i := by
    rcases lt_or_gt_of_ne hxi with hl | hl
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have mul_neg' : ∀ a b : ℝ, 0 < σ * a → σ * b < 0 → a * b < 0 := by
    intro a b ha hb
    have := mul_neg_of_pos_of_neg ha hb
    calc a * b = (σ * a) * (σ * b) := by linear_combination (-(a * b)) * hσ2
      _ < 0 := this
  by_cases hall : ∀ j, 0 ≤ σ * x j
  · exact ⟨σ, n, i, hσ, hfirst, hpos, fun j _ => hall j, fun j hj => absurd j.isLt (by omega)⟩
  · push Not at hall
    have hne' : (Finset.univ.filter fun j => σ * x j < 0).Nonempty := by
      obtain ⟨j, hj⟩ := hall
      exact ⟨j, by simpa using hj⟩
    set q := (Finset.univ.filter fun j => σ * x j < 0).min' hne' with hq
    have hxq : σ * x q < 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne')).2
    have hiq : i < q := by
      rcases lt_trichotomy i q with h' | h' | h'
      · exact h'
      · rw [h'] at hpos; linarith
      · have := hfirst.2 q h'
        rw [this] at hxq; simp at hxq
    refine ⟨σ, q.val, i, hσ, hfirst, hpos, fun j hj => ?_, fun j hj => ?_⟩
    · by_contra hc
      push Not at hc
      have : q ≤ j := Finset.min'_le _ j (by simpa using hc)
      exact absurd (Fin.le_def.mp this) (by omega)
    · by_contra hc
      push Not at hc
      have hqj : q < j := by
        rcases lt_or_eq_of_le (Fin.le_def.mpr hj) with h' | h'
        · exact h'
        · rw [← h'] at hc; linarith
      have h1 : x i * x q < 0 := mul_neg' _ _ hpos hxq
      have h2 : x q * x j < 0 := by
        rw [mul_comm]; exact mul_neg' _ _ hc hxq
      exact absurd ((alternates_two hiq hqj h1 h2).le_Sminus.trans h) (by norm_num)

/-- A filling of a vector whose entries are positive multiples of one sign has no change. -/
theorem Splus_eq_zero [NeZero n] {w : Fin n → ℝ} {σ : ℝ} (h : ∀ i, 0 < σ * w i) :
    Splus w = 0 := by
  classical
  have hw : w ≠ 0 := by
    intro h0
    have := h 0
    simp [h0] at this
  rw [Splus, if_neg hw]
  refine Nat.le_zero.mp (csSup_le' ?_)
  rintro p ⟨s, hs, rfl⟩
  refine Sminus_le fun p ⟨f, _, ha⟩ => ?_
  by_contra hp
  have h01 := ha ⟨0, by omega⟩
  have key : ∀ i, 0 < σ * s i := by
    intro i
    have hwi : w i ≠ 0 := by
      intro h0; have := h i; rw [h0] at this; simp at this
    have h1 := mul_pos (h i) (hs.2 i hwi)
    have h2 : 0 < (σ * s i) * (w i * w i) := by
      calc (0:ℝ) < (σ * w i) * (s i * w i) := h1
        _ = (σ * s i) * (w i * w i) := by ring
    exact pos_of_mul_pos_left h2 (mul_self_nonneg _)
  have := mul_pos (key (f (Fin.castSucc ⟨0, by omega⟩))) (key (f (Fin.succ ⟨0, by omega⟩)))
  have : (σ * σ) * (s (f (Fin.castSucc ⟨0, by omega⟩)) * s (f (Fin.succ ⟨0, by omega⟩))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h01.le
  nlinarith

theorem Sminus_neg (x : Fin n → ℝ) : Sminus (-x) = Sminus x := by
  unfold Sminus Alternates
  simp

theorem Splus_neg (w : Fin n → ℝ) : Splus (-w) = Splus w := by
  classical
  unfold Splus
  have h : {p | ∃ s, IsFilling (-w) s ∧ Sminus s = p} = {p | ∃ s, IsFilling w s ∧ Sminus s = p} := by
    ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨-s, ⟨by simpa using hs.1, by simpa [IsFilling] using hs.2⟩, Sminus_neg s⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨-s, ⟨by simpa using hs.1, by simpa [IsFilling] using hs.2⟩, Sminus_neg s⟩
  rw [h]
  simp only [neg_eq_zero]

/-- A strictly increasing vector has `S⁺ ≤ 1`. -/
theorem Splus_le_one_of_strictMono {w : Fin n → ℝ} (hw : StrictMono w) (hn : 2 ≤ n) :
    Splus w ≤ 1 := by
  classical
  have h0 : w ≠ 0 := by
    intro h
    have := hw (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by simp [Fin.lt_def])
    simp [h] at this
  rw [Splus, if_neg h0]
  refine csSup_le' ?_
  rintro p ⟨s, hs, rfl⟩
  refine Sminus_le fun p ⟨f, hf, ha⟩ => ?_
  by_contra hp
  have h01 := ha ⟨0, by omega⟩
  have h12 := ha ⟨1, by omega⟩
  set a := f (Fin.castSucc ⟨0, by omega⟩) with hadef
  set b := f (Fin.succ ⟨0, by omega⟩) with hbdef
  set c := f (Fin.succ ⟨1, by omega⟩) with hcdef
  have hb' : f (Fin.castSucc ⟨1, by omega⟩) = b := by
    rw [hbdef]; congr 1
  rw [hb'] at h12
  have hab : a < b := hf (by simp [Fin.lt_def])
  have hbc : b < c := hf (by simp [Fin.lt_def])
  have nonneg : ∀ i, 0 < s i → 0 ≤ w i := by
    intro i hi
    by_contra hc
    push Not at hc
    have := hs.2 i hc.ne
    exact absurd this (not_lt.mpr (mul_neg_of_pos_of_neg hi hc).le)
  have nonpos : ∀ i, s i < 0 → w i ≤ 0 := by
    intro i hi
    by_contra hc
    push Not at hc
    have := hs.2 i hc.ne'
    exact absurd this (not_lt.mpr (mul_neg_of_neg_of_pos hi hc).le)
  rcases lt_or_gt_of_ne (hs.1 a) with ha' | ha'
  · have hbp : 0 < s b := by
      by_contra hc
      exact absurd h01 (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos ha'.le (not_lt.mp hc)))
    have hcn : s c < 0 := by
      by_contra hc
      exact absurd h12 (not_lt.mpr (mul_nonneg hbp.le (not_lt.mp hc)))
    linarith [hw hbc, nonneg b hbp, nonpos c hcn]
  · have hbn : s b < 0 := by
      by_contra hc
      exact absurd h01 (not_lt.mpr (mul_nonneg ha'.le (not_lt.mp hc)))
    linarith [hw hab, nonneg a ha', nonpos b hbn]

end PINKUSSTP
