import BLOCK.Basic
/-! Lemma 1 of the paper (the Key Lemma), in the form "with weak inequalities". -/
namespace BLOCK
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The support of a nonnegative vector. -/
noncomputable def supp (z : ι → ℝ) : Finset ι := Finset.univ.filter fun j => 0 < z j

lemma mem_supp {z : ι → ℝ} {j : ι} : j ∈ supp z ↔ 0 < z j := by simp [supp]

lemma sw_mem {γ : Finset ι} {w z : ι → ℝ} {i : ι} (h : i ∈ γ) : sw γ w z i = w i := by simp [sw, h]
lemma sw_not {γ : Finset ι} {w z : ι → ℝ} {i : ι} (h : i ∉ γ) : sw γ w z i = z i := by simp [sw, h]

/-- `NoBad n`: Lemma 1 for supports of fewer than `n` elements. -/
def NoBad (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : Prop :=
  ∀ (A : Matrix ι ι ℝ), B0 A → ∀ i, A i i < 0 → ∀ z : ι → ℝ, 0 ≤ z → z i = 0 →
    (∀ j, 0 < z j → (A *ᵥ z) j ≤ 0) → 0 < (A *ᵥ z) i → ¬ (supp z).card < n

/-- Step 1. -/
lemma step1 {n : ℕ} (ih : NoBad ι n) (A : Matrix ι ι ℝ) (hA : B0 A) (i : ι) (hi : A i i < 0)
    (z : ι → ℝ) (hz : 0 ≤ z) (hzi : z i = 0) (hw : ∀ j, 0 < z j → (A *ᵥ z) j ≤ 0)
    (hwi : 0 < (A *ᵥ z) i) (hn : (supp z).card = n) :
    ∃ k ∈ supp z, ∃ y : ι → ℝ, (∀ j ∈ supp z, 0 < y j) ∧ (∀ j ∉ supp z, y j = 0) ∧
      (A *ᵥ y) k = -1 ∧ (∀ j ∈ supp z, j ≠ k → (A *ᵥ y) j = 0) ∧ 0 < (A *ᵥ y) i := by
  set β := supp z with hβ
  have hu : IsUnit (Dr β A).det := isUnit_iff_ne_zero.2 (by rw [det_Dr]; exact hA.1 _)
  have hoff : ∀ j ∉ β, z j = 0 := fun j hj =>
    le_antisymm (not_lt.1 fun h => hj (mem_supp.2 h)) (hz j)
  set G := A * (Dr β A)⁻¹ with hG
  have hGz : G *ᵥ (sw β (A *ᵥ z) z) = A *ᵥ z := by
    rw [← Dr_mulVec, mulVec_mulVec, hG, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hk : ∃ k, 0 < G i k * sw β (A *ᵥ z) z k := by
    by_contra hc
    push Not at hc
    have : (G *ᵥ (sw β (A *ᵥ z) z)) i ≤ 0 := Finset.sum_nonpos fun k _ => hc k
    rw [hGz] at this
    linarith
  obtain ⟨k, hk⟩ := hk
  have hkβ : k ∈ β := by
    by_contra h
    rw [sw_not h, hoff k h, mul_zero] at hk
    exact lt_irrefl _ hk
  rw [sw_mem hkβ] at hk
  have hGk : G i k < 0 := by
    have := hw k (mem_supp.1 hkβ)
    by_contra h
    push Not at h
    nlinarith [mul_nonneg h (neg_nonneg.2 this)]
  set y := (Dr β A)⁻¹ *ᵥ (-(Pi.single k 1 : ι → ℝ)) with hy
  have hDy : sw β (A *ᵥ y) y = -(Pi.single k 1 : ι → ℝ) := by
    rw [← Dr_mulVec, hy, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hyoff : ∀ j ∉ β, y j = 0 := by
    intro j hj
    have := congrFun hDy j
    rw [sw_not hj] at this
    have hjk : j ≠ k := by rintro rfl; exact hj hkβ
    simpa [hjk] using this
  have hyk : (A *ᵥ y) k = -1 := by
    have := congrFun hDy k
    rw [sw_mem hkβ] at this
    simpa using this
  have hyE : ∀ j ∈ β, j ≠ k → (A *ᵥ y) j = 0 := by
    intro j hj hjk
    have := congrFun hDy j
    rw [sw_mem hj] at this
    simpa [hjk] using this
  have hyi : 0 < (A *ᵥ y) i := by
    have : A *ᵥ y = G *ᵥ (-(Pi.single k 1 : ι → ℝ)) := by rw [hy, mulVec_mulVec]
    rw [this, mulVec_neg, mulVec_single_one]
    simpa using hGk
  refine ⟨k, hkβ, y, ?_, hyoff, hyk, hyE, hyi⟩
  by_contra hc
  push Not at hc
  obtain ⟨j0, hj0, hj0'⟩ := hc
  obtain ⟨m, hm, hmin⟩ := (β.filter fun j => y j ≤ 0).exists_min_image
    (fun j => z j / (z j - y j)) ⟨j0, Finset.mem_filter.2 ⟨hj0, hj0'⟩⟩
  rw [Finset.mem_filter] at hm
  set t := z m / (z m - y m) with ht
  have hzm := mem_supp.1 hm.1
  have hd : 0 < z m - y m := by linarith [hm.2]
  have ht0 : 0 < t := div_pos hzm hd
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hd]; linarith [hm.2]
  set x : ι → ℝ := (1 - t) • z + t • y with hx
  have hxj : ∀ j, x j = (1 - t) * z j + t * y j := fun j => by simp [hx]
  have hAx : ∀ j, (A *ᵥ x) j = (1 - t) * (A *ᵥ z) j + t * (A *ᵥ y) j := fun j => by
    simp [hx, mulVec_add, mulVec_smul]
  have hxm : x m = 0 := by
    rw [hxj, ht]; field_simp; ring
  have hxoff : ∀ j ∉ β, x j = 0 := fun j hj => by rw [hxj, hoff j hj, hyoff j hj]; ring
  have hx0 : 0 ≤ x := by
    intro j
    by_cases hj : j ∈ β
    · have hzj := mem_supp.1 hj
      rw [Pi.zero_apply, hxj]
      by_cases hyj : y j ≤ 0
      · have h1 := hmin j (Finset.mem_filter.2 ⟨hj, hyj⟩)
        have h2 : 0 < z j - y j := by linarith
        have h3 : t ≤ z j / (z j - y j) := h1
        rw [le_div_iff₀ h2] at h3
        linarith
      · push Not at hyj
        have := mul_nonneg (sub_nonneg.2 ht1) hzj.le
        have := mul_pos ht0 hyj
        linarith
    · rw [hxoff j hj]; exact le_refl _
  have hxβ : supp x ⊂ β := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨m, hm.1, by rw [mem_supp, hxm]; exact lt_irrefl _⟩
    · intro j hj
      by_contra h
      rw [mem_supp, hxoff j h] at hj
      exact lt_irrefl _ hj
  have hiβ : i ∉ β := by rw [hβ, mem_supp, hzi]; exact lt_irrefl _
  refine ih A hA i hi x hx0 (hxoff i hiβ) ?_ ?_ (hn ▸ Finset.card_lt_card hxβ)
  · intro j hj
    have hjβ := hxβ.1 (mem_supp.2 hj)
    rw [hAx]
    have h1 := hw j (mem_supp.1 hjβ)
    have h2 : (A *ᵥ y) j ≤ 0 := by
      by_cases hjk : j = k
      · rw [hjk, hyk]; norm_num
      · rw [hyE j hjβ hjk]
    have := mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 h1)
    have := mul_nonneg ht0.le (neg_nonneg.2 h2)
    linarith
  · rw [hAx]
    have := mul_nonneg (sub_nonneg.2 ht1) hwi.le
    have := mul_pos ht0 hyi
    linarith

/-- Steps 2 and 3. -/
lemma step23 {n : ℕ} (ih : NoBad ι n) (A : Matrix ι ι ℝ) (hA : B0 A) (i : ι) (hi : A i i < 0)
    (β : Finset ι) (hn : β.card = n) (hiβ : i ∉ β) (k : ι) (hk : k ∈ β) (y : ι → ℝ)
    (hy : ∀ j ∈ β, 0 < y j) (hoff : ∀ j ∉ β, y j = 0) (hyk : (A *ᵥ y) k = -1)
    (hyE : ∀ j ∈ β, j ≠ k → (A *ᵥ y) j = 0) (hyi : 0 < (A *ᵥ y) i) : False := by
  have hik : i ≠ k := by rintro rfl; exact hiβ hk
  set v := A *ᵥ y with hv
  have hvβ : ∀ j ∈ β, v j ≤ 0 := by
    intro j hj
    by_cases hjk : j = k
    · rw [hjk, hyk]; norm_num
    · rw [hyE j hj hjk]
  -- smaller supports after exchanging one `e ∈ E`
  have small : ∀ e ∈ β, e ≠ k → ∀ a, (ppt A {e}) a a < 0 → (a = e ∨ a = i) → False := by
    intro e he hek a ha hae
    have hie : i ≠ e := by rintro rfl; exact hiβ he
    have hne : pminor A {e} ≠ 0 := hA.1 _
    have hs := ppt_sw A {e} hne y
    rw [← hv] at hs
    have z0 : ∀ j, sw {e} v y j = if j = e then 0 else y j := by
      intro j; by_cases h : j = e
      · subst h; rw [sw_mem (by simp), hyE j he hek]; simp
      · rw [sw_not (by simpa using h)]; simp [h]
    have sub : ∀ j, 0 < sw {e} v y j → j ∈ β ∧ j ≠ e := by
      intro j hj
      rw [z0] at hj
      by_cases h : j = e
      · simp [h] at hj
      · refine ⟨?_, h⟩
        by_contra hjβ
        simp [h, hoff j hjβ] at hj
    refine ih _ (hA.ppt {e}) a ha (sw {e} v y) ?_ ?_ ?_ ?_ ?_
    · intro j
      rw [z0, Pi.zero_apply]
      by_cases h : j = e
      · simp [h]
      · simp only [h, ite_false]
        by_cases hj : j ∈ β
        · exact (hy j hj).le
        · rw [hoff j hj]
    · rcases hae with rfl | rfl
      · simp [z0]
      · simp [z0, hie, hoff a hiβ]
    · intro j hj
      obtain ⟨h1, h2⟩ := sub j hj
      rw [hs, sw_not (by simpa using h2)]
      exact hvβ j h1
    · rw [hs]
      rcases hae with rfl | rfl
      · rw [sw_mem (by simp)]; exact hy _ he
      · rw [sw_not (by simpa using hie)]; exact hyi
    · rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨e, he, by rw [mem_supp]; intro h; exact (sub e h).2 rfl⟩
      · intro j hj; exact (sub j (mem_supp.1 hj)).1
  have hAee : ∀ e ∈ β, e ≠ k → 0 < A e e := by
    intro e he hek
    have h0 := hA.1.diag e
    rcases lt_or_gt_of_ne h0 with h | h
    · exact (small e he hek e (by rw [ppt_single _ _ h0]; simpa [piv] using h) (Or.inl rfl)).elim
    · exact h
  set M := ppt A {i} with hM
  have hMB : B0 M := hA.ppt {i}
  have hMp : M = piv A i := ppt_single A i hi.ne
  have hMii : M i i < 0 := by rw [hMp]; simpa [piv] using hi
  have hMee : ∀ e ∈ β, e ≠ k → M e e < 0 := by
    intro e he hek
    have hie : i ≠ e := by rintro rfl; exact hiβ he
    have h0 := hAee e he hek
    have hN : 0 < ppt A {e} i i :=
      (lt_or_gt_of_ne ((hA.1.ppt {e}).diag i)).elim (fun h => (small e he hek i h (Or.inr rfl)).elim) id
    rw [ppt_single _ _ h0.ne'] at hN
    simp only [piv, hie, ite_false] at hN
    rw [hMp]
    simp only [piv, hie.symm, ite_false]
    have : A e e - A e i * A i e / A i i = A e e * (A i i - A i e * A e i / A e e) / A i i := by
      have a1 := hi.ne
      have a2 := h0.ne'
      field_simp
    rw [this]
    exact div_neg_of_pos_of_neg (mul_pos h0 hN) hi
  -- the index set `g = {i} ∪ E`
  have hMg : ∀ a, (a = i ∨ (a ∈ β ∧ a ≠ k)) → M a a < 0 := by
    rintro a (rfl | ⟨h1, h2⟩)
    · exact hMii
    · exact hMee a h1 h2
  set Y := sw {i} v y with hY
  have hMY : M *ᵥ Y = sw {i} y v := ppt_sw A {i} (hA.1 _) y
  have hYg : ∀ a, (a = i ∨ (a ∈ β ∧ a ≠ k)) → 0 < Y a := by
    rintro a (rfl | ⟨h1, h2⟩)
    · rw [hY, sw_mem (by simp)]; exact hyi
    · have : a ≠ i := by rintro rfl; exact hiβ h1
      rw [hY, sw_not (by simpa using this)]; exact hy a h1
  have hYk : 0 < Y k := by rw [hY, sw_not (by simpa using hik.symm)]; exact hy k hk
  have hY0 : ∀ a, a ≠ k → ¬ (a = i ∨ (a ∈ β ∧ a ≠ k)) → Y a = 0 := by
    intro a h1 h2
    push Not at h2
    have : a ∉ β := fun h => h1 (h2.2 h)
    rw [hY, sw_not (by simpa using h2.1)]; exact hoff a this
  have hMYg : ∀ a, (a = i ∨ (a ∈ β ∧ a ≠ k)) → (M *ᵥ Y) a = 0 := by
    rintro a (rfl | ⟨h1, h2⟩)
    · rw [hMY, sw_mem (by simp)]; exact hoff _ hiβ
    · have : a ≠ i := by rintro rfl; exact hiβ h1
      rw [hMY, sw_not (by simpa using this)]; exact hyE a h1 h2
  have hMYk : (M *ᵥ Y) k = -1 := by
    rw [hMY, sw_not (by simpa using hik.symm)]; exact hyk
  have hMgk : ∀ a, (a = i ∨ (a ∈ β ∧ a ≠ k)) → 0 < M a k := by
    intro a ha
    have hak : a ≠ k := by rcases ha with rfl | h; exacts [hik, h.2]
    have h0 := hMYg a ha
    rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h0
    have h1 : ∑ x ∈ Finset.univ.erase k, M a x * Y x < 0 := by
      apply Finset.sum_neg' 
      · intro b hb
        have hbk := Finset.ne_of_mem_erase hb
        by_cases hbg : (b = i ∨ (b ∈ β ∧ b ≠ k))
        · exact mul_nonpos_of_nonpos_of_nonneg (hMB.nonpos (hMg a ha) (hMg b hbg)) (hYg b hbg).le
        · rw [hY0 b hbk hbg, mul_zero]
      · exact ⟨a, Finset.mem_erase.2 ⟨hak, Finset.mem_univ _⟩,
          mul_neg_of_neg_of_pos (hMg a ha) (hYg a ha)⟩
    have h2 : 0 < M a k * Y k := by linarith
    exact pos_of_mul_pos_left h2 hYk.le
  have hMkk : 0 < M k k := by
    rcases lt_or_gt_of_ne (hMB.1.diag k) with h | h
    · have := hMB.nonpos hMii h
      have := hMgk i (Or.inl rfl)
      linarith
    · exact h
  set G := ppt M {k} with hG
  have hGB : B0 G := hMB.ppt {k}
  have hGp : G = piv M k := ppt_single M k hMkk.ne'
  have hGg : ∀ a, (a = i ∨ (a ∈ β ∧ a ≠ k)) → G a a < 0 := by
    intro a ha
    have hak : a ≠ k := by rcases ha with rfl | h; exacts [hik, h.2]
    rcases lt_or_gt_of_ne (hGB.1.diag a) with h | h
    · exact h
    · exfalso
      rw [hGp] at h
      simp only [piv, hak, ite_false] at h
      have haa := hMg a ha
      have hP : ppt M {a} = piv M a := ppt_single M a haa.ne
      have hPB := hMB.ppt {a}
      have p1 : ppt M {a} a a < 0 := by rw [hP]; simpa [piv] using haa
      have p2 : ppt M {a} k k < 0 := by
        rw [hP]; simp only [piv, hak.symm, ite_false]
        have : M k k - M k a * M a k / M a a = M k k * (M a a - M a k * M k a / M k k) / M a a := by
          have a1 := haa.ne
          have a2 := hMkk.ne'
          field_simp
        rw [this]
        exact div_neg_of_pos_of_neg (mul_pos hMkk h) haa
      have p3 := hPB.nonpos p1 p2
      rw [hP] at p3
      simp only [piv, hak.symm, ite_false, ite_true] at p3
      have := div_neg_of_pos_of_neg (hMgk a ha) haa
      linarith
  have hfin := congrFun (ppt_sw M {k} (hMB.1 _) Y) i
  rw [sw_not (by simpa using hik), hMYg i (Or.inl rfl), ← hG, mulVec, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k), sw_mem (by simp), hMYk] at hfin
  have h1 : ∑ x ∈ Finset.univ.erase k, G i x * sw {k} (M *ᵥ Y) Y x ≤ 0 := by
    apply Finset.sum_nonpos
    intro b hb
    have hbk := Finset.ne_of_mem_erase hb
    rw [sw_not (by simpa using hbk)]
    by_cases hbg : (b = i ∨ (b ∈ β ∧ b ≠ k))
    · exact mul_nonpos_of_nonpos_of_nonneg (hGB.nonpos (hGg i (Or.inl rfl)) (hGg b hbg)) (hYg b hbg).le
    · rw [hY0 b hbk hbg, mul_zero]
  have h2 : 0 < G i k := by
    rw [hGp]; simp only [piv, hik, ite_false, ite_true]
    exact div_pos (hMgk i (Or.inl rfl)) hMkk
  linarith

/-- **Lemma 1**: under (B0) with `A_ii < 0` there is no `z ≥ 0` with `z_i = 0`,
`(Az)_j ≤ 0` where `z_j > 0`, and `(Az)_i > 0`. -/
theorem key (A : Matrix ι ι ℝ) (hA : B0 A) (i : ι) (hi : A i i < 0) (z : ι → ℝ) (hz : 0 ≤ z)
    (hzi : z i = 0) (hw : ∀ j, 0 < z j → (A *ᵥ z) j ≤ 0) : (A *ᵥ z) i ≤ 0 := by
  have all : ∀ n, NoBad ι n := by
    intro n
    induction n with
    | zero => intro A _ i _ z _ _ _ _ h; exact Nat.not_lt_zero _ h
    | succ n ih =>
      intro A hA i hi z hz hzi hw hwi hc
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | h
      · exact ih A hA i hi z hz hzi hw hwi h
      · obtain ⟨k, hk, y, h1, h2, h3, h4, h5⟩ := step1 ih A hA i hi z hz hzi hw hwi h
        exact step23 ih A hA i hi _ h (by rw [mem_supp, hzi]; exact lt_irrefl _) k hk y h1 h2 h3 h4 h5
  by_contra h
  push Not at h
  exact all _ A hA i hi z hz hzi hw h (Nat.lt_succ_self _)
end BLOCK
