import PINKUSSTP.Merge
import PINKUSSTP.Minors

/-! Two vectors (`k = 2`), `n = 4`, any `m ≥ 2`. -/

namespace PINKUSSTP

open Matrix

def X2 : Fin 2 → Fin 4 → ℝ := ![![1, 1, 0, 2], ![2, 0, 1, 1]]

/-- The rows of `Y` are equally spaced on the segment from `(1, 4)` to `(4, 1)`. -/
noncomputable def Y2 (m : ℕ) : Fin 2 → Fin (m + 2) → ℝ :=
  ![fun i => 1 + 3 * ((i : ℝ) / (m + 1)), fun i => 4 - 3 * ((i : ℝ) / (m + 1))]

theorem sumX2 (c : Fin 2 → ℝ) :
    ∑ j, c j • X2 j = ![c 0 + 2 * c 1, c 0, c 1, 2 * c 0 + c 1] := by
  ext i
  fin_cases i <;> simp [X2, Fin.sum_univ_two] <;> ring

theorem sumY2 (m : ℕ) (c : Fin 2 → ℝ) (i : Fin (m + 2)) :
    (∑ j, c j • Y2 m j) i =
      c 0 * (1 + 3 * ((i : ℝ) / (m + 1))) + c 1 * (4 - 3 * ((i : ℝ) / (m + 1))) := by
  simp [Y2, Fin.sum_univ_two]

theorem indep2 : LinearIndependent ℝ X2 := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  rw [sumX2] at h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp at h1 h2
  intro j
  fin_cases j <;> assumption

/-- Opposite signs of the two coefficients give two sign changes in `x`. -/
theorem two_changes (s t : ℝ) (hs : 0 < s) (ht : t < 0) :
    Alternates ![s + 2 * t, s, t, 2 * s + t] 2 := by
  by_cases h : 0 < 2 * s + t
  · refine alternates_two (i := 1) (j := 2) (l := 3) (by decide) (by decide) ?_ ?_
    · simpa using mul_neg_of_pos_of_neg hs ht
    · simpa using mul_neg_of_neg_of_pos ht h
  · have h1 : s + 2 * t < 0 := by linarith
    refine alternates_two (i := 0) (j := 1) (l := 2) (by decide) (by decide) ?_ ?_
    · simpa using mul_neg_of_neg_of_pos h1 hs
    · simpa using mul_neg_of_pos_of_neg hs ht

theorem condition2 (m : ℕ) : Condition X2 (Y2 m) := by
  intro c hc
  set w := ∑ j, c j • Y2 m j with hw
  have lam : ∀ i : Fin (m + 2), 0 ≤ (i : ℝ) / (m + 1) ∧ (i : ℝ) / (m + 1) ≤ 1 := by
    intro i
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    have : (i : ℕ) ≤ m + 1 := by omega
    exact_mod_cast this
  -- coefficients of one sign: nothing changes sign
  have same : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → 0 ≤ σ * c 0 → 0 ≤ σ * c 1 →
      Splus w ≤ Sminus (∑ j, c j • X2 j) ∧
      (Splus w = Sminus (∑ j, c j • X2 j) → w ≠ 0 → EndSigns w (∑ j, c j • X2 j)) := by
    intro σ hσ h0 h1
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hpos : 0 < σ * c 0 ∨ 0 < σ * c 1 := by
      rcases h0.lt_or_eq with h | h
      · exact Or.inl h
      rcases h1.lt_or_eq with h' | h'
      · exact Or.inr h'
      exfalso
      apply hc
      funext j
      fin_cases j
      · exact (mul_eq_zero.mp h.symm).resolve_left hσ0
      · exact (mul_eq_zero.mp h'.symm).resolve_left hσ0
    have hwpos : ∀ i, 0 < σ * w i := by
      intro i
      rw [hw, sumY2]
      obtain ⟨l0, l1⟩ := lam i
      have a : 0 < 1 + 3 * ((i : ℝ) / (m + 1)) := by linarith
      have b : 0 < 4 - 3 * ((i : ℝ) / (m + 1)) := by linarith
      have e : σ * (c 0 * (1 + 3 * ((i : ℝ) / (m + 1))) + c 1 * (4 - 3 * ((i : ℝ) / (m + 1))))
          = (σ * c 0) * (1 + 3 * ((i : ℝ) / (m + 1)))
            + (σ * c 1) * (4 - 3 * ((i : ℝ) / (m + 1))) := by ring
      rw [e]
      rcases hpos with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h a) (mul_nonneg h1 b.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h0 a.le) (mul_pos h b)
    have hS : Splus w = 0 := Splus_eq_zero hwpos
    have hu : ∀ i, 0 ≤ σ * (∑ j, c j • X2 j) i := by
      intro i
      rw [sumX2]
      fin_cases i <;> simp <;> nlinarith
    refine ⟨by omega, fun _ _ s hs _ => ?_⟩
    have key : ∀ (a : Fin (m + 2)) (v : ℝ), v ≠ 0 → 0 ≤ σ * v → 0 < s a * v := by
      intro a v hv hσv
      have h1' : 0 < σ * v := lt_of_le_of_ne hσv (mul_ne_zero hσ0 hv).symm
      have h2' := hs.2 a (fun h => by have := hwpos a; rw [h] at this; simp at this)
      have h3 := mul_pos (mul_pos h1' h2') (hwpos a)
      have e : σ * v * (s a * w a) * (σ * w a) = (s a * v) * (σ * w a) ^ 2 := by ring
      rw [e] at h3
      exact pos_of_mul_pos_left h3 (sq_nonneg _)
    exact ⟨fun a i _ hi => key a _ hi.1 (hu i), fun a i _ hi => key a _ hi.1 (hu i)⟩
  -- opposite signs: `x` changes sign twice, `y` is strictly monotone
  have opp : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → 0 < σ * c 0 → σ * c 1 < 0 →
      StrictMono (fun i => σ * w i) → Splus w ≤ Sminus (∑ j, c j • X2 j) ∧
      (Splus w = Sminus (∑ j, c j • X2 j) → w ≠ 0 → EndSigns w (∑ j, c j • X2 j)) := by
    intro σ hσ h0 h1 hmono
    have hx : 2 ≤ Sminus (∑ j, c j • X2 j) := by
      obtain ⟨f, hf, ha⟩ := two_changes _ _ h0 h1
      refine Alternates.le_Sminus ⟨f, hf, fun i => ?_⟩
      have e : ∀ l, (![σ * c 0 + 2 * (σ * c 1), σ * c 0, σ * c 1,
          2 * (σ * c 0) + σ * c 1] : Fin 4 → ℝ) l = σ * (∑ j, c j • X2 j) l := by
        intro l; rw [sumX2]; fin_cases l <;> simp <;> ring
      have := ha i
      rw [e, e] at this
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      calc _ = (σ * (∑ j, c j • X2 j) (f i.castSucc)) * (σ * (∑ j, c j • X2 j) (f i.succ)) := by
            linear_combination (-((∑ j, c j • X2 j) (f i.castSucc)
              * (∑ j, c j • X2 j) (f i.succ))) * hσ2
        _ < 0 := this
    have hS : Splus w ≤ 1 := by
      have h := Splus_le_one_of_strictMono hmono (by omega)
      have e : Splus (fun i => σ * w i) = Splus w := by
        rcases hσ with rfl | rfl
        · simp
        · have : (fun i => (-1 : ℝ) * w i) = -w := by ext; simp
          rw [this]
          exact Splus_neg w
      rwa [e] at h
    exact ⟨by omega, fun he _ => by omega⟩
  have mono : ∀ σ : ℝ, 0 < σ * c 0 → σ * c 1 < 0 → StrictMono (fun i => σ * w i) := by
    intro σ h0 h1 a b hab
    simp only [hw, sumY2]
    have : (a : ℝ) / (m + 1) < (b : ℝ) / (m + 1) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      exact_mod_cast hab
    have d : 0 < σ * c 0 - σ * c 1 := by linarith
    nlinarith [mul_pos d (sub_pos.mpr this)]
  rcases le_or_gt 0 (c 0) with h0 | h0 <;> rcases le_or_gt 0 (c 1) with h1 | h1
  · exact same 1 (Or.inl rfl) (by linarith) (by linarith)
  · rcases h0.lt_or_eq with h0 | h0
    · exact opp 1 (Or.inl rfl) (by linarith) (by linarith) (mono 1 (by linarith) (by linarith))
    · exact same (-1) (Or.inr rfl) (by linarith) (by linarith)
  · rcases h1.lt_or_eq with h1 | h1
    · exact opp (-1) (Or.inr rfl) (by linarith) (by linarith)
        (mono (-1) (by linarith) (by linarith))
    · exact same (-1) (Or.inr rfl) (by linarith) (by linarith)
  · exact same (-1) (Or.inr rfl) (by linarith) (by linarith)

theorem no_interpolant2 (m : ℕ) : ¬ HasSTPInterpolant X2 (Y2 m) := by
  rintro ⟨A, hA, h⟩
  have hl : ((Fin.last (m + 1) : ℕ) : ℝ) / (m + 1) = 1 := by
    rw [Fin.val_last]; push_cast; exact div_self (by positivity)
  have p0 := congrFun (h 0) 0
  have q0 := congrFun (h 1) 0
  have p1 := congrFun (h 0) (Fin.last (m + 1))
  have q1 := congrFun (h 1) (Fin.last (m + 1))
  simp only [mulVec, dotProduct, Fin.sum_univ_four, X2, Y2, cons_val, hl] at p0 q0 p1 q1
  norm_num at p0 q0 p1 q1
  have h01 : (0 : Fin (m + 2)) < Fin.last (m + 1) := by
    simp [Fin.lt_def]
  have hm := hA.two h01 (show (1 : Fin 4) < 2 by decide)
  have e := hA.entry
  have b1 : A 0 1 < 1 := by linarith [e 0 0, e 0 3]
  have b2 : 2 < A 0 2 := by linarith [e 0 0, e 0 1, e 0 3]
  have b3 : A (Fin.last (m + 1)) 2 < 1 := by
    linarith [e (Fin.last (m + 1)) 0, e (Fin.last (m + 1)) 3]
  have b4 : 1 < A (Fin.last (m + 1)) 1 := by
    linarith [e (Fin.last (m + 1)) 0, e (Fin.last (m + 1)) 2, e (Fin.last (m + 1)) 3]
  have u : A 0 1 * A (Fin.last (m + 1)) 2 < 1 := by
    nlinarith [e 0 1, e (Fin.last (m + 1)) 2]
  have v : 2 < A 0 2 * A (Fin.last (m + 1)) 1 := by nlinarith
  linarith

theorem fails_two (m n : ℕ) (hm : 2 ≤ m) (hn : 4 ≤ n) : SufficiencyFails m n 2 := by
  obtain ⟨m, rfl⟩ : ∃ a, m = a + 2 := ⟨m - 2, by omega⟩
  exact SufficiencyFails.of_le ⟨X2, Y2 m, indep2, condition2 m, no_interpolant2 m⟩
    (by norm_num) hn

end PINKUSSTP
