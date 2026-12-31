import SwitchQ.Defs

/-! # One slot of one pair: nested marks and real packets -/

open MeasureTheory Set

namespace SwitchQ

/-- Symbols: a flag for a real packet, and flags for the marks `0, ..., M`. -/
abbrev Sym (M : ℕ) := Option (Fin (M + 1)) → Bool

/-- Symbols carrying a packet with mark at most `j`. -/
def Mk (M j : ℕ) : Set (Sym M) := {y | ∃ k : Fin (M + 1), k.val ≤ j ∧ y (some k) = true}

/-- Symbols carrying a real packet. -/
def Rl (M : ℕ) : Set (Sym M) := {y | y none = true ∧ y ∈ Mk M M}

lemma Mk_mono (M : ℕ) {i j : ℕ} (h : i ≤ j) : Mk M i ⊆ Mk M j := fun _ ⟨k, h1, h2⟩ => ⟨k, h1.trans h, h2⟩

lemma exists_symbols {n : ℕ} (M : ℕ) (θ : ℕ → E n → ℝ) (h0 : ∀ j e, 0 ≤ θ j e) (h1 : ∀ e, θ M e ≤ 1)
    (hm : ∀ j < M, ∀ e, θ j e ≤ θ (j + 1) e) (lam : E n → ℝ) (hl0 : ∀ e, 0 ≤ lam e)
    (hl : ∀ e, lam e ≤ θ M e) :
    ∃ ν : E n → Measure (Sym M), (∀ e, IsProbabilityMeasure (ν e)) ∧
      (∀ e, ∀ j ≤ M, (ν e).real (Mk M j) = θ j e) ∧ ∀ e, (ν e).real (Rl M) = lam e := by
  classical
  have mono : ∀ e, ∀ i j, i ≤ j → j ≤ M → θ i e ≤ θ j e := by
    intro e i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hij ih => intro hj; exact (ih (by omega)).trans (hm j (by omega) e)
  let thr : E n → Option (Fin (M + 1)) → ℝ := fun e o => o.elim (lam e) fun k => θ k.val e
  let g : E n → ℝ → Sym M := fun e x o => if x ≤ thr e o then true else false
  have hg : ∀ e, Measurable (g e) := fun e => measurable_pi_iff.2 fun o =>
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hgk : ∀ e x o, g e x o = true ↔ x ≤ thr e o := by
    intro e x o
    change (if x ≤ thr e o then true else false) = true ↔ _
    split_ifs with h <;> simp [h]
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hr : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → μ.real {x | x ≤ c} = c := by
    intro c h0 h1
    have : {x : ℝ | x ≤ c} ∩ Icc 0 1 = Icc 0 c := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, b.trans h1⟩
    have h2 : μ {x | x ≤ c} = volume ({x : ℝ | x ≤ c} ∩ Icc 0 1) :=
      Measure.restrict_apply (measurableSet_Iic : MeasurableSet (Iic c))
    rw [Measure.real, h2, this]
    simp [h0]
  have hall : ∀ S : Set (Sym M), MeasurableSet S := fun S => S.toFinite.measurableSet
  have hpre : ∀ e, ∀ j ≤ M, g e ⁻¹' Mk M j = {x | x ≤ θ j e} := by
    intro e j hj
    ext x
    constructor
    · rintro ⟨k, h1, h2⟩; exact ((hgk e x _).1 h2).trans (mono e _ _ h1 hj)
    · intro h; exact ⟨⟨j, by omega⟩, le_rfl, (hgk e x _).2 h⟩
  refine ⟨fun e => μ.map (g e), fun e => (Measure.isProbabilityMeasure_map_iff (hg e).aemeasurable).2 hμ, ?_, ?_⟩
  · intro e j hj
    rw [map_measureReal_apply (hg e) (hall _), hpre e j hj]
    exact hr _ (h0 j e) ((mono e _ _ hj le_rfl).trans (h1 e))
  · intro e
    rw [map_measureReal_apply (hg e) (hall _)]
    have : g e ⁻¹' Rl M = {x | x ≤ lam e} := by
      have h2 : Rl M = {y | y none = true} ∩ Mk M M := rfl
      rw [h2, preimage_inter, hpre e M le_rfl]
      ext x
      exact ⟨fun h => (hgk e x none).1 h.1, fun h => ⟨(hgk e x none).2 h, h.trans (hl e)⟩⟩
    rw [this]
    exact hr _ (hl0 e) ((hl e).trans (h1 e))

end SwitchQ
