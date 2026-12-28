import WIT32.Sec1
import WIT32.Sec3

/-! # Main theorems -/
namespace WIT32
open Finset

theorem upperBound : UpperBound := by
  intro s hs
  obtain ⟨c, hc, N1, h1⟩ := lemma4 s hs
  obtain ⟨N2, h2⟩ := sec3 s hs c hc
  refine ⟨N1 + N2, fun n hn F hF hw => ?_⟩
  by_contra hcon
  obtain ⟨o, W, hoW, hW, h𝒯⟩ := h1 n (by omega) F hF hw (not_le.1 hcon).le
  obtain ⟨w, C⟩ := exists_ctx hs hF hw
  obtain ⟨Ex, F0, S⟩ := exists_split hF o
  have := h2 n (by omega) F w o W Ex F0 C S hoW hW h𝒯
  have := S.identity
  omega

/-- The star: all `2s`-sets through one point. -/
theorem star_lower {n s : ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n) : ∃ F : Finset (Finset (Fin n)),
    Uniform (2 * s) F ∧ Witnessed s F ∧ F.card = (n - 1).choose (2 * s - 1) := by
  classical
  let o : Fin n := ⟨0, hn⟩
  refine ⟨(powersetCard (2 * s - 1) (univ.erase o)).image (insert o), ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨E, hE, rfl⟩ := mem_image.1 hA
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hE
    rw [card_insert_of_notMem (fun h => (mem_erase.1 (h1 h)).1 rfl), h2]; omega
  · intro A hA
    obtain ⟨E, hE, rfl⟩ := mem_image.1 hA
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hE
    obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (s := E) (n := s) (by omega)
    refine ⟨B, hB.trans (subset_insert _ _), hBc, ?_⟩
    intro A' hA' h
    obtain ⟨E', hE', rfl⟩ := mem_image.1 hA'
    have : o ∈ B := h ▸ mem_inter.2 ⟨mem_insert_self _ _, mem_insert_self _ _⟩
    exact (mem_erase.1 (h1 (hB this))).1 rfl
  · rw [card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    intro E hE E' hE' e
    have h1 : o ∉ E := fun h => (mem_erase.1 ((mem_powersetCard.1 hE).1 h)).1 rfl
    have h2 : o ∉ E' := fun h => (mem_erase.1 ((mem_powersetCard.1 hE').1 h)).1 rfl
    rw [← erase_insert h1, ← erase_insert h2, e]

theorem exact : Exact := by
  intro s hs
  obtain ⟨N, hN⟩ := upperBound s hs
  refine ⟨N + 1, fun n hn => ⟨star_lower hs (by omega), ?_⟩⟩
  rintro k ⟨F, h1, h2, rfl⟩
  exact hN n (by omega) F h1 h2

end WIT32

#print axioms WIT32.upperBound
#print axioms WIT32.exact
