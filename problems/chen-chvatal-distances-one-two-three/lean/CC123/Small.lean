import CC123.Small7
import CC123.Small8b

/-! At most eight points: finite search, kernel evaluated. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
namespace CC123
open Finset
variable {V : Type*} [DecidableEq V]

theorem small_search {d : V → V → ℕ} (h : IsD d) {S : Finset V} {K : ℕ} (leaf : List (List ℕ) → Bool)
    (hK : L d S ≤ K) {n : ℕ} (hn : S.card = n) (hs : srch leaf K n [] [[]] = true) :
    ∃ ws : List V, ws.Nodup ∧ (∀ w ∈ ws, w ∈ S) ∧ ws.length = S.card ∧ leaf (tri d ws) = true :=
  srch_sound h hK leaf n [] [[]] List.nodup_nil (by simp) (by simp [hn]) (by simp) hs

theorem run5 : srch (fun _ => false) 3 5 [] [[]] = true := by decide +kernel
theorem run2u : srch hasUniv 1 2 [] [[]] = true := by decide +kernel
theorem run3u : srch hasUniv 2 3 [] [[]] = true := by decide +kernel
theorem run4u : srch hasUniv 3 4 [] [[]] = true := by decide +kernel
theorem run5u : srch hasUniv 4 5 [] [[]] = true := by decide +kernel
theorem run6u : srch hasUniv 5 6 [] [[]] = true := by decide +kernel
theorem run7u : srch hasUniv 6 7 [] [[]] = true := by decide +kernel

theorem L_five {d : V → V → ℕ} (h : IsD d) {S : Finset V} (hS : 5 ≤ S.card) : 4 ≤ L d S := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq hS
  refine le_trans ?_ (L_mono d hA)
  by_contra hcon
  obtain ⟨_, _, _, _, hf⟩ := small_search h _ (K := 3) (by omega) hc run5
  exact Bool.false_ne_true hf

theorem L_seven {d : V → V → ℕ} (h : IsD d) {S : Finset V} (hS : 7 ≤ S.card) : 7 ≤ L d S := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq hS
  refine le_trans ?_ (L_mono d hA)
  by_contra hcon
  obtain ⟨_, _, _, _, hf⟩ := small_search h _ (K := 6) (by omega) hc run7
  exact Bool.false_ne_true hf

theorem L_two {d : V → V → ℕ} {S : Finset V} (hS : 2 ≤ S.card) : 1 ≤ L d S := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < S.card by omega)
  exact card_pos.2 ⟨_, ln_mem_lines ha hb hab⟩

/-- Part (b): at most eight points. -/
theorem small_univ {d : V → V → ℕ} (h : IsD d) {S : Finset V} (h2 : 2 ≤ S.card) (h8 : S.card ≤ 8)
    (hfew : L d S < S.card) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ln d S a b = S := by
  have key : ∃ ws : List V, ws.Nodup ∧ (∀ w ∈ ws, w ∈ S) ∧ ws.length = S.card ∧ hasUniv (tri d ws) = true := by
    have : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 ∨ S.card = 6 ∨ S.card = 7 ∨ S.card = 8 := by omega
    rcases this with hn | hn | hn | hn | hn | hn | hn
    · exact small_search h _ (K := 1) (by omega) hn run2u
    · exact small_search h _ (K := 2) (by omega) hn run3u
    · exact small_search h _ (K := 3) (by omega) hn run4u
    · exact small_search h _ (K := 4) (by omega) hn run5u
    · exact small_search h _ (K := 5) (by omega) hn run6u
    · exact small_search h _ (K := 6) (by omega) hn run7u
    · exact small_search h _ (K := 7) (by omega) hn run8
  obtain ⟨ws, hn, hS, hl, hu⟩ := key
  rw [hasUniv, full_tri h, tri_length] at hu
  obtain ⟨a, ha, b, hb, hab, hc⟩ := mem_pc d ws [] ws rfl hn (allOnes ws.length) (by simpa using hu)
  rw [code_eq d a b ws hS] at hc
  refine ⟨a, hS a ha, b, hS b hb, hab, ?_⟩
  have hin := of_memc_full _ ws hc.symm
  have hW : ws.toFinset = S := eq_of_subset_of_card_le (fun w hw => hS w (by simpa using hw))
    (by rw [List.toFinset_card_of_nodup hn, hl])
  refine Subset.antisymm (filter_subset _ _) fun x hx => hin x ?_
  rw [← hW] at hx; simpa using hx

end CC123
