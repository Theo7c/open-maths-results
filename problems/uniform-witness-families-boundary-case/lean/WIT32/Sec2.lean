import WIT32.Lemma12

/-! # Section 2: the counting identity -/
namespace WIT32
open Finset
variable {n s : ℕ} {F : Finset (Finset (Fin n))} {w : Finset (Fin n) → Finset (Fin n)}

/-- What Section 3 uses about `Ex` and `F₀'`. -/
structure Split (s : ℕ) (F : Finset (Finset (Fin n))) (o : Fin n) (Ex F0 : Finset (Finset (Fin n))) :
    Prop where
  exCard : ∀ E ∈ Ex, E.card = 2 * s - 1
  exCov : ∀ E : Finset (Fin n), E.card = 2 * s - 1 → o ∉ E → insert o E ∉ F → E ∉ Ex → ∃ A ∈ F, E ⊆ A
  sub : F0 ⊆ F
  o_notMem : ∀ A ∈ F0, o ∉ A
  deg : ∀ A ∈ F0, ∀ E ⊆ A, E.card = 2 * s - 1 → ∃ A' ∈ F, E ⊆ A' ∧ A' ≠ A
  identity : F.card + Ex.card = (n - 1).choose (2 * s - 1) + F0.card

theorem exists_split (hF : Uniform (2 * s) F) (o : Fin n) :
    ∃ Ex F0, Split s F o Ex F0 := by
  classical
  set d := 2 * s - 1 with hd
  let U := powersetCard d ((univ : Finset (Fin n)).erase o)
  let M := U.filter (fun E => insert o E ∉ F)
  let Fo := F.filter (fun A => o ∈ A)
  let Fn := F.filter (fun A => ¬ o ∈ A)
  have hU : ∀ E, E ∈ U ↔ o ∉ E ∧ E.card = d := by
    intro E; simp [U, mem_powersetCard, subset_erase]
  have hUc : U.card = (n - 1).choose d := by
    simp [U, card_powersetCard, card_erase_of_mem]
  have h1 : (U.filter (fun E => insert o E ∈ F)).card = Fo.card := by
    apply card_nbij' (fun E => insert o E) (fun A => A.erase o)
    · intro E hE
      have := mem_filter.1 hE
      simp [Fo, this.2]
    · intro A hA
      have := mem_filter.1 hA
      apply mem_filter.2
      refine ⟨(hU _).2 ⟨by simp, ?_⟩, ?_⟩
      · rw [card_erase_of_mem this.2, hF A this.1]
      · simpa [insert_erase this.2] using this.1
    · intro E hE
      have := (hU _).1 (mem_filter.1 hE).1
      exact erase_insert this.1
    · intro A hA
      exact insert_erase (mem_filter.1 hA).2
  have h2 : (U.filter (fun E => insert o E ∈ F)).card + M.card = U.card :=
    card_filter_add_card_filter_not _
  have h3 : Fo.card + Fn.card = F.card := card_filter_add_card_filter_not _
  let Priv : Finset (Fin n) → Finset (Fin n) → Prop := fun A E =>
    E ⊆ A ∧ E.card = d ∧ ∀ A' ∈ F, E ⊆ A' → A' = A
  let Fs := Fn.filter (fun A => ∃ E, Priv A E)
  let F0 := Fn.filter (fun A => ¬ ∃ E, Priv A E)
  have h4 : Fs.card + F0.card = Fn.card := card_filter_add_card_filter_not _
  have : ∀ A, ∃ E, (∃ E, Priv A E) → Priv A E := by
    intro A
    by_cases h : ∃ E, Priv A E
    · obtain ⟨E, hE⟩ := h; exact ⟨E, fun _ => hE⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose f hf using this
  have hFs : ∀ A ∈ Fs, A ∈ F ∧ o ∉ A ∧ Priv A (f A) := by
    intro A hA
    have hA := mem_filter.1 hA
    have hA1 := mem_filter.1 hA.1
    exact ⟨hA1.1, hA1.2, hf A hA.2⟩
  let P := Fs.image f
  have h5 : P.card = Fs.card := by
    apply card_image_of_injOn
    intro A hA A' hA' e
    have a := hFs A hA
    have b := hFs A' hA'
    exact b.2.2.2.2 A a.1 (e ▸ a.2.2.1)
  have h6 : P ⊆ M := by
    intro E hE
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hE
    obtain ⟨a, b, c1, c2, c3⟩ := hFs A hA
    refine mem_filter.2 ⟨(hU _).2 ⟨fun h => b (c1 h), c2⟩, fun h => b ?_⟩
    rw [← c3 _ h (subset_insert _ _)]
    exact mem_insert_self _ _
  have h7 : (M \ P).card + P.card = M.card := card_sdiff_add_card_eq_card h6
  refine ⟨M \ P, F0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E hE
    exact ((hU E).1 (mem_filter.1 (mem_sdiff.1 hE).1).1).2
  · intro E hE hoE hins hEx
    have hM : E ∈ M := mem_filter.2 ⟨(hU _).2 ⟨hoE, hE⟩, hins⟩
    have hP : E ∈ P := by
      by_contra h; exact hEx (mem_sdiff.2 ⟨hM, h⟩)
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hP
    exact ⟨A, (hFs A hA).1, (hFs A hA).2.2.1⟩
  · exact (filter_subset _ _).trans (filter_subset _ _)
  · intro A hA
    exact (mem_filter.1 (mem_filter.1 hA).1).2
  · intro A hA E hEA hE
    by_contra hcon
    push Not at hcon
    exact (mem_filter.1 hA).2 ⟨E, hEA, hE, hcon⟩
  · rw [← hd]; omega

/-- Members of `F₀'` have a witness that is not a star set (Lemma 2). -/
lemma Split.nonstar {o : Fin n} {Ex F0} (S : Split s F o Ex F0) (C : Ctx s F w)
    {A : Finset (Fin n)} (hA : A ∈ F0) : ¬ ∃ x, IsCentre F (w A) x := by
  rintro ⟨x, hx⟩
  obtain ⟨-, -, h2, h3⟩ := C.private_of_star (S.sub hA) hx
  obtain ⟨A', hA', h, hne⟩ := S.deg A hA _ (erase_subset x A) h2
  exact hne (h3 A' hA' h)

/-- An uncovered `d`-set avoiding `o` is in `Ex`. -/
lemma Split.uncovered {o : Fin n} {Ex F0} (S : Split s F o Ex F0) {E : Finset (Fin n)}
    (hE : E.card = 2 * s - 1) (ho : o ∉ E) (h : ∀ A ∈ F, ¬ E ⊆ A) : E ∈ Ex := by
  by_contra hEx
  obtain ⟨A, hA, hEA⟩ := S.exCov E hE ho (fun h' => h _ h' (subset_insert _ _)) hEx
  exact h A hA hEA

/-- double counting `s`-subsets of members of `Ex` -/
lemma dc {k d : ℕ} (𝓑 Ex : Finset (Finset (Fin n))) (hB : ∀ B ∈ 𝓑, B.card = k)
    (hE : ∀ E ∈ Ex, E.card = d) (m : ℝ)
    (h : ∀ B ∈ 𝓑, m ≤ ((Ex.filter (fun E => B ⊆ E)).card : ℝ)) :
    (𝓑.card : ℝ) * m ≤ d.choose k * Ex.card := by
  classical
  have h1 : ∑ B ∈ 𝓑, (Ex.filter (fun E => B ⊆ E)).card = ∑ E ∈ Ex, (𝓑.filter (fun B => B ⊆ E)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun B E : Finset (Fin n) => B ⊆ E)
  have h2 : ∑ E ∈ Ex, (𝓑.filter (fun B => B ⊆ E)).card ≤ Ex.card * d.choose k := by
    apply sum_le_card_nsmul
    intro E hEx
    rw [← hE E hEx, ← card_powersetCard]
    apply card_le_card
    intro B hB'
    have := mem_filter.1 hB'
    exact mem_powersetCard.2 ⟨this.2, hB B this.1⟩
  calc (𝓑.card : ℝ) * m = ∑ B ∈ 𝓑, m := by simp
    _ ≤ ∑ B ∈ 𝓑, ((Ex.filter (fun E => B ⊆ E)).card : ℝ) := sum_le_sum h
    _ ≤ Ex.card * d.choose k := by rw [← h1] at h2; exact_mod_cast h2
    _ = _ := mul_comm _ _

/-- Lemma 6 (with "good" measured by supersets of the witness in `Ex`). -/
lemma Split.good_le {o : Fin n} {Ex F0} (S : Split s F o Ex F0) (C : Ctx s F w)
    (𝒢 : Finset (Finset (Fin n))) (h𝒢 : 𝒢 ⊆ F0)
    (h : ∀ A ∈ 𝒢, 2 * s ^ 2 * (2 * s - 1).choose s * n ^ (s - 2) ≤
      (Ex.filter (fun E => w A ⊆ E)).card) : 2 * 𝒢.card ≤ Ex.card := by
  classical
  have hs := C.hs
  have h1 := dc (k := s) (𝒢.image w) Ex (by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    exact C.wcard A (S.sub (h𝒢 hA))) S.exCard
      ((2 * s ^ 2 * (2 * s - 1).choose s * n ^ (s - 2) : ℕ) : ℝ) (by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    exact_mod_cast h A hA)
  have h1 : (𝒢.image w).card * (2 * s ^ 2 * (2 * s - 1).choose s * n ^ (s - 2)) ≤
    (2 * s - 1).choose s * Ex.card := by exact_mod_cast h1
  have h2 : 𝒢.card ≤ s ^ 2 * n ^ (s - 2) * (𝒢.image w).card := by
    apply card_le_mul_card_image
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    apply C.fiber_nonstar (S.nonstar C (h𝒢 hA))
    intro A' hA'
    have := mem_filter.1 hA'
    exact ⟨S.sub (h𝒢 this.1), this.2⟩
  have hpos : 0 < (2 * s - 1).choose s := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_left (le_trans ?_ h1) hpos
  calc _ ≤ (2 * s - 1).choose s * (2 * (s ^ 2 * n ^ (s - 2) * (𝒢.image w).card)) := by gcongr
    _ = _ := by ring

end WIT32
