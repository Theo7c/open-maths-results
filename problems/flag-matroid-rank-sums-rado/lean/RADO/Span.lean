import RADO.Core

/-! The tight span (paper Lemma 3). -/

namespace RADO

open Finset

variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]

/-- Right ends of edges of weight at least `A j` with left end in `Y`. -/
noncomputable def Nb (G : Finset (E × V)) (c : E × V → ℝ) (A : ℕ → ℝ) (j : ℕ) (Y : Finset E) :
    Finset V := (G.filter (fun e => A j ≤ c e ∧ e.1 ∈ Y)).image Prod.snd

/-- Level `i` induces the matroid with rank function `r i`. -/
def Ind (r : ℕ → Finset E → ℕ) (ρ : Finset V → ℕ) (A : ℕ → ℝ) (G : Finset (E × V))
    (c : E × V → ℝ) (i : ℕ) : Prop :=
  ∀ J ⊆ G, Feas ρ J → (∀ e ∈ J, A i ≤ c e) → J.card ≤ r i (lft J)

omit [Fintype V] in
theorem mem_Nb {G : Finset (E × V)} {c : E × V → ℝ} {A : ℕ → ℝ} {j : ℕ} {Y : Finset E} {p : V} :
    p ∈ Nb G c A j Y ↔ ∃ x ∈ Y, (x, p) ∈ G ∧ A j ≤ c (x, p) := by
  simp only [Nb, mem_image, mem_filter, Prod.exists, exists_eq_right]
  constructor
  · rintro ⟨x, a, b, d⟩; exact ⟨x, d, a, b⟩
  · rintro ⟨x, d, a, b⟩; exact ⟨x, a, b, d⟩

namespace Setup

variable {r : ℕ → Finset E → ℕ} {ρ : Finset V → ℕ} {A : ℕ → ℝ} {k : ℕ}
  {G : Finset (E × V)} {c : E × V → ℝ} (S : Setup r ρ A k G c)
include S

omit [Fintype V] in
/-- Paper Lemma 3(a): the neighbourhood of a set without coloops has the right rank. -/
theorem rk_Nb {j : ℕ} (hj : j ≤ k) (hI : Ind r ρ A G c j) {Y : Finset E}
    (hY : ∀ y ∈ Y, r j (Y.erase y) = r j Y) : ρ (Nb G c A j Y) = r j Y := by
  have hr := S.hr j hj
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    -- Hall's condition for `ρ + |Y| - r_j(Y) - 1`
    let N : E → Finset V := fun y => Nb G c A j {y}
    let f : Finset V → ℤ := fun T => (ρ T : ℤ) + (Y.card - r j Y - 1)
    have hm : ∀ T T', T ⊆ T' → f T ≤ f T' := by
      intro T T' h
      have : (ρ T : ℤ) ≤ ρ T' := by exact_mod_cast S.hρ.mono h
      simp only [f]; linarith
    have hs : ∀ T T', f (T ∪ T') + f (T ∩ T') ≤ f T + f T' := by
      intro T T'
      have : (ρ (T ∪ T') : ℤ) + ρ (T ∩ T') ≤ ρ T + ρ T' := by exact_mod_cast S.hρ.submod T T'
      simp only [f]; linarith
    have hNY : Y.biUnion N = Nb G c A j Y := by
      ext p; simp only [N, mem_biUnion, mem_Nb, mem_singleton, exists_eq_left]
    have hH : Hall f Y N := by
      intro Z hZ
      by_cases hZY : Z = Y
      · rw [hZY, hNY]; simp only [f]; omega
      · obtain ⟨y, hy, hyZ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hZ, hZY⟩)
        -- a basis of `Y - y` is matched, and at most `|Y - y - Z|` of it lies outside `Z`
        obtain ⟨K, hK, hF, hKX, hKc, -, hKA⟩ := S.opt (Y.erase y) hj
        have h1 : (rgt (K.filter (fun e => e.1 ∈ Z))) ⊆ Z.biUnion N := by
          intro p hp
          obtain ⟨x, hx⟩ := mem_rgt.1 hp
          obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_biUnion.2 ⟨x, hx2, mem_Nb.2
            ⟨x, Finset.mem_singleton_self x, hK hx1, hKA _ hx1⟩⟩
        have h2 := (hF.subset S.hρ (Finset.filter_subset (fun e => e.1 ∈ Z) K)).2
        have h3 := S.hρ.mono h1
        have h4 := Finset.card_filter_add_card_filter_not (s := K) (fun e => e.1 ∈ Z)
        have h5 : (K.filter (fun e => ¬ e.1 ∈ Z)).card ≤ ((Y.erase y) \ Z).card := by
          rw [← (hF.subset S.hρ (Finset.filter_subset (fun e => ¬ e.1 ∈ Z) K)).1]
          apply Finset.card_le_card
          intro x hx
          obtain ⟨p, hp⟩ := mem_lft.1 hx
          obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
          exact Finset.mem_sdiff.2 ⟨hKX (mem_lft.2 ⟨p, hp1⟩), hp2⟩
        have h6 : Z ⊆ Y.erase y := fun z hz =>
          Finset.mem_erase.2 ⟨fun h => hyZ (h ▸ hz), hZ hz⟩
        have h7 := Finset.card_sdiff_add_card_eq_card h6
        have h8 := Finset.card_erase_add_one hy
        have h9 := hY y hy
        simp only [f]; omega
    obtain ⟨N', h1, h2, h3⟩ := hall_shrink hm hs N hH
    have h4 := h3 Y (Finset.Subset.refl Y)
    obtain ⟨B, hB, h5, h6⟩ := S.hρ.exists_basis (Y.biUnion N')
    obtain ⟨J, hJF, -, hJc, hJY, hJN⟩ := exists_match (ρ := ρ) h2 (h5.trans h6.symm) hB
    have h7 : ∀ e ∈ J, e ∈ G ∧ A j ≤ c e := by
      intro e he
      obtain ⟨x, hx, h8, h9⟩ := mem_Nb.1 (h1 _ (hJN e he))
      rw [Finset.mem_singleton] at hx
      subst hx
      exact ⟨h8, h9⟩
    have h8 := hI J (fun e he => (h7 e he).1) hJF (fun e he => (h7 e he).2)
    have h9 := hr.mono hJY
    simp only [f] at h4
    omega
  · obtain ⟨K, hK, hF, hKX, hKc, -, hKA⟩ := S.opt Y hj
    rw [← hKc, ← hF.2]
    apply S.hρ.mono
    intro p hp
    obtain ⟨x, hx⟩ := mem_rgt.1 hp
    exact mem_Nb.2 ⟨x, hKX (mem_lft.2 ⟨p, hx⟩), hK hx, hKA _ hx⟩

omit S in
theorem no_coloop_le (S : Setup r ρ A k G c) {l i : ℕ} (hl : l ≤ i) (hi : i ≤ k) {Y : Finset E}
    (hY : ∀ y ∈ Y, r i (Y.erase y) = r i Y) : ∀ y ∈ Y, r l (Y.erase y) = r l Y := by
  intro y hy
  have h1 := S.quot l i hl hi (Y.erase y) Y (Finset.erase_subset _ _)
  have h2 := (S.hr l (by omega)).mono (Finset.erase_subset y Y)
  have h3 := hY y hy
  omega

/-- Paper Lemma 3(b): edges leaving the tight span are light. -/
theorem light {j : ℕ} (hj : j ≤ k) (hI : Ind r ρ A G c j) {Y : Finset E}
    (hY : ∀ y ∈ Y, r j (Y.erase y) = r j Y) {x : E} {p : V} (hx : x ∈ Y) (hG : (x, p) ∈ G)
    (hp : p ∉ cl ρ (Nb G c A j Y)) : c (x, p) ≤ A (j + 1) := by
  obtain ⟨K, hK, hF, hKX, hKc, hKW, hKA⟩ := S.opt (Y.erase x) hj
  have h1 : rgt K ⊆ cl ρ (Nb G c A j Y) := by
    intro q hq
    obtain ⟨z, hz⟩ := mem_rgt.1 hq
    exact RankFn.subset_cl _ (mem_Nb.2 ⟨z, Finset.mem_of_mem_erase (hKX (mem_lft.2 ⟨q, hz⟩)), hK hz,
      hKA _ hz⟩)
  have h2 := S.hρ.insert_of_notMem_cl h1 hp
  have h3 : x ∉ lft K := fun h => Finset.notMem_erase x Y (hKX h)
  obtain ⟨h4, h5⟩ := hF.addEdge h3 h2
  have h6 : lft (insert (x, p) K) ⊆ Y := by
    intro z hz
    obtain ⟨q, hq⟩ := mem_lft.1 hz
    rcases Finset.mem_insert.1 hq with h | h
    · rw [(Prod.mk.inj h).1]; exact hx
    · exact Finset.mem_of_mem_erase (hKX (mem_lft.2 ⟨q, h⟩))
  have h7 := S.upper (Finset.insert_subset hG hK) h4 h6 hj le_rfl (S.hA j hj).le
  have h8 : W r A j (Y.erase x) = W r A j Y :=
    W_congr (fun l hl => no_coloop_le S hl hj hY x hx)
  rw [Finset.sum_insert h5, Finset.card_insert_of_notMem h5, hKW, h8, hKc, hY x hx] at h7
  push_cast at h7
  linarith

end Setup

end RADO
