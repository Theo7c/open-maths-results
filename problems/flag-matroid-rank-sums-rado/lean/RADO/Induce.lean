import RADO.Span

/-! Every level induces its constituent (paper Proposition 5). -/

namespace RADO

open Finset

variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]

/-- The layers: `P 0 = ∅` and `P (m+1)` is the tight span at level `m`. -/
noncomputable def P (ρ : Finset V → ℕ) (G : Finset (E × V)) (c : E × V → ℝ) (A : ℕ → ℝ)
    (Y : Finset E) : ℕ → Finset V
  | 0 => ∅
  | m + 1 => cl ρ (Nb G c A m Y)

/-- Layers cut off above level `n`, so that they are increasing for all indices. -/
noncomputable def Pc (ρ : Finset V → ℕ) (G : Finset (E × V)) (c : E × V → ℝ) (A : ℕ → ℝ)
    (Y : Finset E) (n m : ℕ) : Finset V := P ρ G c A Y (min m n)

theorem filter_card {K : Finset (E × V)} {ρ : Finset V → ℕ} (hρ : RankFn ρ) (hF : Feas ρ K)
    (T : Finset V) : (K.filter (fun e => e.2 ∈ T)).card = (rgt K ∩ T).card := by
  have e : rgt K ∩ T = (K.filter (fun e => e.2 ∈ T)).image Prod.snd := by
    ext p; simp only [rgt, mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, h⟩; exact ⟨e, ⟨he, h⟩, rfl⟩
    · rintro ⟨e, ⟨he, h⟩, rfl⟩; exact ⟨⟨e, he, rfl⟩, h⟩
  rw [e, Finset.card_image_of_injOn]
  exact (hF.injSnd hρ).mono (Finset.coe_subset.2 (Finset.filter_subset _ _))

namespace Setup

variable {r : ℕ → Finset E → ℕ} {ρ : Finset V → ℕ} {A : ℕ → ℝ} {k : ℕ}
  {G : Finset (E × V)} {c : E × V → ℝ} (S : Setup r ρ A k G c)
include S

theorem ind_zero : Ind r ρ A G c 0 := by
  intro J hJ hF h
  have : J = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have h1 := S.edge_le hJ hF e he
    have h2 := S.hA 0 (Nat.zero_le k)
    have h3 := h e he
    simp only [zero_add] at h2
    linarith
  simp [this]

theorem P_step {Y : Finset E} {m : ℕ} (hm : m ≤ k) :
    P ρ G c A Y m ⊆ P ρ G c A Y (m + 1) := by
  cases m with
  | zero => exact Finset.empty_subset _
  | succ m =>
    apply S.hρ.cl_mono
    intro p hp
    obtain ⟨x, h1, h2, h3⟩ := mem_Nb.1 hp
    exact mem_Nb.2 ⟨x, h1, h2, (S.hA m (by omega)).le.trans h3⟩

/-- The combinatorial heart of Proposition 5: a coloop-free set of rank `t - 1` in `M_i` is not
covered at level `i`. -/
theorem no_cover {i : ℕ} (hi0 : 1 ≤ i) (hi : i ≤ k) (IH : ∀ l < i, Ind r ρ A G c l)
    {J : Finset (E × V)} (hJ : J ⊆ G) (hF : Feas ρ J) (hJA : ∀ e ∈ J, A i ≤ c e)
    (hY : ∀ y ∈ lft J, r i ((lft J).erase y) = r i (lft J))
    (ht : r i (lft J) + 1 = J.card) : False := by
  set Y := lft J with hYdef
  set t := J.card with htdef
  have hYt : Y.card = t := hF.1
  let Q : ℕ → Finset V := Pc ρ G c A Y i
  have hQ0 : Q 0 = ∅ := by simp [Q, Pc, P]
  have hQs : ∀ m < i, Q (m + 1) = cl ρ (Nb G c A m Y) := by
    intro m hm
    simp only [Q, Pc]
    rw [min_eq_left (by omega : m + 1 ≤ i)]; rfl
  have hQm : ∀ l, Q l ⊆ Q (l + 1) := by
    intro l
    simp only [Q, Pc]
    by_cases hl : l + 1 ≤ i
    · rw [min_eq_left hl, min_eq_left (by omega : l ≤ i)]
      exact S.P_step (by omega)
    · rw [min_eq_right (by omega : i ≤ l + 1), min_eq_right (by omega : i ≤ l)]
  have hQr : ∀ m < i, ρ (Q (m + 1)) = r m Y := by
    intro m hm
    rw [hQs m hm, S.hρ.rk_cl]
    exact S.rk_Nb (by omega) (IH m hm) (no_coloop_le S hm.le hi hY)
  have hQl : ∀ m < i, ∀ x ∈ Y, ∀ p, (x, p) ∈ G → p ∉ Q (m + 1) → c (x, p) ≤ A (m + 1) := by
    intro m hm x hx p hG hp
    rw [hQs m hm] at hp
    exact S.light (by omega) (IH m hm) (no_coloop_le S hm.le hi hY) hx hG hp
  have hAi : ∀ l < i, A (l + 1) < A l := fun l hl => S.hA l (by omega)
  let u : V → ℝ := fun p => step A (fun l => p ∈ Q (l + 1)) i
  -- optimal matchings of `Y - y` are tight
  have hK : ∀ y ∈ Y, ∃ K ⊆ G, Feas ρ K ∧ lft K = Y.erase y ∧ K.card + 1 = t ∧
      (∀ e ∈ K, c e = u e.2) ∧ ∀ m ≤ i, (rgt K ∩ Q m).card = ρ (Q m) := by
    intro y hy
    obtain ⟨K, hK, hKF, hKX, hKc, hKW, hKA⟩ := S.opt (Y.erase y) hi
    have h1 : lft K = Y.erase y := by
      apply Finset.eq_of_subset_of_card_le hKX
      have := Finset.card_erase_add_one hy
      rw [hKF.1, hKc, hY y hy]; omega
    have h2 : W r A i (Y.erase y) = W r A i Y :=
      W_congr (fun l hl => no_coloop_le S hl hi hY y hy)
    have h3 := tight (A := A) K (fun l e => e.2 ∈ Q (l + 1)) (c := c) (i := i)
      (s := fun l => r l Y) hAi
      (fun e he => (S.edge_le hK hKF e he).trans (hAi 0 (by omega)).le)
      (fun l hl e he hn => hQl l hl e.1
        (Finset.mem_of_mem_erase (hKX (mem_lft.2 ⟨e.2, he⟩))) e.2 (hK he) hn)
      (fun l hl => by
        rw [filter_card S.hρ hKF, ← hQr l hl]
        rw [← S.hρ.indep_subset (hKF.2.trans (hKF.card_rgt S.hρ).symm) Finset.inter_subset_left]
        exact S.hρ.mono Finset.inter_subset_right)
      (by rw [hKW, h2, hKc, hY y hy]; rfl)
    refine ⟨K, hK, hKF, h1, by rw [hKc, hY y hy]; exact ht, h3.1, fun m hm => ?_⟩
    cases m with
    | zero => simp [hQ0, S.hρ.empty]
    | succ m =>
      rw [← filter_card S.hρ hKF, h3.2 m (by omega), hQr m (by omega)]
  let N : E → Finset V := fun y => univ.filter (fun p => (y, p) ∈ G ∧ c (y, p) = u p)
  have hH : Hall (fL ρ Q i t) Y N := by
    intro Z hZ
    by_cases hZY : Z = Y
    · rw [hZY, hYt]
      have hne : Y.Nonempty := by rw [← Finset.card_pos, hYt]; omega
      obtain ⟨y, hy⟩ := hne
      obtain ⟨K, hKG, hKF, hK1, hKt, hKu, hKQ⟩ := hK y hy
      apply fL_ge_total S.hρ hQ0 hQm (hKF.2.trans (hKF.card_rgt S.hρ).symm) (S := rgt K) _ hKQ
      · have h1 : rgt J ⊆ Y.biUnion N ∪ Q i := by
          intro p hp
          obtain ⟨x, hx⟩ := mem_rgt.1 hp
          rw [Finset.mem_union]
          by_cases hpQ : p ∈ Q i
          · exact Or.inr hpQ
          · left
            have hxY : x ∈ Y := mem_lft.2 ⟨p, hx⟩
            refine Finset.mem_biUnion.2 ⟨x, hxY,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ hx, ?_⟩⟩
            have h2 : u p = A i := step_eq_of_not _ i (fun l hl hh =>
              hpQ (P_mono hQm (by omega : l + 1 ≤ i) hh))
            rw [h2]
            refine le_antisymm ?_ (hJA _ hx)
            obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
            exact hQl n (by omega) x hxY p (hJ hx) hpQ
        have h2 := S.hρ.mono h1
        rw [hF.2] at h2
        exact_mod_cast h2
      · intro p hp
        obtain ⟨x, hx⟩ := mem_rgt.1 hp
        have hxK : x ∈ lft K := mem_lft.2 ⟨p, hx⟩
        rw [hK1] at hxK
        exact Finset.mem_biUnion.2 ⟨x, Finset.mem_of_mem_erase hxK,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hKG hx, hKu _ hx⟩⟩
    · obtain ⟨y, hy, hyZ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hZ, hZY⟩)
      obtain ⟨K, hKG, hKF, hK1, hKt, hKu, hKQ⟩ := hK y hy
      have hF' := hKF.subset S.hρ (Finset.filter_subset (fun e => e.1 ∈ Z) K)
      have h1 : lft (K.filter (fun e => e.1 ∈ Z)) = Z := by
        ext z; rw [mem_lft]
        constructor
        · rintro ⟨p, hp⟩; exact (Finset.mem_filter.1 hp).2
        · intro hz
          have : z ∈ lft K := by
            rw [hK1]; exact Finset.mem_erase.2 ⟨fun h => hyZ (h ▸ hz), hZ hz⟩
          obtain ⟨p, hp⟩ := mem_lft.1 this
          exact ⟨p, Finset.mem_filter.2 ⟨hp, hz⟩⟩
      have h2 : (rgt (K.filter (fun e => e.1 ∈ Z))).card = Z.card := by
        rw [hF'.card_rgt S.hρ, ← hF'.1, h1]
      have h3 := fL_ge_card S.hρ hQ0 hQm (hKF.2.trans (hKF.card_rgt S.hρ).symm)
        (S' := rgt (K.filter (fun e => e.1 ∈ Z))) (T := t)
        (Finset.image_subset_image (Finset.filter_subset _ _)) hKQ
        (by rw [hKF.card_rgt S.hρ]; omega)
      rw [h2] at h3
      refine h3.trans (fL_mono S.hρ i t _ _ ?_)
      intro p hp
      obtain ⟨x, hx⟩ := mem_rgt.1 hp
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_biUnion.2 ⟨x, hx2,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hKG hx1, hKu _ hx1⟩⟩
  obtain ⟨N', h1, h2, h3⟩ := hall_shrink (fL_mono S.hρ i t) (fL_submod S.hρ i t) N hH
  have h4 := h3 Y (Finset.Subset.refl Y)
  rw [hYt] at h4
  have h5 : (Y.biUnion N').card ≤ t := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul Y _ 1 h2).trans ?_)
    simp [hYt]
  obtain ⟨h6, h7, h8⟩ := fL_extreme S.hρ hQ0 hQm h5 h4
  obtain ⟨K, hKF, hKr, hKc, hKY, hKN⟩ := exists_match (ρ := ρ) h2 h6 (Finset.Subset.refl _)
  have h9 : ∀ e ∈ K, e ∈ G ∧ c e = u e.2 := by
    intro e he
    exact (Finset.mem_filter.1 (h1 _ (hKN e he))).2
  have h10 : ∑ e ∈ K, c e = ∑ l ∈ range i, (A l - A (l + 1)) * (r l Y : ℝ) + A i * t := by
    rw [Finset.sum_congr rfl (fun e he => (h9 e he).2),
      sum_step K (fun l e => e.2 ∈ Q (l + 1)) i, hKc, h7]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have hl := Finset.mem_range.1 hl
    rw [filter_card S.hρ hKF, hKr, h8 (l + 1) (by omega), hQr l hl]
  have h11 := S.upper (fun e he => (h9 e he).1) hKF hKY hi le_rfl (S.hA i hi).le
  rw [h10, hKc, h7] at h11
  unfold W at h11
  have h12 : (t : ℝ) = r i Y + 1 := by exact_mod_cast ht.symm
  rw [h12] at h11
  have := S.hA i hi
  linarith

/-- Paper Proposition 5. -/
theorem ind : ∀ i ≤ k, Ind r ρ A G c i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro hi
    by_cases hi0 : i = 0
    · subst hi0; exact S.ind_zero
    intro J
    induction hn : J.card using Nat.strong_induction_on generalizing J with
    | _ n ih =>
      intro hJ hF hA
      by_contra hlt
      have key : ∀ y ∈ lft J, J.card ≤ r i ((lft J).erase y) + 1 := by
        intro y hy
        have hs : J.filter (fun e => e.1 ≠ y) ⊆ J := Finset.filter_subset _ _
        have hF' := hF.subset S.hρ hs
        have e : lft (J.filter (fun e => e.1 ≠ y)) = (lft J).erase y := by
          ext z; simp only [mem_lft, mem_filter, mem_erase]
          constructor
          · rintro ⟨p, a, b⟩; exact ⟨b, p, a⟩
          · rintro ⟨b, p, a⟩; exact ⟨p, a, b⟩
        have h1 := hF'.1
        rw [e] at h1
        have h2 := Finset.card_erase_add_one hy
        have h3 := hF.1
        have h4 := ih _ (by omega) (J.filter (fun e => e.1 ≠ y)) rfl (hs.trans hJ) hF'
          (fun e he => hA e (hs he))
        rw [e] at h4
        omega
      have hne : (lft J).Nonempty := by rw [← Finset.card_pos, hF.1]; omega
      obtain ⟨y, hy⟩ := hne
      have hmono : ∀ y, r i ((lft J).erase y) ≤ r i (lft J) :=
        fun y => (S.hr i hi).mono (Finset.erase_subset _ _)
      refine S.no_cover (by omega) hi (fun l hl => IH l hl (by omega)) hJ hF hA ?_ ?_
      · intro z hz
        have := key z hz; have := hmono z; omega
      · have := key y hy; have := hmono y; omega

end Setup

end RADO
