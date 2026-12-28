import RADO.Induce

/-! One matching optimal at all levels (paper Proposition 6), and the reweighted valuation. -/

namespace RADO

open Finset

variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]

namespace Setup

variable {r : ℕ → Finset E → ℕ} {ρ : Finset V → ℕ} {A : ℕ → ℝ} {k : ℕ}
  {G : Finset (E × V)} {c : E × V → ℝ} (S : Setup r ρ A k G c)
include S

omit S [DecidableEq V] [Fintype V] in
/-- Removing coloops. -/
theorem exists_core {r' : Finset E → ℕ} (hr : RankFn r') (X : Finset E) :
    ∃ Z ⊆ X, r' X = r' Z + (X \ Z).card ∧ ∀ z ∈ Z, r' (Z.erase z) = r' Z := by
  induction hn : X.card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases h : ∀ z ∈ X, r' (X.erase z) = r' X
    · exact ⟨X, Finset.Subset.refl _, by simp, h⟩
    · push Not at h
      obtain ⟨x, hx, h⟩ := h
      have h1 := Finset.card_erase_add_one hx
      obtain ⟨Z, hZ, h2, h3⟩ := ih _ (by omega) (X.erase x) rfl
      refine ⟨Z, hZ.trans (Finset.erase_subset _ _), ?_, h3⟩
      have h4 := hr.mono (Finset.erase_subset x X)
      have h5 := hr.insert_le x (X.erase x)
      rw [Finset.insert_erase hx] at h5
      have h6 := Finset.card_sdiff_add_card_eq_card hZ
      have h7 := Finset.card_sdiff_add_card_eq_card (hZ.trans (Finset.erase_subset _ _))
      omega

theorem few_heavy {j : ℕ} (hj : j ≤ k) {X : Finset E} {J : Finset (E × V)} (hJ : J ⊆ G)
    (hF : Feas ρ J) (hX : lft J ⊆ X) : (J.filter (fun e => A (j + 1) < c e)).card ≤ r j X := by
  obtain ⟨Z, hZ, h1, h2⟩ := exists_core (S.hr j hj) X
  let F := cl ρ (Nb G c A j Z)
  have hFr : ρ F = r j Z := by rw [S.hρ.rk_cl]; exact S.rk_Nb hj (S.ind j hj) h2
  have h3 : J.filter (fun e => A (j + 1) < c e) ⊆
      J.filter (fun e => e.1 ∈ X \ Z) ∪ J.filter (fun e => e.2 ∈ F) := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hZe : e.1 ∈ Z
    · right
      refine ⟨he1, ?_⟩
      by_contra hn
      exact absurd (S.light hj (S.ind j hj) h2 (x := e.1) (p := e.2) hZe (hJ he1) hn)
        (not_le.2 he2)
    · left
      exact ⟨he1, Finset.mem_sdiff.2 ⟨hX (mem_lft.2 ⟨e.2, he1⟩), hZe⟩⟩
  have h4 : (J.filter (fun e => e.1 ∈ X \ Z)).card ≤ (X \ Z).card := by
    rw [← (hF.subset S.hρ (Finset.filter_subset _ _)).1]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨p, hp⟩ := mem_lft.1 hx
    exact (Finset.mem_filter.1 hp).2
  have h5 : (J.filter (fun e => e.2 ∈ F)).card ≤ r j Z := by
    rw [filter_card S.hρ hF, ← hFr,
      ← S.hρ.indep_subset (hF.2.trans (hF.card_rgt S.hρ).symm) Finset.inter_subset_left]
    exact S.hρ.mono Finset.inter_subset_right
  have h6 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
  omega

/-- Paper Proposition 6. -/
theorem joint (X : Finset E) : ∃ J ⊆ G, Feas ρ J ∧ lft J ⊆ X ∧ (∀ e ∈ J, A k ≤ c e) ∧
    ∀ i ≤ k, (J.filter (fun e => A i ≤ c e)).card = r i X := by
  obtain ⟨J, hJ, hF, hX, hc, hW, hJA⟩ := S.opt X le_rfl
  have hA : ∀ l < k, A (l + 1) < A l := fun l hl => S.hA l hl.le
  obtain ⟨h1, h2⟩ := tight (A := A) J (fun l e => A (l + 1) < c e) (c := c) (i := k)
    (s := fun l => r l X) hA
    (fun e he => (S.edge_le hJ hF e he).trans (S.hA 0 (Nat.zero_le k)).le)
    (fun l _ e _ hn => not_lt.1 hn) (fun l hl => S.few_heavy hl.le hJ hF hX)
    (by rw [hW, hc]; rfl)
  refine ⟨J, hJ, hF, hX, hJA, fun i hi => ?_⟩
  by_cases hik : i = k
  · subst hik
    rw [Finset.filter_true_of_mem hJA, hc]
  · rw [← h2 i (by omega)]
    congr 1
    apply Finset.filter_congr
    intro e he
    constructor
    · intro h; exact (S.hA i hi).trans_le h
    · intro h
      -- monotone version of the predicate, cut off at `k`
      have h3 : A i ≤ step A (fun l => A (min l k + 1) < c e) k :=
        step_ge_of _ k hA (fun l m hlm hl => (S.A_anti (by omega) (by omega)).trans_lt hl) hi
          (by rwa [min_eq_left hi])
      have h4 : step A (fun l => A (min l k + 1) < c e) k = step A (fun l => A (l + 1) < c e) k := by
        unfold step
        congr 1
        apply Finset.sum_congr rfl
        intro l hl
        simp only [min_eq_left (Finset.mem_range.1 hl).le]
      rw [h4, ← h1 e he] at h3
      exact h3

/-- Paper Step 5: new positive weights `b 1, ..., b k` on the levels. -/
theorem reweight (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∀ X, ∀ J ⊆ G, Feas ρ J → lft J ⊆ X → ∑ e ∈ J, (∑ i ∈ range (k + 1),
      if A i ≤ c e then b i else 0) ≤ ∑ i ∈ range (k + 1), b i * (r i X : ℝ)) ∧
    ∀ X, ∃ J ⊆ G, Feas ρ J ∧ lft J ⊆ X ∧ ∑ e ∈ J, (∑ i ∈ range (k + 1),
      if A i ≤ c e then b i else 0) = ∑ i ∈ range (k + 1), b i * (r i X : ℝ) := by
  have key : ∀ J : Finset (E × V), ∑ e ∈ J, (∑ i ∈ range (k + 1),
      if A i ≤ c e then b i else 0) =
      ∑ i ∈ range (k + 1), b i * ((J.filter (fun e => A i ≤ c e)).card : ℝ) := by
    intro J
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  constructor
  · intro X J hJ hF hX
    rw [key]
    apply Finset.sum_le_sum
    intro i hi
    have hi : i ≤ k := by have := Finset.mem_range.1 hi; omega
    have hs : J.filter (fun e => A i ≤ c e) ⊆ J := Finset.filter_subset _ _
    have h1 := S.ind i hi _ (hs.trans hJ) (hF.subset S.hρ hs)
      (fun e he => (Finset.mem_filter.1 he).2)
    have h2 := (S.hr i hi).mono ((Finset.image_subset_image hs).trans hX)
    apply mul_le_mul_of_nonneg_left _ (hb i)
    exact_mod_cast h1.trans h2
  · intro X
    obtain ⟨J, hJ, hF, hX, -, h⟩ := S.joint X
    refine ⟨J, hJ, hF, hX, ?_⟩
    rw [key]
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i (by have := Finset.mem_range.1 hi; omega)]

end Setup

end RADO
