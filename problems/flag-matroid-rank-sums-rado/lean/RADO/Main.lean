import RADO.Bridge

/-! # Conjecture 3.18 of arXiv:2611.18989v1 is true -/

namespace RADO

open Set

universe u

section
variable {E : Type u} {k : ℕ}

/-- The flag as a sequence indexed by `ℕ`, with a rank 0 matroid put in front. -/
noncomputable def rr (M : Fin k → Matroid E) : ℕ → Finset E → ℕ
  | 0, _ => 0
  | n + 1, X => if h : n < k then rk (M ⟨n, h⟩) (X : Set E) else 0

/-- The weights as a sequence indexed by `ℕ`. -/
noncomputable def ext (z : ℝ) (a : Fin k → ℝ) : ℕ → ℝ
  | 0 => z
  | n + 1 => if h : n < k then a ⟨n, h⟩ else 0

theorem sum_ext (M : Fin k → Matroid E) (z : ℝ) (a : Fin k → ℝ) (X : Finset E) :
    ∑ l ∈ Finset.range (k + 1), ext z a l * (rr M l X : ℝ) = weightedRank M a (X : Set E) := by
  rw [Finset.sum_range_succ']
  simp only [rr, Nat.cast_zero, mul_zero, add_zero, weightedRank]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [ext, i.2]

theorem ext_pos {z : ℝ} (hz : 0 < z) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) {l : ℕ} (hl : l ≤ k) :
    0 < ext z a l := by
  cases l with
  | zero => exact hz
  | succ n => simp only [ext]; rw [dite_eq_left (by omega : n < k)]; exact ha _

theorem ext_nonneg {b : Fin k → ℝ} (hb : ∀ i, 0 ≤ b i) (l : ℕ) : 0 ≤ ext 0 b l := by
  cases l with
  | zero => exact le_rfl
  | succ n => simp only [ext]; split_ifs with h; exacts [hb _, le_rfl]

variable [DecidableEq E]

theorem feasible_iff {V : Type*} [Finite V] [DecidableEq V] (G : Set (E × V)) (hG : G.Finite)
    (N : Matroid V) (X : Finset E) (J : Finset (E × V)) :
    IsFeasible G N (X : Set E) J ↔ J ⊆ hG.toFinset ∧
      Feas (fun S : Finset V => rk N (S : Set V)) J ∧ lft J ⊆ X := by
  have e : {p | ∃ e ∈ J, e.2 = p} = ((rgt J : Finset V) : Set V) := by
    ext p; simp [rgt]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [e, indep_iff_rk] at h4
    have h5 : (rgt J).card = J.card := Finset.card_image_of_injOn (by
      intro a ha b hb hab
      by_contra hne
      exact (h2 a ha b hb hne).2 hab)
    refine ⟨fun x hx => hG.mem_toFinset.2 (h1 x hx), ⟨?_, h4.trans h5⟩, ?_⟩
    · apply Finset.card_image_of_injOn
      intro a ha b hb hab
      by_contra hne
      exact (h2 a ha b hb hne).1 hab
    · intro x hx
      obtain ⟨p, hp⟩ := mem_lft.1 hx
      exact Finset.mem_coe.1 (h3 _ hp)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx => hG.mem_toFinset.1 (h1 hx), ?_, ?_, ?_⟩
    · intro a ha b hb hne
      exact ⟨fun h => hne (h2.injFst ha hb h), fun h => hne (h2.injSnd (rankFn_rk N) ha hb h)⟩
    · intro a ha
      exact Finset.mem_coe.2 (h3 (mem_lft.2 ⟨a.2, ha⟩))
    · rw [e, indep_iff_rk, h2.card_rgt (rankFn_rk N)]
      exact h2.2

end

/-- Main theorem in its strong form: the same graph and matroid serve all nonnegative weights. -/
theorem rado_all_weights {E : Type u} [Finite E] {k : ℕ} {M : Fin k → Matroid E}
    (hM : IsFlagMatroid M) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) {V : Type*} [Finite V]
    {G : Set (E × V)} {c : E × V → ℝ} {N : Matroid V}
    (h : IsRadoValuationOf G c N (weightedRank M a)) :
    ∃ F : (Fin k → ℝ) → E × V → ℝ, ∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) →
      IsRadoValuationOf G (F b) N (weightedRank M b) := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite V
  let A : ℕ → ℝ := fun n => ∑ l ∈ Finset.Ico n (k + 1), ext 1 a l
  have hAd : ∀ l ≤ k, A l - A (l + 1) = ext 1 a l := by
    intro l hl
    simp only [A]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : l < k + 1)]; ring
  have hv : ∀ X : Finset E, ∑ l ∈ Finset.range (k + 1), (A l - A (l + 1)) * (rr M l X : ℝ) =
      weightedRank M a (X : Set E) := by
    intro X
    rw [← sum_ext M 1 a X]
    apply Finset.sum_congr rfl
    intro l hl
    rw [hAd l (by have := Finset.mem_range.1 hl; omega)]
  have hGf : G.Finite := Set.toFinite G
  have S : Setup (rr M) (fun T : Finset V => rk N (T : Set V)) A k hGf.toFinset c :=
    { hr := by
        intro l hl
        cases l with
        | zero => exact ⟨rfl, fun _ _ _ => le_rfl, fun _ _ => Nat.zero_le _, fun _ _ => le_rfl⟩
        | succ n =>
          have e : rr M (n + 1) = fun X : Finset E => rk (M ⟨n, by omega⟩) (X : Set E) := by
            funext X; simp only [rr]; rw [dite_eq_left (by omega : n < k)]
          rw [e]; exact rankFn_rk _
      r0 := fun X => rfl
      quot := by
        intro l i hl hi X Y hXY
        cases i with
        | zero =>
          obtain rfl : l = 0 := by omega
          exact le_rfl
        | succ i =>
          have hi' : i < k := by omega
          cases l with
          | zero =>
            simp only [rr, dite_eq_left hi', zero_add]
            exact rk_mono (Set.toFinite _) (Finset.coe_subset.2 hXY)
          | succ l =>
            have hl' : l < k := by omega
            simp only [rr, dite_eq_left hi', dite_eq_left hl']
            exact hM.rank_le (Finset.coe_subset.2 hXY) i hi' l (by omega)
      hρ := rankFn_rk N
      hA := fun l hl => by
        have h1 := hAd l hl
        have h2 := ext_pos (one_pos) ha hl
        linarith
      hAk := by simp [A]
      le := by
        intro X J hJ hF hX
        rw [hv]
        exact (h (X : Set E)).2 ⟨J, (feasible_iff G hGf N X J).2 ⟨hJ, hF, hX⟩, rfl⟩
      ex := by
        intro X
        obtain ⟨J, hJ, hw⟩ := (h (X : Set E)).1
        obtain ⟨h1, h2, h3⟩ := (feasible_iff G hGf N X J).1 hJ
        exact ⟨J, h1, h2, h3, by rw [hw, hv]⟩ }
  refine ⟨fun b e => ∑ i ∈ Finset.range (k + 1), if A i ≤ c e then ext 0 b i else 0, ?_⟩
  intro b hb X
  obtain ⟨X, rfl⟩ : ∃ X' : Finset E, (X' : Set E) = X := ⟨X.toFinset, by simp⟩
  obtain ⟨h1, h2⟩ := S.reweight (ext 0 b) (ext_nonneg hb)
  constructor
  · obtain ⟨J, hJ, hF, hX, hw⟩ := h2 X
    exact ⟨J, (feasible_iff G hGf N X J).2 ⟨hJ, hF, hX⟩, by rw [hw, sum_ext]⟩
  · rintro w ⟨J, hJ, rfl⟩
    obtain ⟨h3, h4, h5⟩ := (feasible_iff G hGf N X J).1 hJ
    have := h1 X J h3 h4 h5
    rwa [sum_ext] at this

/-- **Conjecture 3.18 of arXiv:2611.18989v1.** -/
theorem rado_conjecture : Statement.{u} := by
  intro E _ k M hM
  constructor
  · intro h
    exact ⟨fun _ => 1, fun _ => one_pos, h _ (fun _ => one_pos)⟩
  · rintro ⟨a, ha, V, hV, G, c, N, hN, h⟩ b hb
    obtain ⟨F, hF⟩ := rado_all_weights hM ha h
    exact ⟨V, hV, G, F b, N, hN, hF b (fun i => (hb i).le)⟩

end RADO

#print axioms RADO.rado_all_weights
#print axioms RADO.rado_conjecture
