import PTDMAXP.Homog
import PTDMAXP.Shared

/-! # Section 2: contacts (paper Lemma 3) -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

/-- `M` contacts `(y k, v k)` of the line `L`. -/
structure Ct (G : SimpleGraph V) (𝓛 : Finset (Finset V)) (M : ℕ) (L : Finset V) (y v : ℕ → V) :
    Prop where
  yL : ∀ k < M, y k ∈ L
  only : ∀ k < M, ∀ T ∈ 𝓛, y k ∈ T → T = L
  vB : ∀ k < M, ∃ T ∈ 𝓛, v k ∈ T
  vL : ∀ k < M, v k ∉ L
  adj : ∀ k < M, G.Adj (y k) (v k)
  nadj : ∀ k l, k < M → l < M → k ≠ l → ¬ G.Adj (y k) (v l)
  yne : ∀ k l, k < l → l < M → y k ≠ y l
  vne : ∀ k l, k < l → l < M → v k ≠ v l
  vv : ∀ k l, k < M → l < M → ¬ G.Adj (v k) (v l)

/-- There is no `(h, c0)`-pick for the family `𝓛` in `X`. -/
def NoPick (G : SimpleGraph V) (h c0 : ℕ) (𝓛 : Finset (Finset V)) (X : Finset V) : Prop :=
  ∀ L ∈ 𝓛, ∀ S : Finset (Finset V), #S ≤ h → L ∉ S → (∀ T ∈ S, IsLine G T) →
    ∀ F ⊆ L ∩ X, (∀ y ∈ F, ∀ T ∈ S, y ∉ T) →
      (∀ y ∈ F, ∀ T ∈ 𝓛, ∀ u ∈ T ∩ X, G.Adj y u → u ∈ L ∨ ∃ T ∈ S, u ∈ T) →
      #F + c0 ≤ #(L ∩ X)

theorem lemma3 (r M μ : ℕ) : ∃ h c0, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), KF G r →
    ∀ (𝓛 : Finset (Finset V)) (X : Finset V), (∀ L ∈ 𝓛, IsLine G L) → NoPick G h c0 𝓛 X →
      ∀ L ∈ 𝓛, #(Shared 𝓛 X L) < μ → ∃ y v, Ct G 𝓛 M L y v := by
  obtain ⟨N2, hN2⟩ := tree 3 (M + r + 3) (by omega)
  obtain ⟨N1, hN1⟩ := tree 2 (M + N2 + r + 3) (by omega)
  refine ⟨N2, N1 + N2 * r + μ, fun V _ G hF 𝓛 X hl hno L hL hμ => ?_⟩
  by_contra hcon
  obtain ⟨x0, -⟩ : L.Nonempty := by
    have h1 := hno L hL ∅ (by simp) (by simp) (by simp) ∅ (by simp) (by simp) (by simp)
    have h2 := card_le_card (inter_subset_left (s₁ := L) (s₂ := X))
    rw [card_empty] at h1
    exact card_pos.1 (by omega)
  have : Nonempty V := ⟨x0⟩
  -- first case of the paper excluded: a large set of pairs in one line `Ω`
  have step : ∀ S : Finset (Finset V), #S ≤ N2 → L ∉ S → (∀ T ∈ S, IsLine G T) →
      ∃ Ω ∉ S, Ω ≠ L ∧ IsLine G Ω ∧ ∃ y u : ℕ → V, ∀ k < N2,
        y k ∈ L ∧ (∀ T ∈ 𝓛, y k ∈ T → T = L) ∧ (∃ T ∈ 𝓛, u k ∈ T) ∧ u k ∉ L ∧ u k ∈ Ω ∧
        G.Adj (y k) (u k) ∧ ∀ l < k, y l ≠ y k ∧ u l ≠ u k := by
    intro S hS hLS hSl
    let F := (L ∩ X).filter fun y => (∀ T ∈ S, y ∉ T) ∧
      ∀ T ∈ 𝓛, ∀ u ∈ T ∩ X, G.Adj y u → u ∈ L ∨ ∃ T ∈ S, u ∈ T
    have h1 := hno L hL S hS hLS hSl F (filter_subset _ _) (fun y hy => (mem_filter.1 hy).2.1)
      fun y hy => (mem_filter.1 hy).2.2
    let Y := (((L ∩ X) \ F) \ S.biUnion fun T => L ∩ T) \ Shared 𝓛 X L
    have hY : N1 ≤ #Y := by
      have c1 := le_card_sdiff F (L ∩ X)
      have c2 := le_card_sdiff (S.biUnion fun T => L ∩ T) ((L ∩ X) \ F)
      have c3 := le_card_sdiff (Shared 𝓛 X L) (((L ∩ X) \ F) \ S.biUnion fun T => L ∩ T)
      have c4 := card_biUnion_le_card_mul S (fun T => L ∩ T) r fun T hT =>
        F2 hF (hl L hL) (hSl T hT) fun e => hLS (e ▸ hT)
      have c5 := Nat.mul_le_mul_right r hS
      change N1 ≤ #((((L ∩ X) \ F) \ S.biUnion fun T => L ∩ T) \ Shared 𝓛 X L)
      omega
    have hYp : ∀ y ∈ Y, y ∈ L ∧ (∀ T ∈ 𝓛, y ∈ T → T = L) ∧ ∃ u, (∃ T ∈ 𝓛, u ∈ T) ∧ G.Adj y u ∧
        u ∉ L ∧ ∀ T ∈ S, u ∉ T := by
      intro y hy
      obtain ⟨hy, y3⟩ := mem_sdiff.1 hy
      obtain ⟨hy, y2⟩ := mem_sdiff.1 hy
      obtain ⟨hy, y1⟩ := mem_sdiff.1 hy
      have hyL := (mem_inter.1 hy).1
      have hyS : ∀ T ∈ S, y ∉ T := fun T hT hyT =>
        y2 (mem_biUnion.2 ⟨T, hT, mem_inter.2 ⟨hyL, hyT⟩⟩)
      refine ⟨hyL, fun T hT hyT => ?_, ?_⟩
      · by_contra hne
        exact y3 (mem_filter.2 ⟨hy, T, hT, hne, hyT⟩)
      · by_contra hu
        push Not at hu
        refine y1 (mem_filter.2 ⟨hy, hyS, fun T hT u hu' hadj => ?_⟩)
        by_cases huL : u ∈ L
        · exact .inl huL
        · exact .inr (hu u ⟨T, hT, (mem_inter.1 hu').1⟩ hadj huL)
    obtain ⟨y, y1, y2⟩ := exists_seq Y N1 hY x0
    have : ∀ k, ∃ u, k < N1 → (∃ T ∈ 𝓛, u ∈ T) ∧ G.Adj (y k) u ∧ u ∉ L ∧ ∀ T ∈ S, u ∉ T := by
      intro k
      by_cases hk : k < N1
      · obtain ⟨u, hu⟩ := (hYp _ (y1 k hk)).2.2
        exact ⟨u, fun _ => hu⟩
      · exact ⟨x0, fun h => absurd h hk⟩
    choose u hu using this
    obtain ⟨α, β, γ, hre, hom⟩ := hN1 ![fun _ _ s _ _ t => G.Adj (u s) (y t),
      fun _ _ s _ _ t => G.Adj (u s) (u t)]
    set Q := M + N2 + r + 3 with hQ
    have h0 : (0 : ℕ) < Q := by omega
    set g := γ 0 0
    have g1 : ∀ s < Q, g s < N1 := hre.c 0 h0 0 h0
    have g2 : ∀ s t, s < t → t < Q → g s < g t := hre.c' 0 h0 0 h0
    have k1 : ∀ s t s' t', s < Q → t < Q → s' < Q → t' < Q →
        ((s < t ↔ s' < t') ∧ (t < s ↔ t' < s')) → G.Adj (u (g s)) (y (g t)) →
        G.Adj (u (g s')) (y (g t')) := fun s t s' t' hs ht hs' ht' hst =>
      hom 0 0 0 s 0 0 t 0 0 s' 0 0 t' ⟨h0, h0, hs, h0, h0, ht⟩ ⟨h0, h0, hs', h0, h0, ht'⟩
        (by unfold ST; omega)
    have k2 : ∀ s t s' t', s < Q → t < Q → s' < Q → t' < Q →
        ((s < t ↔ s' < t') ∧ (t < s ↔ t' < s')) → G.Adj (u (g s)) (u (g t)) →
        G.Adj (u (g s')) (u (g t')) := fun s t s' t' hs ht hs' ht' hst =>
      hom 1 0 0 s 0 0 t 0 0 s' 0 0 t' ⟨h0, h0, hs, h0, h0, ht⟩ ⟨h0, h0, hs', h0, h0, ht'⟩
        (by unfold ST; omega)
    have yL : ∀ s < Q, y (g s) ∈ L := fun s hs => (hYp _ (y1 _ (g1 s hs))).1
    have yy : ∀ s t, s < t → t < Q → y (g s) ≠ y (g t) := fun s t hst ht =>
      y2 _ _ (g2 s t hst ht) (g1 t ht)
    have n1 : ∀ s t, s < Q → t < Q → s ≠ t → ¬ G.Adj (y (g t)) (u (g s)) := by
      intro s t hs ht hst h
      rcases lt_or_gt_of_ne hst with h' | h'
      · exact (hu _ (g1 0 h0)).2.2.1 (F1seq hF (hl L hL) yy 1 Q le_rfl (by omega) fun k a b =>
          ⟨yL k b, k1 s t 0 k hs ht h0 b (by omega) h.symm⟩)
      · exact (hu _ (g1 (Q - 1) (by omega))).2.2.1 (F1seq hF (hl L hL) yy 0 (Q - 1) (by omega)
          (by omega) fun k a b =>
          ⟨yL k (by omega), k1 s t (Q - 1) k hs ht (by omega) (by omega) (by omega) h.symm⟩)
    have uu : ∀ s t, s < t → t < Q → u (g s) ≠ u (g t) := fun s t hst ht e =>
      n1 t s ht (by omega) (by omega) (e ▸ (hu _ (g1 s (by omega))).2.1)
    by_cases hc : G.Adj (u (g 0)) (u (g 1))
    · have all : ∀ s t, s < t → t < Q → G.Adj (u (g s)) (u (g t)) := fun s t hst ht =>
        k2 0 1 s t h0 (by omega) (by omega) ht (by omega) hc
      obtain ⟨Ω, hΩ, hΩl⟩ := exists_line (G := G) ((range Q).image fun s => u (g s)) (by
        intro a ha b hb hab
        obtain ⟨s, hs, rfl⟩ := mem_image.1 ha
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hb
        rw [mem_range] at hs ht
        rcases lt_trichotomy s t with h | h | h
        · exact all s t h ht
        · exact absurd (by rw [h]) hab
        · exact (all t s h hs).symm)
      have hΩ' : ∀ s < Q, u (g s) ∈ Ω := fun s hs => hΩ (mem_image.2 ⟨s, mem_range.2 hs, rfl⟩)
      refine ⟨Ω, fun h => (hu _ (g1 0 h0)).2.2.2 Ω h (hΩ' 0 h0),
        fun h => (hu _ (g1 0 h0)).2.2.1 (h ▸ hΩ' 0 h0), hΩl, fun k => y (g k), fun k => u (g k),
        fun k hk => ?_⟩
      have hk' : k < Q := by omega
      obtain ⟨a1, a2, a3, -⟩ := hu _ (g1 k hk')
      exact ⟨yL k hk', (hYp _ (y1 _ (g1 k hk'))).2.1, a1, a3, hΩ' k hk', a2,
        fun l hl => ⟨yy l k hl hk', uu l k hl hk'⟩⟩
    · exfalso
      refine hcon ⟨fun k => y (g k), fun k => u (g k), ?_⟩
      have lt : ∀ k, k < M → k < Q := fun k hk => by omega
      refine ⟨fun k hk => yL k (lt k hk), fun k hk => (hYp _ (y1 _ (g1 k (lt k hk)))).2.1,
        fun k hk => (hu _ (g1 k (lt k hk))).1, fun k hk => (hu _ (g1 k (lt k hk))).2.2.1,
        fun k hk => (hu _ (g1 k (lt k hk))).2.1, fun k l hk hl hkl => n1 l k (lt l hl) (lt k hk)
          hkl.symm, fun k l hkl hl => yy k l hkl (lt l hl), fun k l hkl hl => uu k l hkl (lt l hl),
        fun k l hk hl h => ?_⟩
      rcases lt_trichotomy k l with h' | h' | h'
      · exact hc (k2 k l 0 1 (lt k hk) (lt l hl) h0 (by omega) (by omega) h)
      · subst h'; exact G.loopless.irrefl _ h
      · exact hc (k2 l k 0 1 (lt l hl) (lt k hk) h0 (by omega) (by omega) h.symm)
  -- many lines `Ω`
  obtain ⟨s, s1, s2⟩ := greedy (α := Finset V × (ℕ → V) × (ℕ → V)) N2
    (fun _ x => x.1 ≠ L ∧ IsLine G x.1 ∧ ∀ k < N2,
        x.2.1 k ∈ L ∧ (∀ T ∈ 𝓛, x.2.1 k ∈ T → T = L) ∧ (∃ T ∈ 𝓛, x.2.2 k ∈ T) ∧ x.2.2 k ∉ L ∧
        x.2.2 k ∈ x.1 ∧ G.Adj (x.2.1 k) (x.2.2 k) ∧ ∀ l < k, x.2.1 l ≠ x.2.1 k ∧ x.2.2 l ≠ x.2.2 k)
    (fun _ _ x x' => x.1 ≠ x'.1) (by
      intro t ht s hs _
      obtain ⟨Ω, a1, a2, a3, y, u, a4⟩ := step ((range t).image fun i => (s i).1)
        (card_image_le.trans (by simp; omega)) (by
          intro h
          obtain ⟨i, hi, e⟩ := mem_image.1 h
          exact (hs i (mem_range.1 hi)).1 e) (by
          intro T hT
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hT
          exact (hs i (mem_range.1 hi)).2.1)
      exact ⟨(Ω, y, u), ⟨a2, a3, a4⟩, fun i hi e => a1 (mem_image.2 ⟨i, mem_range.2 hi, e⟩)⟩)
  obtain ⟨α, β, γ, hre, hom⟩ := hN2 ![
    fun e _ i f _ j => G.Adj ((s e).2.2 i) ((s f).2.2 j),
    fun e _ i f _ j => G.Adj ((s e).2.2 i) ((s f).2.1 j),
    fun e _ i f _ j => (s e).2.1 i = (s f).2.1 j]
  set Q := M + r + 3 with hQ
  have h0 : (0 : ℕ) < Q := by omega
  have k1 : Hom Q fun e p i f q j => G.Adj ((s (α e)).2.2 (γ e p i)) ((s (α f)).2.2 (γ f q j)) :=
    hom 0
  have k2 : Hom Q fun e p i f q j => G.Adj ((s (α e)).2.2 (γ e p i)) ((s (α f)).2.1 (γ f q j)) :=
    hom 1
  have k3 : Hom Q fun e p i f q j => (s (α e)).2.1 (γ e p i) = (s (α f)).2.1 (γ f q j) := hom 2
  have A : ∀ e < Q, (s (α e)).1 ≠ L ∧ IsLine G (s (α e)).1 := fun e he =>
    ⟨(s1 _ (hre.a e he)).1, (s1 _ (hre.a e he)).2.1⟩
  have B := fun e (he : e < Q) i (hi : i < Q) =>
    (s1 _ (hre.a e he)).2.2 _ (hre.c e he 0 h0 i hi)
  have D := fun e (he : e < Q) i j (hij : i < j) (hj : j < Q) =>
    (B e he j hj).2.2.2.2.2.2 _ (hre.c' e he 0 h0 i j hij hj)
  have ne : ∀ e f, e < Q → f < Q → e ≠ f → (s (α e)).1 ≠ (s (α f)).1 := by
    intro e f he hf hef
    rcases lt_or_gt_of_ne hef with h | h
    · exact s2 _ _ (hre.a' e f h hf) (hre.a f hf)
    · exact (s2 _ _ (hre.a' f e h he) (hre.a e he)).symm
  have n1 : ∀ e f, e < Q → f < Q → e ≠ f →
      ¬ G.Adj ((s (α e)).2.2 (γ e 0 0)) ((s (α f)).2.2 (γ f 0 0)) := by
    intro e f he hf hef h
    exact ne e f he hf hef (F2seq hF (A e he).2 (A f hf).2 (fun i j hij hj => (D e he i j hij hj).2)
      0 Q le_rfl (by omega) fun i a b => ⟨(B e he i b).2.2.2.2.1,
        F1seq hF (A f hf).2 (fun i j hij hj => (D f hf i j hij hj).2) 0 Q le_rfl (by omega)
          fun j a' b' => ⟨(B f hf j b').2.2.2.2.1,
            k1 e 0 0 f 0 0 e 0 i f 0 j (by omega) (by omega) (by unfold ST; omega) h⟩⟩)
  have n2 : ∀ e f, e < Q → f < Q → e ≠ f →
      ¬ G.Adj ((s (α e)).2.2 (γ e 0 0)) ((s (α f)).2.1 (γ f 0 0)) := by
    intro e f he hf hef h
    exact (B e he 0 h0).2.2.2.1 (F1seq hF (hl L hL) (fun i j hij hj => (D f hf i j hij hj).1) 0 Q
      le_rfl (by omega) fun j a' b' => ⟨(B f hf j b').1,
            k2 e 0 0 f 0 0 e 0 0 f 0 j (by omega) (by omega) (by unfold ST; omega) h⟩)
  have n3 : ∀ e f, e < Q → f < Q → e ≠ f →
      (s (α e)).2.1 (γ e 0 0) ≠ (s (α f)).2.1 (γ f 0 0) := by
    intro e f he hf hef h
    exact (D f hf 0 1 (by omega) (by omega)).1 (h.symm.trans
      (k3 e 0 0 f 0 0 e 0 0 f 0 1 (by omega) (by omega) (by unfold ST; omega) h))
  have lt : ∀ k, k < M → k < Q := fun k hk => by omega
  refine hcon ⟨fun k => (s (α k)).2.1 (γ k 0 0), fun k => (s (α k)).2.2 (γ k 0 0),
    fun k hk => (B k (lt k hk) 0 h0).1, fun k hk => (B k (lt k hk) 0 h0).2.1,
    fun k hk => (B k (lt k hk) 0 h0).2.2.1, fun k hk => (B k (lt k hk) 0 h0).2.2.2.1,
    fun k hk => (B k (lt k hk) 0 h0).2.2.2.2.2.1,
    fun k l hk hl hkl h => n2 l k (lt l hl) (lt k hk) hkl.symm h.symm,
    fun k l hkl hl => n3 k l (lt k (by omega)) (lt l hl) (by omega), fun k l hkl hl e => ?_,
    fun k l hk hl h => ?_⟩
  · refine n2 k l (lt k (by omega)) (lt l hl) (by omega) ?_
    rw [e]
    exact (B l (lt l hl) 0 h0).2.2.2.2.2.1.symm
  · by_cases e : k = l
    · subst e; exact G.loopless.irrefl _ h
    · exact n1 k l (lt k hk) (lt l hl) e h

end PTDMAXP
