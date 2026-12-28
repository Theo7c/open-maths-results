import PTDMAXP.Bl

/-! # Case A: a large family of fans gives an induced `mP_8` -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

/-- Fans `T e` with lines `R e p`, their contacts `(y e p, v e p)` with `v e p ∈ T e`, and further
contacts `(Y e p s, W e p s)` of `R e p`. `U e` is the line `Υ` of a closed fan. -/
structure FanFam (G : SimpleGraph V) (𝓛 : Finset (Finset V)) (m0 M : ℕ) (T U : ℕ → Finset V)
    (R : ℕ → ℕ → Finset V) (y v : ℕ → ℕ → V) (Y W : ℕ → ℕ → ℕ → V) : Prop where
  T1 : ∀ e < M, T e ∈ 𝓛
  T2 : ∀ e f, e < f → f < M → T e ≠ T f
  R1 : ∀ e < M, ∀ p < M, R e p ∈ 𝓛
  R2 : ∀ e < M, ∀ p q, p < q → q < M → R e p ≠ R e q
  y1 : ∀ e < M, ∀ p < M, y e p ∈ R e p
  y2 : ∀ e < M, ∀ p < M, ∀ L ∈ 𝓛, y e p ∈ L → L = R e p
  v1 : ∀ e < M, ∀ p < M, v e p ∈ T e
  v2 : ∀ e < M, ∀ p < M, v e p ∉ R e p
  v3 : ∀ e < M, ∀ p q, p < q → q < M → v e p ≠ v e q
  yv : ∀ e < M, ∀ p < M, G.Adj (y e p) (v e p)
  U1 : ∀ e < M, (∀ p q, p < q → q < M → ¬ G.Adj (y e p) (y e q)) ∨
    (IsLine G (U e) ∧ ∀ p < M, y e p ∈ U e)
  U2 : ∀ e f, e < f → f < M → ∀ p < M, y f p ∉ U e
  ct : ∀ e < M, ∀ p < M, Ct G 𝓛 M (R e p) (Y e p) (W e p)
  c1 : ∀ e < M, ∀ p < M, ∀ s < M, ¬ G.Adj (y e p) (W e p s) ∧ ¬ G.Adj (v e p) (W e p s) ∧
    ¬ G.Adj (v e p) (Y e p s) ∧ y e p ≠ Y e p s
  hub : ∀ e < M, ∀ p < M, ∀ f < M, ∀ q < M, R e p ≠ R f q → ∀ S : Finset ℕ,
    (∀ s ∈ S, s < M ∧ G.Adj (y f q) (W e p s)) → #S ≤ m0

theorem FanFam.reindex {𝓛 : Finset (Finset V)} {m0 N Q : ℕ} {T U R y v Y W}
    (H : FanFam G 𝓛 m0 N T U R y v Y W) {α β γ} (h : Reindex N Q α β γ) :
    FanFam G 𝓛 m0 Q (fun e => T (α e)) (fun e => U (α e)) (fun e p => R (α e) (β e p))
      (fun e p => y (α e) (β e p)) (fun e p => v (α e) (β e p))
      (fun e p s => Y (α e) (β e p) (γ e p s)) (fun e p s => W (α e) (β e p) (γ e p s)) where
  T1 e he := H.T1 _ (h.a e he)
  T2 e f hef hf := H.T2 _ _ (h.a' e f hef hf) (h.a f hf)
  R1 e he p hp := H.R1 _ (h.a e he) _ (h.b e he p hp)
  R2 e he p q hpq hq := H.R2 _ (h.a e he) _ _ (h.b' e he p q hpq hq) (h.b e he q hq)
  y1 e he p hp := H.y1 _ (h.a e he) _ (h.b e he p hp)
  y2 e he p hp := H.y2 _ (h.a e he) _ (h.b e he p hp)
  v1 e he p hp := H.v1 _ (h.a e he) _ (h.b e he p hp)
  v2 e he p hp := H.v2 _ (h.a e he) _ (h.b e he p hp)
  v3 e he p q hpq hq := H.v3 _ (h.a e he) _ _ (h.b' e he p q hpq hq) (h.b e he q hq)
  yv e he p hp := H.yv _ (h.a e he) _ (h.b e he p hp)
  U1 e he := (H.U1 _ (h.a e he)).imp
    (fun h' p q hpq hq => h' _ _ (h.b' e he p q hpq hq) (h.b e he q hq))
    fun h' => ⟨h'.1, fun p hp => h'.2 _ (h.b e he p hp)⟩
  U2 e f hef hf p hp := H.U2 _ _ (h.a' e f hef hf) (h.a f hf) _ (h.b f hf p hp)
  ct e he p hp := (H.ct _ (h.a e he) _ (h.b e he p hp)).comp (γ e p) (h.c e he p hp)
    fun k l hkl hl => (h.c' e he p hp k l hkl hl).ne
  c1 e he p hp s hs := H.c1 _ (h.a e he) _ (h.b e he p hp) _ (h.c e he p hp s hs)
  hub e he p hp f hf q hq hne S hS := by
    rw [← card_image_of_injOn (f := γ e p) (s := S)]
    · refine H.hub _ (h.a e he) _ (h.b e he p hp) _ (h.a f hf) _ (h.b f hf q hq) hne _ ?_
      intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
      exact ⟨h.c e he p hp t (hS t ht).1, (hS t ht).2⟩
    · intro s hs t ht hst
      have a1 := (hS s hs).1
      have a2 := (hS t ht).1
      rcases lt_trichotomy s t with h' | h' | h'
      · exact absurd hst (h.c' e he p hp s t h' a2).ne
      · exact h'
      · exact absurd hst (h.c' e he p hp t s h' a1).ne'

theorem coreA (r m m0 : ℕ) : ∃ N, ∀ (V : Type) (G : SimpleGraph V), KF G r →
    ∀ 𝓛 : Finset (Finset V), (∀ L ∈ 𝓛, IsLine G L ∧ 8 * m * r + 1 < #L) →
    ∀ T U R y v Y W, FanFam G 𝓛 m0 N T U R y v Y W → (eightPaths m).IsIndContained G := by
  obtain ⟨N, hN⟩ := tree 13 (r + m + m0 + 5) (by omega)
  refine ⟨N, fun V G hF 𝓛 hl T0 U0 R0 y0 v0 Y0 W0 H0 => ?_⟩
  obtain ⟨α, β, γ, hre, hom⟩ := hN ![
    fun e p _ f q _ => R0 e p = R0 f q, fun e p _ f _ _ => y0 e p ∈ T0 f,
    fun e p _ f q _ => v0 e p ∈ R0 f q, fun e p _ f q _ => G.Adj (v0 e p) (v0 f q),
    fun e p _ f q _ => G.Adj (y0 e p) (v0 f q), fun e p _ f q _ => G.Adj (y0 e p) (y0 f q),
    fun e p _ f q t => G.Adj (y0 e p) (W0 f q t), fun e p _ f q t => G.Adj (y0 e p) (Y0 f q t),
    fun e p s f q t => G.Adj (Y0 e p s) (Y0 f q t), fun e p s f q t => G.Adj (W0 e p s) (Y0 f q t),
    fun e p s f q t => G.Adj (W0 e p s) (W0 f q t), fun e p _ f q t => G.Adj (v0 e p) (W0 f q t),
    fun e p _ f q t => G.Adj (v0 e p) (Y0 f q t)]
  have H := H0.reindex hre
  set Q := r + m + m0 + 5 with hQ
  set T := fun e => T0 (α e)
  set U := fun e => U0 (α e)
  set R := fun e p => R0 (α e) (β e p)
  set y := fun e p => y0 (α e) (β e p)
  set v := fun e p => v0 (α e) (β e p)
  set Y := fun e p s => Y0 (α e) (β e p) (γ e p s)
  set W := fun e p s => W0 (α e) (β e p) (γ e p s)
  have k0 : Hom Q fun e p _ f q _ => R e p = R f q := hom 0
  have k1 : Hom Q fun e p _ f _ _ => y e p ∈ T f := hom 1
  have k2 : Hom Q fun e p _ f q _ => v e p ∈ R f q := hom 2
  have k3 : Hom Q fun e p _ f q _ => G.Adj (v e p) (v f q) := hom 3
  have k4 : Hom Q fun e p _ f q _ => G.Adj (y e p) (v f q) := hom 4
  have k5 : Hom Q fun e p _ f q _ => G.Adj (y e p) (y f q) := hom 5
  have k6 : Hom Q fun e p _ f q t => G.Adj (y e p) (W f q t) := hom 6
  have k7 : Hom Q fun e p _ f q t => G.Adj (y e p) (Y f q t) := hom 7
  have k8 : Hom Q fun e p s f q t => G.Adj (Y e p s) (Y f q t) := hom 8
  have k9 : Hom Q fun e p s f q t => G.Adj (W e p s) (Y f q t) := hom 9
  have k10 : Hom Q fun e p s f q t => G.Adj (W e p s) (W f q t) := hom 10
  have k11 : Hom Q fun e p _ f q t => G.Adj (v e p) (W f q t) := hom 11
  have k12 : Hom Q fun e p _ f q t => G.Adj (v e p) (Y f q t) := hom 12
  clear_value T U R y v Y W
  clear hom hre H0 hN
  have ln : ∀ L ∈ 𝓛, IsLine G L := fun L hL => (hl L hL).1
  have n0 : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → ¬ (e = f ∧ p = q) → R e p ≠ R f q := by
    intro e p f q he hp hf hq hne h
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact H.R2 e he p q h' hq h
      · omega
      · exact H.R2 e he q p h' hp h.symm
    · exact H.R2 f hf 0 1 (by omega) (by omega)
        ((k0 e p 0 f q 0 e 0 0 f 0 0 (by omega) (by omega) (by unfold ST; omega) h).symm.trans
          (k0 e p 0 f q 0 e 0 0 f 1 0 (by omega) (by omega) (by unfold ST; omega) h))
  have yne : ∀ e < Q, ∀ p q, p < q → q < Q → y e p ≠ y e q := fun e he p q hpq hq h =>
    H.R2 e he p q hpq hq (H.y2 e he q hq _ (H.R1 e he p (by omega))
      (h ▸ H.y1 e he p (by omega)))
  have n1 : ∀ e p f, e < Q → p < Q → f < Q → y e p ∉ T f := by
    intro e p f he hp hf h
    by_cases hef : e = f
    · subst hef
      exact H.v2 e he p hp (H.y2 e he p hp _ (H.T1 e he) h ▸ H.v1 e he p hp)
    · have a1 := H.y2 e he 0 (by omega) _ (H.T1 f hf)
        (k1 e p 0 f 0 0 e 0 0 f 0 0 (by omega) (by omega) (by unfold ST; omega) h)
      have a2 := H.y2 e he 1 (by omega) _ (H.T1 f hf)
        (k1 e p 0 f 0 0 e 1 0 f 0 0 (by omega) (by omega) (by unfold ST; omega) h)
      exact H.R2 e he 0 1 (by omega) (by omega) (a1.symm.trans a2)
  have n2 : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → v e p ∉ R f q := by
    intro e p f q he hp hf hq h
    have go : ∀ i j a b, i < j → j < Q → b ≤ Q → r < b - a →
        (∀ k, a ≤ k → k < b → v e k ∈ R f i ∧ v e k ∈ R f j) → False := by
      intro i j a b hij hj hb hab hk
      have e1 := F2seq hF (ln _ (H.R1 f hf i (by omega))) (ln _ (H.T1 e he)) (H.v3 e he) a b hb hab
        fun k h1 h2 => ⟨(hk k h1 h2).1, H.v1 e he k (by omega)⟩
      have e2 := F2seq hF (ln _ (H.R1 f hf j hj)) (ln _ (H.T1 e he)) (H.v3 e he) a b hb hab
        fun k h1 h2 => ⟨(hk k h1 h2).2, H.v1 e he k (by omega)⟩
      exact H.R2 f hf i j hij hj (e1.trans e2.symm)
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact go (Q - 2) (Q - 1) 0 (Q - 2) (by omega) (by omega) (by omega) (by omega)
          fun k h1 h2 =>
          ⟨k2 e p 0 e q 0 e k 0 e (Q - 2) 0 (by omega) (by omega) (by unfold ST; omega) h,
           k2 e p 0 e q 0 e k 0 e (Q - 1) 0 (by omega) (by omega) (by unfold ST; omega) h⟩
      · subst h'; exact H.v2 e he p hp h
      · exact go 0 1 2 Q (by omega) (by omega) le_rfl (by omega) fun k h1 h2 =>
          ⟨k2 e p 0 e q 0 e k 0 e 0 0 (by omega) (by omega) (by unfold ST; omega) h,
           k2 e p 0 e q 0 e k 0 e 1 0 (by omega) (by omega) (by unfold ST; omega) h⟩
    · exact go 0 1 0 Q (by omega) (by omega) le_rfl (by omega) fun k h1 h2 =>
          ⟨k2 e p 0 f q 0 e k 0 f 0 0 (by omega) (by omega) (by unfold ST; omega) h,
           k2 e p 0 f q 0 e k 0 f 1 0 (by omega) (by omega) (by unfold ST; omega) h⟩
  have n3 : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → e ≠ f → ¬ G.Adj (v e p) (v f q) := by
    intro e p f q he hp hf hq hef h
    have : T e = T f := F2seq hF (ln _ (H.T1 e he)) (ln _ (H.T1 f hf)) (H.v3 e he) 0 Q le_rfl
      (by omega) fun i h1 h2 => ⟨H.v1 e he i h2, F1seq hF (ln _ (H.T1 f hf)) (H.v3 f hf) 0 Q le_rfl
        (by omega) fun k h3 h4 => ⟨H.v1 f hf k h4,
          k3 e p 0 f q 0 e i 0 f k 0 (by omega) (by omega) (by unfold ST; omega) h⟩⟩
    rcases lt_or_gt_of_ne hef with h' | h'
    · exact H.T2 e f h' hf this
    · exact H.T2 f e h' he this.symm
  have n4 : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (y e p) (v f q) := by
    intro e p f q he hp hf hq hne h
    have go : ∀ i a b, i < Q → b ≤ Q → r < b - a →
        (∀ k, a ≤ k → k < b → G.Adj (y e i) (v f k)) → False := fun i a b hi hb hab hk =>
      n1 e i f he hi hf (F1seq hF (ln _ (H.T1 f hf)) (H.v3 f hf) a b hb hab
        fun k h1 h2 => ⟨H.v1 f hf k (by omega), hk k h1 h2⟩)
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact go 0 1 Q (by omega) le_rfl (by omega) fun k h1 h2 =>
          k4 e p 0 e q 0 e 0 0 e k 0 (by omega) (by omega) (by unfold ST; omega) h
      · omega
      · exact go (Q - 1) 0 (Q - 1) (by omega) (by omega) (by omega) fun k h1 h2 =>
          k4 e p 0 e q 0 e (Q - 1) 0 e k 0 (by omega) (by omega) (by unfold ST; omega) h
    · exact go p 0 Q hp le_rfl (by omega) fun k h1 h2 =>
          k4 e p 0 f q 0 e p 0 f k 0 (by omega) (by omega) (by unfold ST; omega) h
  have n5' : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → e < f → ¬ G.Adj (y e p) (y f q) := by
    intro e p f q he hp hf hq hef h
    rcases H.U1 0 (by omega) with h' | ⟨h1, h2⟩
    · exact F3 hF (fun i s => y i s) (yne 0 (by omega) 0 1 (by omega) (by omega))
        (h' 0 1 (by omega) (by omega)) fun i j hij hj s' t' hs' ht' =>
        k5 e p 0 f q 0 i s' 0 j t' 0 (by omega) (by omega) (by unfold ST; omega) h
    · exact H.U2 0 1 (by omega) (by omega) 0 (by omega) (F1seq hF h1 (yne 0 (by omega)) 0 Q le_rfl
        (by omega) fun k h3 h4 => ⟨h2 k h4,
          (k5 e p 0 f q 0 0 k 0 1 0 0 (by omega) (by omega) (by unfold ST; omega) h).symm⟩)
  have n5 : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → e ≠ f → ¬ G.Adj (y e p) (y f q) := by
    intro e p f q he hp hf hq hef h
    rcases lt_or_gt_of_ne hef with h' | h'
    · exact n5' e p f q he hp hf hq h' h
    · exact n5' f q e p hf hq he hp h' h.symm
  have n6 : ∀ e p f q t, e < Q → p < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (y e p) (W f q t) := by
    intro e p f q t he hp hf hq ht hne h
    have := H.hub f hf q hq e he p hp (n0 f q e p hf hq he hp (by omega)) (range Q) fun s hs =>
      ⟨mem_range.1 hs, k6 e p 0 f q t e p 0 f q s (by omega) (by simp at hs; omega)
        (by unfold ST; omega) h⟩
    rw [card_range] at this
    omega
  have n7 : ∀ e p f q t, e < Q → p < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (y e p) (Y f q t) := by
    intro e p f q t he hp hf hq ht hne h
    have c := H.ct f hf q hq
    refine n0 e p f q he hp hf hq hne (H.y2 e he p hp _ (H.R1 f hf q hq) ?_).symm
    exact F1seq hF (ln _ (H.R1 f hf q hq)) c.yne 0 Q le_rfl (by omega) fun k h1 h2 => ⟨c.yL k h2,
      k7 e p 0 f q t e p 0 f q k (by omega) (by omega) (by unfold ST; omega) h⟩
  have n8 : ∀ e p f q t, e < Q → p < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (v e p) (Y f q t) := by
    intro e p f q t he hp hf hq ht hne h
    have c := H.ct f hf q hq
    refine n2 e p f q he hp hf hq ?_
    exact F1seq hF (ln _ (H.R1 f hf q hq)) c.yne 0 Q le_rfl (by omega) fun k h1 h2 => ⟨c.yL k h2,
      k12 e p 0 f q t e p 0 f q k (by omega) (by omega) (by unfold ST; omega) h⟩
  have n9 : ∀ e p f q t, e < Q → p < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (v e p) (W f q t) := by
    intro e p f q t he hp hf hq ht hne h
    have go : ∀ i a b, i < Q → b ≤ Q → r < b - a →
        (∀ k, a ≤ k → k < b → ∀ s < Q, G.Adj (v e k) (W f i s)) → False := by
      intro i a b hi hb hab hk
      have : ∀ s < Q, W f i s ∈ T e := fun s hs => F1seq hF (ln _ (H.T1 e he)) (H.v3 e he) a b hb hab
        fun k h1 h2 => ⟨H.v1 e he k (by omega), (hk k h1 h2 s hs).symm⟩
      have := (H.ct f hf i hi).one (ln _ (H.T1 e he)) (by omega) (by omega) (this 0 (by omega))
        (this 1 (by omega))
      omega
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact go (Q - 1) 0 (Q - 1) (by omega) (by omega) (by omega) fun k h1 h2 s hs =>
          k11 e p 0 e q t e k 0 e (Q - 1) s (by omega) (by omega) (by unfold ST; omega) h
      · omega
      · exact go 0 1 Q (by omega) le_rfl (by omega) fun k h1 h2 s hs =>
          k11 e p 0 e q t e k 0 e 0 s (by omega) (by omega) (by unfold ST; omega) h
    · exact go q 0 Q hq le_rfl (by omega) fun k h1 h2 s hs =>
          k11 e p 0 f q t e k 0 f q s (by omega) (by omega) (by unfold ST; omega) h
  have bl := Bl hF ln (by omega) R Y W (fun e p he hp => H.R1 e he p hp) n0
    (fun e p he hp => H.ct e he p hp) k8 k9 k10
  have z : (0 : ℕ) < Q := by omega
  by_cases hc : G.Adj (y 0 0) (y 0 1)
  · -- all fans are closed
    have : ∀ e p, ∃ Λ, e < Q → p < Q → Λ ∈ 𝓛 ∧ W e p 0 ∈ Λ := by
      intro e p
      by_cases h : e < Q ∧ p < Q
      · obtain ⟨Λ, h1⟩ := (H.ct e h.1 p h.2).vB 0 z
        exact ⟨Λ, fun _ _ => h1⟩
      · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose Λ hΛ using this
    refine finish3 hF y (fun e p => Y e p 0) (fun e p => W e p 0) Λ ?_ ?_ ?_ ?_ ?_
    · intro e p he hp
      have c := H.ct e (by omega) p (by omega)
      obtain ⟨h1, h2⟩ := hΛ e p (by omega) (by omega)
      exact ⟨(hl _ h1).1, (hl _ h1).2, h2, fun h => c.vL 0 z (c.only 0 z _ h1 h ▸ h2)⟩
    · intro e p he hp
      have c := H.ct e (by omega) p (by omega)
      have c1 := H.c1 e (by omega) p (by omega) 0 z
      exact ⟨(ln _ (H.R1 e (by omega) p (by omega))).1 _ (H.y1 e (by omega) p (by omega)) _
        (c.yL 0 z) c1.2.2.2, c.adj 0 z, c1.1⟩
    · intro e he
      exact k5 0 0 0 0 1 0 e 0 0 e 1 0 (by omega) (by omega) (by unfold ST; omega) hc
    · intro e f p q he hf hp hq hef
      exact n5 e p f q (by omega) (by omega) (by omega) (by omega) hef
    · intro e f p q he hf hp hq hne
      have b1 := bl e p 0 f q 0 (by omega) (by omega) z (by omega) (by omega) z hne
      have b2 := bl f q 0 e p 0 (by omega) (by omega) z (by omega) (by omega) z (by omega)
      exact ⟨n7 e p f q 0 (by omega) (by omega) (by omega) (by omega) z hne,
        n6 e p f q 0 (by omega) (by omega) (by omega) (by omega) z hne, b1.1,
        fun h => b2.2.1 h.symm, b1.2.2⟩
  · -- all fans are open
    have op : ∀ e p q, e < Q → p < Q → q < Q → p ≠ q → ¬ G.Adj (y e p) (y e q) := by
      intro e p q he hp hq hpq h
      rcases lt_or_gt_of_ne hpq with h' | h'
      · exact hc (k5 e p 0 e q 0 0 0 0 0 1 0 (by omega) (by omega) (by unfold ST; omega) h)
      · exact hc (k5 e q 0 e p 0 0 0 0 0 1 0 (by omega) (by omega) (by unfold ST; omega) h.symm)
    refine finish4 v y (fun e p => Y e p 0) (fun e p => W e p 0) ?_ ?_ ?_ ?_
    · intro e p he hp
      have c := H.ct e (by omega) p (by omega)
      have c1 := H.c1 e (by omega) p (by omega) 0 z
      exact ⟨(H.yv e (by omega) p (by omega)).symm, (ln _ (H.R1 e (by omega) p (by omega))).1 _
        (H.y1 e (by omega) p (by omega)) _ (c.yL 0 z) c1.2.2.2, c.adj 0 z, c1.2.2.1, c1.2.1, c1.1⟩
    · intro e he
      exact (ln _ (H.T1 e (by omega))).1 _ (H.v1 e (by omega) 0 z) _ (H.v1 e (by omega) 1 (by omega))
        (H.v3 e (by omega) 0 1 (by omega) (by omega))
    · intro e f p q he hf hp hq hef
      exact n3 e p f q (by omega) (by omega) (by omega) (by omega) hef
    · intro e f p q he hf hp hq hne
      have b1 := bl e p 0 f q 0 (by omega) (by omega) z (by omega) (by omega) z hne
      have b2 := bl f q 0 e p 0 (by omega) (by omega) z (by omega) (by omega) z (by omega)
      refine ⟨fun h => n4 f q e p (by omega) (by omega) (by omega) (by omega) (by omega) h.symm,
        n8 e p f q 0 (by omega) (by omega) (by omega) (by omega) z hne,
        n9 e p f q 0 (by omega) (by omega) (by omega) (by omega) z hne, ?_,
        n7 e p f q 0 (by omega) (by omega) (by omega) (by omega) z hne,
        n6 e p f q 0 (by omega) (by omega) (by omega) (by omega) z hne, b1.1,
        fun h => b2.2.1 h.symm, b1.2.2⟩
      by_cases hef : e = f
      · subst hef
        exact op e p q (by omega) (by omega) (by omega) (by omega)
      · exact n5 e p f q (by omega) (by omega) (by omega) (by omega) hef

end PTDMAXP
