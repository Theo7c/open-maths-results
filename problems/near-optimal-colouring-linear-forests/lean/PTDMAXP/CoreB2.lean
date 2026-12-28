import PTDMAXP.Bl

/-! # Case B2: a grid of triples `y z w` with `y ~ w`, and further contacts of the line of `w` -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

/-- `i f` are lines, `y f j ∈ i f`, `w f j ∈ R f j`, and `(Y f j s, W f j s)` contacts of `R f j`. -/
structure TwoFam (G : SimpleGraph V) (𝓛 : Finset (Finset V)) (m0 M : ℕ) (i : ℕ → Finset V)
    (R : ℕ → ℕ → Finset V) (y w : ℕ → ℕ → V) (Y W : ℕ → ℕ → ℕ → V) : Prop where
  i1 : ∀ f < M, i f ∈ 𝓛
  R1 : ∀ f < M, ∀ j < M, R f j ∈ 𝓛
  Ri : ∀ f < M, ∀ j < M, ∀ g < M, R f j ≠ i g
  RR : ∀ f < M, ∀ j < M, ∀ g < M, ∀ l < M, ¬ (f = g ∧ j = l) → R f j ≠ R g l
  y1 : ∀ f < M, ∀ j < M, y f j ∈ i f
  y2 : ∀ f < M, ∀ j < M, ∀ L ∈ 𝓛, y f j ∈ L → L = i f
  y3 : ∀ f < M, ∀ j l, j < l → l < M → y f j ≠ y f l
  w1 : ∀ f < M, ∀ j < M, w f j ∈ R f j
  w2 : ∀ f < M, ∀ j < M, ∀ L ∈ 𝓛, w f j ∈ L → L = R f j
  yy : ∀ f < M, ∀ j < M, ∀ g < M, ∀ l < M, f ≠ g → ¬ G.Adj (y f j) (y g l)
  yw : ∀ f < M, ∀ j < M, G.Adj (y f j) (w f j)
  cr : ∀ f < M, ∀ j < M, ∀ g < M, ∀ l < M, ¬ (f = g ∧ j = l) →
    ¬ G.Adj (w f j) (y g l) ∧ ¬ G.Adj (w f j) (w g l)
  ct : ∀ f < M, ∀ j < M, Ct G 𝓛 M (R f j) (Y f j) (W f j)
  c1 : ∀ f < M, ∀ j < M, ∀ s < M, ¬ G.Adj (w f j) (W f j s) ∧ w f j ≠ Y f j s
  hub : ∀ f < M, ∀ j < M, ∀ g < M, ∀ l < M, R f j ≠ R g l → ∀ S : Finset ℕ,
    (∀ s ∈ S, s < M ∧ G.Adj (w g l) (W f j s)) → #S ≤ m0

theorem hub_reindex {m0 N Q : ℕ} {P : ℕ → Prop} {g : ℕ → ℕ} (g1 : ∀ s < Q, g s < N)
    (g2 : ∀ s t, s < t → t < Q → g s < g t)
    (H : ∀ S : Finset ℕ, (∀ s ∈ S, s < N ∧ P s) → #S ≤ m0) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s < Q ∧ P (g s)) : #S ≤ m0 := by
  rw [← card_image_of_injOn (f := g) (s := S)]
  · refine H _ fun s hs => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    exact ⟨g1 t (hS t ht).1, (hS t ht).2⟩
  · intro s hs t ht hst
    have a1 := (hS s hs).1
    have a2 := (hS t ht).1
    rcases lt_trichotomy s t with h' | h' | h'
    · exact absurd hst (g2 s t h' a2).ne
    · exact h'
    · exact absurd hst (g2 t s h' a1).ne'

theorem Reindex.pair {N Q α β γ} (h : Reindex N Q α β γ) {f j g l : ℕ} (hf : f < Q) (hj : j < Q)
    (hg : g < Q) (hl : l < Q) (hne : ¬ (f = g ∧ j = l)) : ¬ (α f = α g ∧ β f j = β g l) := by
  rintro ⟨h1, h2⟩
  rcases lt_trichotomy f g with h' | h' | h'
  · exact absurd h1 (h.a' _ _ h' hg).ne
  · subst h'
    rcases lt_trichotomy j l with h' | h' | h'
    · exact absurd h2 (h.b' f hf _ _ h' hl).ne
    · exact hne ⟨rfl, h'⟩
    · exact absurd h2 (h.b' f hf _ _ h' hj).ne'
  · exact absurd h1 (h.a' _ _ h' hf).ne'

theorem Reindex.ne {N Q α β γ} (h : Reindex N Q α β γ) {f g : ℕ} (hf : f < Q)
    (hg : g < Q) (hne : f ≠ g) : α f ≠ α g := by
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact (h.a' _ _ h' hg).ne
  · exact (h.a' _ _ h' hf).ne'

theorem TwoFam.reindex {𝓛 : Finset (Finset V)} {m0 N Q : ℕ} {i R y w Y W}
    (H : TwoFam G 𝓛 m0 N i R y w Y W) {α β γ} (h : Reindex N Q α β γ) :
    TwoFam G 𝓛 m0 Q (fun f => i (α f)) (fun f j => R (α f) (β f j))
      (fun f j => y (α f) (β f j)) (fun f j => w (α f) (β f j))
      (fun f j s => Y (α f) (β f j) (γ f j s)) (fun f j s => W (α f) (β f j) (γ f j s)) where
  i1 f hf := H.i1 _ (h.a f hf)
  R1 f hf j hj := H.R1 _ (h.a f hf) _ (h.b f hf j hj)
  Ri f hf j hj g hg := H.Ri _ (h.a f hf) _ (h.b f hf j hj) _ (h.a g hg)
  RR f hf j hj g hg l hl hne := H.RR _ (h.a f hf) _ (h.b f hf j hj) _ (h.a g hg) _ (h.b g hg l hl)
    (h.pair hf hj hg hl hne)
  y1 f hf j hj := H.y1 _ (h.a f hf) _ (h.b f hf j hj)
  y2 f hf j hj := H.y2 _ (h.a f hf) _ (h.b f hf j hj)
  y3 f hf j l hjl hl := H.y3 _ (h.a f hf) _ _ (h.b' f hf j l hjl hl) (h.b f hf l hl)
  w1 f hf j hj := H.w1 _ (h.a f hf) _ (h.b f hf j hj)
  w2 f hf j hj := H.w2 _ (h.a f hf) _ (h.b f hf j hj)
  yy f hf j hj g hg l hl hne := H.yy _ (h.a f hf) _ (h.b f hf j hj) _ (h.a g hg) _ (h.b g hg l hl)
    (h.ne hf hg hne)
  yw f hf j hj := H.yw _ (h.a f hf) _ (h.b f hf j hj)
  cr f hf j hj g hg l hl hne := H.cr _ (h.a f hf) _ (h.b f hf j hj) _ (h.a g hg) _ (h.b g hg l hl)
    (h.pair hf hj hg hl hne)
  ct f hf j hj := (H.ct _ (h.a f hf) _ (h.b f hf j hj)).comp (γ f j) (h.c f hf j hj)
    fun k l hkl hl => (h.c' f hf j hj k l hkl hl).ne
  c1 f hf j hj s hs := H.c1 _ (h.a f hf) _ (h.b f hf j hj) _ (h.c f hf j hj s hs)
  hub f hf j hj g hg l hl hne := hub_reindex (h.c f hf j hj) (h.c' f hf j hj)
    (H.hub _ (h.a f hf) _ (h.b f hf j hj) _ (h.a g hg) _ (h.b g hg l hl) hne)

theorem coreB2 (r m m0 : ℕ) : ∃ N, ∀ (V : Type) (G : SimpleGraph V), KF G r →
    ∀ 𝓛 : Finset (Finset V), (∀ L ∈ 𝓛, IsLine G L) →
    ∀ i R y w Y W, TwoFam G 𝓛 m0 N i R y w Y W → (eightPaths m).IsIndContained G := by
  obtain ⟨N, hN⟩ := tree 7 (r + m + m0 + 5) (by omega)
  refine ⟨N, fun V G hF 𝓛 ln i0 R0 y0 w0 Y0 W0 H0 => ?_⟩
  obtain ⟨α, β, γ, hre, hom⟩ := hN ![
    fun e p s f q t => G.Adj (Y0 e p s) (Y0 f q t), fun e p s f q t => G.Adj (W0 e p s) (Y0 f q t),
    fun e p s f q t => G.Adj (W0 e p s) (W0 f q t), fun e p _ f q t => G.Adj (w0 e p) (W0 f q t),
    fun e p _ f q t => G.Adj (w0 e p) (Y0 f q t), fun e p _ f q t => G.Adj (y0 e p) (Y0 f q t),
    fun e p _ f q t => G.Adj (y0 e p) (W0 f q t)]
  have H := H0.reindex hre
  set Q := r + m + m0 + 5 with hQ
  set i := fun e => i0 (α e)
  set R := fun e p => R0 (α e) (β e p)
  set y := fun e p => y0 (α e) (β e p)
  set w := fun e p => w0 (α e) (β e p)
  set Y := fun e p s => Y0 (α e) (β e p) (γ e p s)
  set W := fun e p s => W0 (α e) (β e p) (γ e p s)
  have k0 : Hom Q fun e p s f q t => G.Adj (Y e p s) (Y f q t) := hom 0
  have k1 : Hom Q fun e p s f q t => G.Adj (W e p s) (Y f q t) := hom 1
  have k2 : Hom Q fun e p s f q t => G.Adj (W e p s) (W f q t) := hom 2
  have k3 : Hom Q fun e p _ f q t => G.Adj (w e p) (W f q t) := hom 3
  have k4 : Hom Q fun e p _ f q t => G.Adj (w e p) (Y f q t) := hom 4
  have k5 : Hom Q fun e p _ f q t => G.Adj (y e p) (Y f q t) := hom 5
  have k6 : Hom Q fun e p _ f q t => G.Adj (y e p) (W f q t) := hom 6
  clear_value i R y w Y W
  clear hom hre H0 hN
  have bl := Bl hF ln (by omega) R Y W (fun e p he hp => H.R1 e he p hp)
    (fun e p f q he hp hf hq hne => H.RR e he p hp f hf q hq hne)
    (fun e p he hp => H.ct e he p hp) k0 k1 k2
  have n3 : ∀ e p f q t, e < Q → p < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (w e p) (W f q t) := by
    intro e p f q t he hp hf hq ht hne h
    have := H.hub f hf q hq e he p hp (H.RR f hf q hq e he p hp (by omega)) (range Q) fun s hs =>
      ⟨mem_range.1 hs, k3 e p 0 f q t e p 0 f q s (by omega) (by simp at hs; omega)
        (by unfold ST; omega) h⟩
    rw [card_range] at this
    omega
  have n4 : ∀ e p f q t, e < Q → p < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (w e p) (Y f q t) := by
    intro e p f q t he hp hf hq ht hne h
    have c := H.ct f hf q hq
    refine H.RR e he p hp f hf q hq hne (H.w2 e he p hp _ (H.R1 f hf q hq) ?_).symm
    exact F1seq hF (ln _ (H.R1 f hf q hq)) c.yne 0 Q le_rfl (by omega) fun k h1 h2 => ⟨c.yL k h2,
      k4 e p 0 f q t e p 0 f q k (by omega) (by omega) (by unfold ST; omega) h⟩
  have n5 : ∀ e p f q t, e < Q → p < Q → f < Q → q < Q → t < Q → ¬ G.Adj (y e p) (Y f q t) := by
    intro e p f q t he hp hf hq ht h
    have c := H.ct f hf q hq
    refine H.Ri f hf q hq e he (H.y2 e he p hp _ (H.R1 f hf q hq) ?_)
    refine F1seq hF (ln _ (H.R1 f hf q hq)) c.yne 0 Q le_rfl (by omega) fun k h1 h2 => ⟨c.yL k h2, ?_⟩
    exact k5 e p t f q t e p k f q k (by omega) (by omega) (by unfold ST; omega) h
  have n6 : ∀ e p f q t, e < Q → p < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (y e p) (W f q t) := by
    intro e p f q t he hp hf hq ht hne h
    have go : ∀ j a b, j < Q → b ≤ Q → r < b - a →
        (∀ k, a ≤ k → k < b → ∀ s < Q, G.Adj (y e k) (W f j s)) → False := by
      intro j a b hj hb hab hk
      have : ∀ s < Q, W f j s ∈ i e := fun s hs => F1seq hF (ln _ (H.i1 e he)) (H.y3 e he) a b hb hab
        fun k h1 h2 => ⟨H.y1 e he k (by omega), (hk k h1 h2 s hs).symm⟩
      have := (H.ct f hf j hj).one (ln _ (H.i1 e he)) (by omega) (by omega) (this 0 (by omega))
        (this 1 (by omega))
      omega
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact go (Q - 1) 0 (Q - 1) (by omega) (by omega) (by omega) fun k h1 h2 s hs =>
          k6 e p 0 e q t e k 0 e (Q - 1) s (by omega) (by omega) (by unfold ST; omega) h
      · omega
      · exact go 0 1 Q (by omega) le_rfl (by omega) fun k h1 h2 s hs =>
          k6 e p 0 e q t e k 0 e 0 s (by omega) (by omega) (by unfold ST; omega) h
    · exact go q 0 Q hq le_rfl (by omega) fun k h1 h2 s hs =>
          k6 e p 0 f q t e k 0 f q s (by omega) (by omega) (by unfold ST; omega) h
  have z : (0 : ℕ) < Q := by omega
  have o : (1 : ℕ) < Q := by omega
  have hx : ∀ e, e < m → G.Adj (y e 0) (y e 1) := fun e he =>
    (ln _ (H.i1 e (by omega))).1 _ (H.y1 e (by omega) 0 z) _ (H.y1 e (by omega) 1 o)
      (H.y3 e (by omega) 0 1 (by omega) o)
  have hxx : ∀ e f p q, e < m → f < m → p < 2 → q < 2 → e ≠ f → ¬ G.Adj (y e p) (y f q) :=
    fun e f p q he hf hp hq hef =>
      H.yy e (by omega) p (by omega) f (by omega) q (by omega) hef
  by_cases hc : G.Adj (y 0 0) (W 0 0 0)
  · refine finish4 y (fun e p => W e p 0) (fun e p => Y e p 0) (fun e p => Y e p 1) ?_ hx hxx ?_
    · intro e p he hp
      have c := H.ct e (by omega) p (by omega)
      exact ⟨k6 0 0 0 0 0 0 e p 0 e p 0 (by omega) (by omega) (by unfold ST; omega) hc,
        (c.adj 0 z).symm, (ln _ (H.R1 e (by omega) p (by omega))).1 _ (c.yL 0 z) _ (c.yL 1 o)
          (c.yne 0 1 (by omega) o), n5 e p e p 0 (by omega) (by omega) (by omega) (by omega) z,
        n5 e p e p 1 (by omega) (by omega) (by omega) (by omega) o,
        fun h => c.nadj 1 0 o z (by omega) h.symm⟩
    · intro e f p q he hf hp hq hne
      have b1 := bl e p 0 f q 0 (by omega) (by omega) z (by omega) (by omega) z hne
      have b2 := bl e p 0 f q 1 (by omega) (by omega) z (by omega) (by omega) o hne
      have b3 := bl e p 1 f q 1 (by omega) (by omega) o (by omega) (by omega) o hne
      exact ⟨n6 e p f q 0 (by omega) (by omega) (by omega) (by omega) z hne,
        n5 e p f q 0 (by omega) (by omega) (by omega) (by omega) z,
        n5 e p f q 1 (by omega) (by omega) (by omega) (by omega) o,
        b1.2.2, b1.2.1, b2.2.1, b1.1, b2.1, b3.1⟩
  · refine finish4 y w (fun e p => Y e p 0) (fun e p => W e p 0) ?_ hx hxx ?_
    · intro e p he hp
      have c := H.ct e (by omega) p (by omega)
      have c1 := H.c1 e (by omega) p (by omega) 0 z
      exact ⟨H.yw e (by omega) p (by omega), (ln _ (H.R1 e (by omega) p (by omega))).1 _
        (H.w1 e (by omega) p (by omega)) _ (c.yL 0 z) c1.2, c.adj 0 z,
        n5 e p e p 0 (by omega) (by omega) (by omega) (by omega) z,
        fun h => hc (k6 e p 0 e p 0 0 0 0 0 0 0 (by omega) (by omega) (by unfold ST; omega) h), c1.1⟩
    · intro e f p q he hf hp hq hne
      have b1 := bl e p 0 f q 0 (by omega) (by omega) z (by omega) (by omega) z hne
      have b2 := bl f q 0 e p 0 (by omega) (by omega) z (by omega) (by omega) z (by omega)
      have c2 := H.cr f (by omega) q (by omega) e (by omega) p (by omega) (by omega)
      have c3 := H.cr e (by omega) p (by omega) f (by omega) q (by omega) (by omega)
      exact ⟨fun h => c2.1 h.symm, n5 e p f q 0 (by omega) (by omega) (by omega) (by omega) z,
        n6 e p f q 0 (by omega) (by omega) (by omega) (by omega) z hne, c3.2,
        n4 e p f q 0 (by omega) (by omega) (by omega) (by omega) z hne,
        n3 e p f q 0 (by omega) (by omega) (by omega) (by omega) z hne, b1.1,
        fun h => b2.2.1 h.symm, b1.2.2⟩

end PTDMAXP
