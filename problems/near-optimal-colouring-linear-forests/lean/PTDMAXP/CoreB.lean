import PTDMAXP.CoreB2

/-! # Case B: contacts `(y, z)` of lines `i f`, each `z` a contact vertex of many lines `R` -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

structure PopFam (G : SimpleGraph V) (𝓛 : Finset (Finset V)) (m0 M : ℕ) (i : ℕ → Finset V)
    (y z : ℕ → ℕ → V) (R : ℕ → ℕ → ℕ → Finset V) (w : ℕ → ℕ → ℕ → V)
    (Y W : ℕ → ℕ → ℕ → ℕ → V) : Prop where
  i1 : ∀ f < M, i f ∈ 𝓛
  i2 : ∀ f g, f < g → g < M → i f ≠ i g
  ci : ∀ f < M, Ct G 𝓛 M (i f) (y f) (z f)
  R1 : ∀ f < M, ∀ j < M, ∀ k < M, R f j k ∈ 𝓛
  R2 : ∀ f < M, ∀ j < M, ∀ k l, k < l → l < M → R f j k ≠ R f j l
  Ri : ∀ f < M, ∀ j < M, ∀ k < M, ∀ g < M, R f j k ≠ i g
  w1 : ∀ f < M, ∀ j < M, ∀ k < M, w f j k ∈ R f j k
  w2 : ∀ f < M, ∀ j < M, ∀ k < M, ∀ L ∈ 𝓛, w f j k ∈ L → L = R f j k
  zR : ∀ f < M, ∀ j < M, ∀ k < M, z f j ∉ R f j k
  wz : ∀ f < M, ∀ j < M, ∀ k < M, G.Adj (z f j) (w f j k)
  hub1 : ∀ f < M, ∀ j < M, ∀ k < M, ∀ g < M, ∀ S : Finset ℕ,
    (∀ s ∈ S, s < M ∧ G.Adj (w f j k) (z g s)) → #S ≤ m0
  ct : ∀ f < M, ∀ j < M, ∀ k < M, Ct G 𝓛 M (R f j k) (Y f j k) (W f j k)
  c1 : ∀ f < M, ∀ j < M, ∀ k < M, ∀ s < M,
    ¬ G.Adj (w f j k) (W f j k s) ∧ w f j k ≠ Y f j k s
  hub2 : ∀ f < M, ∀ j < M, ∀ k < M, ∀ g < M, ∀ l < M, ∀ t < M, R f j k ≠ R g l t →
    ∀ S : Finset ℕ, (∀ s ∈ S, s < M ∧ G.Adj (w g l t) (W f j k s)) → #S ≤ m0

theorem coreB (r m m0 : ℕ) : ∃ N, ∀ M ≥ N, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), KF G r →
    ∀ 𝓛 : Finset (Finset V), (∀ L ∈ 𝓛, IsLine G L ∧ 8 * m * r + 1 < #L) →
    ∀ i y z R w Y W, PopFam G 𝓛 m0 M i y z R w Y W → (eightPaths m).IsIndContained G := by
  obtain ⟨N2, hN2⟩ := coreB2 r m m0
  obtain ⟨N, hN⟩ := tree 6 (N2 + r + m + m0 + 5) (by omega)
  refine ⟨N + N2, fun M hM V _ G hF 𝓛 hl i0 y0 z0 R0 w0 Y0 W0 H => ?_⟩
  obtain ⟨α, β, γ, hre, hom⟩ := hN ![
    fun e p _ f q _ => G.Adj (y0 e p) (y0 f q), fun e p _ f q _ => G.Adj (z0 e p) (y0 f q),
    fun e p _ f q _ => G.Adj (z0 e p) (z0 f q), fun e p s f q _ => G.Adj (w0 e p s) (y0 f q),
    fun e p s f q _ => G.Adj (w0 e p s) (z0 f q), fun e p s f q t => G.Adj (w0 e p s) (w0 f q t)]
  set Q := N2 + r + m + m0 + 5 with hQ
  have ln : ∀ L ∈ 𝓛, IsLine G L := fun L hL => (hl L hL).1
  have ha : ∀ f < Q, α f < M := fun f hf => (hre.a f hf).trans_le (by omega)
  have hb : ∀ f < Q, ∀ j < Q, β f j < M := fun f hf j hj => (hre.b f hf j hj).trans_le (by omega)
  have hc : ∀ f < Q, ∀ j < Q, ∀ k < Q, γ f j k < M :=
    fun f hf j hj k hk => (hre.c f hf j hj k hk).trans_le (by omega)
  have i1 : ∀ f < Q, i0 (α f) ∈ 𝓛 := fun f hf => H.i1 _ (ha f hf)
  have i2 : ∀ f < Q, ∀ g < Q, f ≠ g → i0 (α f) ≠ i0 (α g) := fun f hf g hg hne => by
    rcases lt_or_gt_of_ne hne with h | h
    · exact H.i2 _ _ (hre.a' f g h hg) (ha g hg)
    · exact (H.i2 _ _ (hre.a' g f h hf) (ha f hf)).symm
  have ci : ∀ f < Q, Ct G 𝓛 Q (i0 (α f)) (fun j => y0 (α f) (β f j)) (fun j => z0 (α f) (β f j)) :=
    fun f hf => (H.ci _ (ha f hf)).comp (β f) (hb f hf) fun k l hkl hl => (hre.b' f hf k l hkl hl).ne
  have R1 := fun f hf j hj k hk => H.R1 _ (ha f hf) _ (hb f hf j hj) _ (hc f hf j hj k hk)
  have R2 := fun f hf j hj k l hkl hl => H.R2 _ (ha f hf) _ (hb f hf j hj) _ _
    (hre.c' f hf j hj k l hkl hl) (hc f hf j hj l hl)
  have Ri := fun f hf j hj k hk g hg => H.Ri _ (ha f hf) _ (hb f hf j hj) _ (hc f hf j hj k hk)
    _ (ha g hg)
  have w1 := fun f hf j hj k hk => H.w1 _ (ha f hf) _ (hb f hf j hj) _ (hc f hf j hj k hk)
  have w2 := fun f hf j hj k hk => H.w2 _ (ha f hf) _ (hb f hf j hj) _ (hc f hf j hj k hk)
  have zR := fun f hf j hj k hk => H.zR _ (ha f hf) _ (hb f hf j hj) _ (hc f hf j hj k hk)
  have wz := fun f hf j hj k hk => H.wz _ (ha f hf) _ (hb f hf j hj) _ (hc f hf j hj k hk)
  have hub1 := fun f hf j hj k hk g hg => hub_reindex (hb g hg) (hre.b' g hg)
    (H.hub1 _ (ha f hf) _ (hb f hf j hj) _ (hc f hf j hj k hk) _ (ha g hg))
  have ct := fun f hf j hj => (H.ct _ (ha f hf) _ (hb f hf j hj) _ (hc f hf j hj 0 (by omega))).comp
    (Q := N2) id (fun k hk => by simp only [id]; omega) fun k l hkl hl => hkl.ne
  have c1 := fun f hf j hj => H.c1 _ (ha f hf) _ (hb f hf j hj) _ (hc f hf j hj 0 (by omega))
  have hub2 := fun f hf j hj g hg l hl => H.hub2 _ (ha f hf) _ (hb f hf j hj) _
    (hc f hf j hj 0 (by omega)) _ (ha g hg) _ (hb g hg l hl) _ (hc g hg l hl 0 (by omega))
  set i := fun e => i0 (α e)
  set y := fun e p => y0 (α e) (β e p)
  set z := fun e p => z0 (α e) (β e p)
  set R := fun e p s => R0 (α e) (β e p) (γ e p s)
  set w := fun e p s => w0 (α e) (β e p) (γ e p s)
  have k0 : Hom Q fun e p _ f q _ => G.Adj (y e p) (y f q) := hom 0
  have k1 : Hom Q fun e p _ f q _ => G.Adj (z e p) (y f q) := hom 1
  have k2 : Hom Q fun e p _ f q _ => G.Adj (z e p) (z f q) := hom 2
  have k3 : Hom Q fun e p s f q _ => G.Adj (w e p s) (y f q) := hom 3
  have k4 : Hom Q fun e p s f q _ => G.Adj (w e p s) (z f q) := hom 4
  have k5 : Hom Q fun e p s f q t => G.Adj (w e p s) (w f q t) := hom 5
  have n0 : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → e ≠ f → ¬ G.Adj (y e p) (y f q) := by
    intro e p f q he hp hf hq hne h
    refine i2 e he f hf hne ((ci e he).only p hp _ (i1 f hf) ?_).symm
    exact F1seq hF (ln _ (i1 f hf)) (ci f hf).yne 0 Q le_rfl (by omega) fun k h1 h2 =>
      ⟨(ci f hf).yL k h2, k0 e p 0 f q 0 e p 0 f k 0 (by omega) (by omega) (by unfold ST; omega) h⟩
  have n1 : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (z e p) (y f q) := by
    intro e p f q he hp hf hq hne h
    by_cases hef : e = f
    · subst hef; exact (ci e he).nadj q p hq hp (by omega) h.symm
    · have : ∀ s < Q, z e s ∈ i f := fun s hs => F1seq hF (ln _ (i1 f hf)) (ci f hf).yne 0 Q le_rfl
        (by omega) fun k h1 h2 => ⟨(ci f hf).yL k h2,
          k1 e p 0 f q 0 e s 0 f k 0 (by omega) (by omega) (by unfold ST; omega) h⟩
      have := (ci e he).one (ln _ (i1 f hf)) (by omega) (by omega) (this 0 (by omega))
        (this 1 (by omega))
      omega
  have n2' : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → e < f → ¬ G.Adj (z e p) (z f q) := by
    intro e p f q he hp hf hq hef h
    have c := ci 0 (by omega)
    exact F3 hF (fun i s => z i s) (c.vne 0 1 (by omega) (by omega)) (c.vv 0 1 (by omega) (by omega))
      fun i j hij hj s' t' hs' ht' =>
      k2 e p 0 f q 0 i s' 0 j t' 0 (by omega) (by omega) (by unfold ST; omega) h
  have n2 : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → ¬ G.Adj (z e p) (z f q) := by
    intro e p f q he hp hf hq h
    rcases lt_trichotomy e f with h' | h' | h'
    · exact n2' e p f q he hp hf hq h' h
    · subst h'; exact (ci e he).vv p q hp hq h
    · exact n2' f q e p hf hq he hp h' h.symm
  have n3 : ∀ e p s f q, e < Q → p < Q → s < Q → f < Q → q < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (w e p s) (y f q) := by
    intro e p s f q he hp hs hf hq hne h
    have go : ∀ j a b, j < Q → b ≤ Q → r < b - a →
        (∀ k, a ≤ k → k < b → G.Adj (w e j s) (y f k)) → False := fun j a b hj hb hab hk =>
      Ri e he j hj s hs f hf (w2 e he j hj s hs _ (i1 f hf) (F1seq hF (ln _ (i1 f hf)) (ci f hf).yne
        a b hb hab fun k h1 h2 => ⟨(ci f hf).yL k (by omega), hk k h1 h2⟩)).symm
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact go 0 1 Q (by omega) le_rfl (by omega) fun k h1 h2 =>
          k3 e p s e q 0 e 0 s e k 0 (by omega) (by omega) (by unfold ST; omega) h
      · omega
      · exact go (Q - 1) 0 (Q - 1) (by omega) (by omega) (by omega) fun k h1 h2 =>
          k3 e p s e q 0 e (Q - 1) s e k 0 (by omega) (by omega) (by unfold ST; omega) h
    · exact go p 0 Q hp le_rfl (by omega) fun k h1 h2 =>
          k3 e p s f q 0 e p s f k 0 (by omega) (by omega) (by unfold ST; omega) h
  have n4 : ∀ e p s f q, e < Q → p < Q → s < Q → f < Q → q < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (w e p s) (z f q) := by
    intro e p s f q he hp hs hf hq hne h
    have go : ∀ j a b, j < Q → b ≤ Q → m0 < b - a →
        (∀ k, a ≤ k → k < b → G.Adj (w e j s) (z f k)) → False := by
      intro j a b hj hb hab hk
      have := hub1 e he j hj s hs f hf (Ico a b) fun k hk' => by
        rw [mem_Ico] at hk'
        exact ⟨by omega, hk k hk'.1 hk'.2⟩
      rw [Nat.card_Ico] at this
      omega
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact go 0 1 Q (by omega) le_rfl (by omega) fun k h1 h2 =>
          k4 e p s e q 0 e 0 s e k 0 (by omega) (by omega) (by unfold ST; omega) h
      · omega
      · exact go (Q - 1) 0 (Q - 1) (by omega) (by omega) (by omega) fun k h1 h2 =>
          k4 e p s e q 0 e (Q - 1) s e k 0 (by omega) (by omega) (by unfold ST; omega) h
    · exact go p 0 Q hp le_rfl (by omega) fun k h1 h2 =>
          k4 e p s f q 0 e p s f k 0 (by omega) (by omega) (by unfold ST; omega) h
  have wne : ∀ e < Q, ∀ p < Q, ∀ s t, s < t → t < Q → w e p s ≠ w e p t :=
    fun e he p hp s t hst ht h => R2 e he p hp s t hst ht
      (w2 e he p hp t ht _ (R1 e he p hp s (by omega)) (by
        have := w1 e he p hp s (by omega)
        change w e p s ∈ _ at this
        rwa [h] at this))
  have n5' : ∀ e p s f q t, e < Q → p < Q → s < Q → f < Q → q < Q → t < Q →
      (e < f ∨ e = f ∧ p < q) → ¬ G.Adj (w e p s) (w f q t) := by
    intro e p s f q t he hp hs hf hq ht hn h
    by_cases hc : G.Adj (w 0 0 0) (w 0 0 1)
    · have cl : ∀ k l, k < l → l < Q → G.Adj (w e p k) (w e p l) := fun k l hkl hl =>
        k5 0 0 0 0 0 1 e p k e p l (by omega) (by omega) (by unfold ST; omega) hc
      have al : ∀ k < Q, G.Adj (w e p k) (w f q t) := fun k hk =>
        k5 e p s f q t e p k f q t (by omega) (by omega) (by unfold ST; omega) h
      obtain ⟨L, hL, hLl⟩ := exists_line (G := G) (insert (w f q t) ((range Q).image (w e p))) (by
        intro a ha b hb hab
        rw [mem_insert, mem_image] at ha hb
        obtain ha | ⟨k, hk, ha⟩ := ha <;> obtain hb | ⟨l, hl, hb⟩ := hb
        · exact absurd (ha.trans hb.symm) hab
        · rw [ha, ← hb]; exact (al l (mem_range.1 hl)).symm
        · rw [hb, ← ha]; exact al k (mem_range.1 hk)
        · rw [← ha, ← hb]
          rcases lt_trichotomy k l with h' | h' | h'
          · exact cl k l h' (mem_range.1 hl)
          · exact absurd (by rw [← ha, ← hb, h']) hab
          · exact (cl l k h' (mem_range.1 hk)).symm)
      have hz : z e p ∈ L := F1seq hF hLl (wne e he p hp) 0 Q le_rfl (by omega) fun k h1 h2 =>
        ⟨hL (mem_insert_of_mem (mem_image.2 ⟨k, mem_range.2 h2, rfl⟩)), wz e he p hp k h2⟩
      by_cases heq : z e p = w f q t
      · exact n2 e p f q he hp hf hq (heq ▸ (wz f hf q hq t ht).symm)
      · exact n4 f q t e p hf hq ht he hp (by omega)
          (hLl.1 _ (hL (mem_insert_self _ _)) _ hz (Ne.symm heq))
    · rcases hn with h' | ⟨rfl, h'⟩
      · exact F3 hF (fun i s => w i 0 s) (wne 0 (by omega) 0 (by omega) 0 1 (by omega) (by omega)) hc
          fun i j hij hj s' t' hs' ht' =>
          k5 e p s f q t i 0 s' j 0 t' (by omega) (by omega) (by unfold ST; omega) h
      · exact F3 hF (fun i s => w 0 i s) (wne 0 (by omega) 0 (by omega) 0 1 (by omega) (by omega)) hc
          fun i j hij hj s' t' hs' ht' =>
          k5 e p s e q t 0 i s' 0 j t' (by omega) (by omega) (by unfold ST; omega) h
  have n5 : ∀ e p s f q t, e < Q → p < Q → s < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (w e p s) (w f q t) := by
    intro e p s f q t he hp hs hf hq ht hn h
    by_cases h' : e < f ∨ e = f ∧ p < q
    · exact n5' e p s f q t he hp hs hf hq ht h' h
    · exact n5' f q t e p s hf hq ht he hp hs (by omega) h.symm
  have o : (0 : ℕ) < Q := by omega
  by_cases hc' : G.Adj (w 0 0 0) (y 0 0)
  · refine hN2 V G hF 𝓛 ln i (fun f j => R f j 0) y (fun f j => w f j 0)
      (fun f j => Y0 (α f) (β f j) (γ f j 0)) (fun f j => W0 (α f) (β f j) (γ f j 0))
      ⟨fun f hf => i1 f (by omega), fun f hf j hj => R1 f (by omega) j (by omega) 0 o,
      fun f hf j hj g hg => Ri f (by omega) j (by omega) 0 o g (by omega), ?_,
      fun f hf j hj => (ci f (by omega)).yL j (by omega),
      fun f hf j hj => (ci f (by omega)).only j (by omega),
      fun f hf j l hjl hl => (ci f (by omega)).yne j l hjl (by omega),
      fun f hf j hj => w1 f (by omega) j (by omega) 0 o,
      fun f hf j hj => w2 f (by omega) j (by omega) 0 o,
      fun f hf j hj g hg l hl => n0 f j g l (by omega) (by omega) (by omega) (by omega),
      fun f hf j hj => (k3 0 0 0 0 0 0 f j 0 f j 0 (by omega) (by omega) (by unfold ST; omega)
        hc').symm, fun f hf j hj g hg l hl hne => ⟨n3 f j 0 g l (by omega) (by omega) o (by omega)
        (by omega) hne, n5 f j 0 g l 0 (by omega) (by omega) o (by omega) (by omega) o hne⟩,
      fun f hf j hj => ct f (by omega) j (by omega),
      fun f hf j hj s hs => c1 f (by omega) j (by omega) s (by omega),
      fun f hf j hj g hg l hl hne S hS => hub2 f (by omega) j (by omega) g (by omega) l (by omega)
        hne S fun s hs => ⟨(hS s hs).1.trans_le (by omega), (hS s hs).2⟩⟩
    intro f hf j hj g hg l hl hne h
    have a1 := w1 f (by omega) j (by omega) 0 o
    have a2 := w1 g (by omega) l (by omega) 0 o
    by_cases hw : w f j 0 = w g l 0
    · exact n4 f j 0 g l (by omega) (by omega) o (by omega) (by omega) hne
        (hw ▸ (wz g (by omega) l (by omega) 0 o).symm)
    · refine n5 f j 0 g l 0 (by omega) (by omega) o (by omega) (by omega) o hne
        ((ln _ (R1 g (by omega) l (by omega) 0 o)).1 _ ?_ _ a2 hw)
      change R f j 0 = R g l 0 at h
      change w f j 0 ∈ R f j 0 at a1
      rwa [h] at a1
  · refine finish3 hF y z (fun e p => w e p 0) (fun e p => R e p 0) ?_ ?_ ?_ ?_ ?_
    · intro e p he hp
      have h1 := hl _ (R1 e (by omega) p (by omega) 0 o)
      exact ⟨h1.1, h1.2, w1 e (by omega) p (by omega) 0 o, zR e (by omega) p (by omega) 0 o⟩
    · intro e p he hp
      exact ⟨(ci e (by omega)).adj p (by omega), wz e (by omega) p (by omega) 0 o, fun h => hc'
        (k3 e p 0 e p 0 0 0 0 0 0 0 (by omega) (by omega) (by unfold ST; omega) h.symm)⟩
    · intro e he
      have c := ci e (by omega)
      exact (ln _ (i1 e (by omega))).1 _ (c.yL 0 o) _ (c.yL 1 (by omega))
        (c.yne 0 1 (by omega) (by omega))
    · intro e f p q he hf hp hq hef
      exact n0 e p f q (by omega) (by omega) (by omega) (by omega) hef
    · intro e f p q he hf hp hq hne
      exact ⟨fun h => n1 f q e p (by omega) (by omega) (by omega) (by omega) (by omega) h.symm,
        fun h => n3 f q 0 e p (by omega) (by omega) o (by omega) (by omega) (by omega) h.symm,
        n2 e p f q (by omega) (by omega) (by omega) (by omega),
        fun h => n4 f q 0 e p (by omega) (by omega) o (by omega) (by omega) (by omega) h.symm,
        n5 e p 0 f q 0 (by omega) (by omega) o (by omega) (by omega) o hne⟩

end PTDMAXP
