import PTDMAXP.Homog

/-! # The hub lemma: the common core of paper Lemma 4 and of (H) in the proof of Lemma ND -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

/-- Lines `R e`; on each of them vertices `a e p`, each seeing `z e p s` (`s < M`), and `z e p s`
sees the vertex `b e p s` of a line `lam e p`. -/
structure HubFam (G : SimpleGraph V) (c M : ℕ) (R : ℕ → Finset V) (a : ℕ → ℕ → V)
    (lam : ℕ → ℕ → Finset V) (z b : ℕ → ℕ → ℕ → V) : Prop where
  lineR : ∀ e < M, IsLine G (R e)
  neR : ∀ e f, e < f → f < M → R e ≠ R f
  lineL : ∀ e < M, ∀ p < M, IsLine G (lam e p) ∧ c < #(lam e p)
  neL : ∀ e < M, ∀ p q, p < q → q < M → lam e p ≠ lam e q
  aR : ∀ e < M, ∀ p < M, a e p ∈ R e
  ane : ∀ e < M, ∀ p q, p < q → q < M → a e p ≠ a e q
  aL : ∀ e < M, ∀ p < M, a e p ∉ lam e p
  zR : ∀ e < M, ∀ p < M, ∀ s < M, z e p s ∉ R e
  zL : ∀ e < M, ∀ p < M, ∀ s < M, z e p s ∉ lam e p
  bL : ∀ e < M, ∀ p < M, ∀ s < M, b e p s ∈ lam e p
  bne : ∀ e < M, ∀ p < M, ∀ s t, s < t → t < M → b e p s ≠ b e p t
  zz : ∀ e < M, ∀ p < M, ∀ s t, s < t → t < M → z e p s ≠ z e p t ∧ ¬ G.Adj (z e p s) (z e p t)
  az : ∀ e < M, ∀ p < M, ∀ s < M, G.Adj (a e p) (z e p s)
  zb : ∀ e < M, ∀ p < M, ∀ s < M, G.Adj (z e p s) (b e p s)

theorem HubFam.reindex {c N Q : ℕ} {R a lam z b} (H : HubFam G c N R a lam z b) {α β γ}
    (h : Reindex N Q α β γ) : HubFam G c Q (fun e => R (α e)) (fun e p => a (α e) (β e p))
      (fun e p => lam (α e) (β e p)) (fun e p s => z (α e) (β e p) (γ e p s))
      (fun e p s => b (α e) (β e p) (γ e p s)) where
  lineR e he := H.lineR _ (h.a e he)
  neR e f hef hf := H.neR _ _ (h.a' e f hef hf) (h.a f hf)
  lineL e he p hp := H.lineL _ (h.a e he) _ (h.b e he p hp)
  neL e he p q hpq hq := H.neL _ (h.a e he) _ _ (h.b' e he p q hpq hq) (h.b e he q hq)
  aR e he p hp := H.aR _ (h.a e he) _ (h.b e he p hp)
  ane e he p q hpq hq := H.ane _ (h.a e he) _ _ (h.b' e he p q hpq hq) (h.b e he q hq)
  aL e he p hp := H.aL _ (h.a e he) _ (h.b e he p hp)
  zR e he p hp s hs := H.zR _ (h.a e he) _ (h.b e he p hp) _ (h.c e he p hp s hs)
  zL e he p hp s hs := H.zL _ (h.a e he) _ (h.b e he p hp) _ (h.c e he p hp s hs)
  bL e he p hp s hs := H.bL _ (h.a e he) _ (h.b e he p hp) _ (h.c e he p hp s hs)
  bne e he p hp s t hst ht := H.bne _ (h.a e he) _ (h.b e he p hp) _ _ (h.c' e he p hp s t hst ht)
    (h.c e he p hp t ht)
  zz e he p hp s t hst ht := H.zz _ (h.a e he) _ (h.b e he p hp) _ _ (h.c' e he p hp s t hst ht)
    (h.c e he p hp t ht)
  az e he p hp s hs := H.az _ (h.a e he) _ (h.b e he p hp) _ (h.c e he p hp s hs)
  zb e he p hp s hs := H.zb _ (h.a e he) _ (h.b e he p hp) _ (h.c e he p hp s hs)

theorem hub (r m : ℕ) : ∃ N, ∀ (V : Type) (G : SimpleGraph V), KF G r →
    ∀ R a lam z b, HubFam G (8 * m * r + 1) N R a lam z b → (eightPaths m).IsIndContained G := by
  obtain ⟨N, hN⟩ := tree 7 (r + m + 5) (by omega)
  refine ⟨N, fun V G hF R0 a0 lam0 z0 b0 H0 => ?_⟩
  obtain ⟨α, β, γ, hre, hom⟩ := hN ![fun e p _ f q _ => a0 f q ∈ lam0 e p,
    fun e p s f q _ => G.Adj (z0 e p s) (a0 f q), fun e p _ f q _ => G.Adj (a0 e p) (a0 f q),
    fun e p s f q _ => G.Adj (b0 e p s) (a0 f q), fun e p s f q t => G.Adj (z0 e p s) (b0 f q t),
    fun e p s f q t => G.Adj (z0 e p s) (z0 f q t), fun e p s f q t => G.Adj (b0 e p s) (b0 f q t)]
  have H := H0.reindex hre
  set Q := r + m + 5 with hQ
  set R := fun e => R0 (α e)
  set a := fun e p => a0 (α e) (β e p)
  set lam := fun e p => lam0 (α e) (β e p)
  set z := fun e p s => z0 (α e) (β e p) (γ e p s)
  set b := fun e p s => b0 (α e) (β e p) (γ e p s)
  have k1 : Hom Q fun e p _ f q _ => a f q ∈ lam e p := hom 0
  have k2 : Hom Q fun e p s f q _ => G.Adj (z e p s) (a f q) := hom 1
  have k3 : Hom Q fun e p _ f q _ => G.Adj (a e p) (a f q) := hom 2
  have k4 : Hom Q fun e p s f q _ => G.Adj (b e p s) (a f q) := hom 3
  have k5 : Hom Q fun e p s f q t => G.Adj (z e p s) (b f q t) := hom 4
  have k6 : Hom Q fun e p s f q t => G.Adj (z e p s) (z f q t) := hom 5
  have k7 : Hom Q fun e p s f q t => G.Adj (b e p s) (b f q t) := hom 6
  clear_value R a lam z b
  clear hom hre H0 hN
  -- a vertex `a` is in no line `lam`
  have n1 : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → a f q ∉ lam e p := by
    intro e p f q he hp hf hq h
    have go : ∀ i j x y, i < j → j < Q → y ≤ Q → r < y - x →
        (∀ k, x ≤ k → k < y → a f k ∈ lam e i ∧ a f k ∈ lam e j) → False := by
      intro i j x y hij hj hy hxy hk
      have e1 := F2seq hF (H.lineL e he i (by omega)).1 (H.lineR f hf) (H.ane f hf) x y hy hxy
        fun k h1 h2 => ⟨(hk k h1 h2).1, H.aR f hf k (by omega)⟩
      have e2 := F2seq hF (H.lineL e he j hj).1 (H.lineR f hf) (H.ane f hf) x y hy hxy
        fun k h1 h2 => ⟨(hk k h1 h2).2, H.aR f hf k (by omega)⟩
      exact H.neL e he i j hij hj (e1.trans e2.symm)
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact go 0 1 2 Q (by omega) (by omega) le_rfl (by omega) fun k h1 h2 =>
          ⟨k1 e p 0 e q 0 e 0 0 e k 0 (by omega) (by omega) (by unfold ST; omega) h,
           k1 e p 0 e q 0 e 1 0 e k 0 (by omega) (by omega) (by unfold ST; omega) h⟩
      · subst h'; exact H.aL e he p hp h
      · exact go (Q - 2) (Q - 1) 0 (Q - 2) (by omega) (by omega) (by omega) (by omega)
          fun k h1 h2 =>
          ⟨k1 e p 0 e q 0 e (Q - 2) 0 e k 0 (by omega) (by omega) (by unfold ST; omega) h,
           k1 e p 0 e q 0 e (Q - 1) 0 e k 0 (by omega) (by omega) (by unfold ST; omega) h⟩
    · exact go 0 1 0 Q (by omega) (by omega) le_rfl (by omega) fun k h1 h2 =>
          ⟨k1 e p 0 f q 0 e 0 0 f k 0 (by omega) (by omega) (by unfold ST; omega) h,
           k1 e p 0 f q 0 e 1 0 f k 0 (by omega) (by omega) (by unfold ST; omega) h⟩
  have n2 : ∀ e p s f q, e < Q → p < Q → s < Q → f < Q → q < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (z e p s) (a f q) := by
    intro e p s f q he hp hs hf hq hne h
    by_cases hef : e = f
    · subst hef
      rcases lt_trichotomy p q with h' | h' | h'
      · exact H.zR e he 0 (by omega) 0 (by omega) (F1seq hF (H.lineR e he) (H.ane e he) 1 Q le_rfl
          (by omega) fun k h1 h2 => ⟨H.aR e he k h2,
            k2 e p s e q 0 e 0 0 e k 0 (by omega) (by omega) (by unfold ST; omega) h⟩)
      · omega
      · exact H.zR e he (Q - 1) (by omega) 0 (by omega) (F1seq hF (H.lineR e he) (H.ane e he) 0
          (Q - 1) (by omega) (by omega) fun k h1 h2 => ⟨H.aR e he k (by omega),
            k2 e p s e q 0 e (Q - 1) 0 e k 0 (by omega) (by omega) (by unfold ST; omega) h⟩)
    · have : ∀ i < Q, z e 0 i ∈ R f := fun i hi =>
        F1seq hF (H.lineR f hf) (H.ane f hf) 0 Q le_rfl (by omega) fun k h1 h2 => ⟨H.aR f hf k h2,
          k2 e p s f q 0 e 0 i f k 0 (by omega) (by omega) (by unfold ST; omega) h⟩
      obtain ⟨h1, h2⟩ := H.zz e he 0 (by omega) 0 1 (by omega) (by omega)
      exact h2 ((H.lineR f hf).1 _ (this 0 (by omega)) _ (this 1 (by omega)) h1)
  have n3 : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → e ≠ f → ¬ G.Adj (a e p) (a f q) := by
    intro e p f q he hp hf hq hef h
    have : R e = R f := F2seq hF (H.lineR e he) (H.lineR f hf) (H.ane e he) 0 Q le_rfl (by omega)
      fun i h1 h2 => ⟨H.aR e he i h2, F1seq hF (H.lineR f hf) (H.ane f hf) 0 Q le_rfl (by omega)
        fun k h3 h4 => ⟨H.aR f hf k h4,
          k3 e p 0 f q 0 e i 0 f k 0 (by omega) (by omega) (by unfold ST; omega) h⟩⟩
    rcases lt_or_gt_of_ne hef with h' | h'
    · exact H.neR e f h' hf this
    · exact H.neR f e h' he this.symm
  have n4 : ∀ e p s f q, e < Q → p < Q → s < Q → f < Q → q < Q → ¬ G.Adj (b e p s) (a f q) := by
    intro e p s f q he hp hs hf hq h
    exact n1 e p f q he hp hf hq (F1seq hF (H.lineL e he p hp).1 (H.bne e he p hp) 0 Q le_rfl
      (by omega) fun k h1 h2 => ⟨H.bL e he p hp k h2,
        (k4 e p s f q s e p k f q k (by omega) (by omega) (by unfold ST; omega) h).symm⟩)
  have n5 : ∀ e p s f q t, e < Q → p < Q → s < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (z e p s) (b f q t) := by
    intro e p s f q t he hp hs hf hq ht hne h
    have : ∀ i < Q, z e p i ∈ lam f q := fun i hi =>
      F1seq hF (H.lineL f hf q hq).1 (H.bne f hf q hq) 0 Q le_rfl (by omega) fun k h1 h2 =>
        ⟨H.bL f hf q hq k h2,
          k5 e p s f q t e p i f q k (by omega) (by omega) (by unfold ST; omega) h⟩
    obtain ⟨h1, h2⟩ := H.zz e he p hp 0 1 (by omega) (by omega)
    exact h2 ((H.lineL f hf q hq).1.1 _ (this 0 (by omega)) _ (this 1 (by omega)) h1)
  have n6' : ∀ e p s f q t, e < Q → p < Q → s < Q → f < Q → q < Q → t < Q →
      (e < f ∨ e = f ∧ p < q) → ¬ G.Adj (z e p s) (z f q t) := by
    intro e p s f q t he hp hs hf hq ht hne h
    obtain ⟨h1, h2⟩ := H.zz 0 (by omega) 0 (by omega) 0 1 (by omega) (by omega)
    obtain ⟨h3, h4⟩ := H.zz e he 0 (by omega) 0 1 (by omega) (by omega)
    rcases hne with h' | ⟨rfl, h'⟩
    · exact F3 hF (fun i s => z i 0 s) h1 h2 fun i j hij hj s' t' hs' ht' =>
        k6 e p s f q t i 0 s' j 0 t' (by omega) (by omega) (by unfold ST; omega) h
    · exact F3 hF (fun i s => z e i s) h3 h4 fun i j hij hj s' t' hs' ht' =>
        k6 e p s e q t e i s' e j t' (by omega) (by omega) (by unfold ST; omega) h
  have n6 : ∀ e p s f q t, e < Q → p < Q → s < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (z e p s) (z f q t) := by
    intro e p s f q t he hp hs hf hq ht hne h
    by_cases h' : e < f ∨ e = f ∧ p < q
    · exact n6' e p s f q t he hp hs hf hq ht h' h
    · exact n6' f q t e p s hf hq ht he hp hs (by omega) h.symm
  have n7 : ∀ e p s f q t, e < Q → p < Q → s < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (b e p s) (b f q t) := by
    intro e p s f q t he hp hs hf hq ht hne h
    have go : ∀ i < Q, (e = f → i = p) → lam e i = lam f q := fun i hi hi' =>
      F2seq hF (H.lineL e he i hi).1 (H.lineL f hf q hq).1 (H.bne e he i hi) 0 Q le_rfl (by omega)
        fun j h1 h2 => ⟨H.bL e he i hi j h2, F1seq hF (H.lineL f hf q hq).1 (H.bne f hf q hq) 0 Q
          le_rfl (by omega) fun k h3 h4 => ⟨H.bL f hf q hq k h4,
            k7 e p s f q t e i j f q k (by omega) (by omega) (by unfold ST; omega) h⟩⟩
    by_cases hef : e = f
    · subst hef
      have := go p hp fun _ => rfl
      rcases lt_trichotomy p q with h' | h' | h'
      · exact H.neL e he p q h' hq this
      · omega
      · exact H.neL e he q p h' hp this.symm
    · exact H.neL e he 0 1 (by omega) (by omega)
        ((go 0 (by omega) (by omega)).trans (go 1 (by omega) (by omega)).symm)
  refine finish3 hF a (fun e p => z e p 0) (fun e p => b e p 0) lam ?_ ?_ ?_ ?_ ?_
  · intro e p he hp
    exact ⟨(H.lineL e (by omega) p (by omega)).1, (H.lineL e (by omega) p (by omega)).2,
      H.bL e (by omega) p (by omega) 0 (by omega), H.zL e (by omega) p (by omega) 0 (by omega)⟩
  · intro e p he hp
    exact ⟨H.az e (by omega) p (by omega) 0 (by omega), H.zb e (by omega) p (by omega) 0 (by omega),
      fun h => n4 e p 0 e p (by omega) (by omega) (by omega) (by omega) (by omega) h.symm⟩
  · intro e he
    exact (H.lineR e (by omega)).1 _ (H.aR e (by omega) 0 (by omega)) _
      (H.aR e (by omega) 1 (by omega)) (H.ane e (by omega) 0 1 (by omega) (by omega))
  · intro e f p q he hf hp hq hef
    exact n3 e p f q (by omega) (by omega) (by omega) (by omega) hef
  · intro e f p q he hf hp hq hne
    exact ⟨fun h => n2 f q 0 e p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        h.symm,
      fun h => n4 f q 0 e p (by omega) (by omega) (by omega) (by omega) (by omega) h.symm,
      n6 e p 0 f q 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hne,
      n5 e p 0 f q 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hne,
      n7 e p 0 f q 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hne⟩

end PTDMAXP
