import PTDMAXP.Clean

/-! # Paper (Bl): contacts of several lines, homogeneous version -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

theorem Ct.comp {𝓛 : Finset (Finset V)} {M Q L y v} (h : Ct G 𝓛 M L y v) (g : ℕ → ℕ)
    (g1 : ∀ k < Q, g k < M) (g2 : ∀ k l, k < l → l < Q → g k ≠ g l) :
    Ct G 𝓛 Q L (fun k => y (g k)) (fun k => v (g k)) where
  yL k hk := h.yL _ (g1 k hk)
  only k hk := h.only _ (g1 k hk)
  vB k hk := h.vB _ (g1 k hk)
  vL k hk := h.vL _ (g1 k hk)
  adj k hk := h.adj _ (g1 k hk)
  nadj k l hk hl hkl := h.nadj _ _ (g1 k hk) (g1 l hl) (by
    rcases lt_or_gt_of_ne hkl with h' | h'
    · exact g2 k l h' hl
    · exact (g2 l k h' hk).symm)
  yne k l hkl hl := h.yne' (g1 k (by omega)) (g1 l hl) (g2 k l hkl hl)
  vne k l hkl hl := h.vne' (g1 k (by omega)) (g1 l hl) (g2 k l hkl hl)
  vv k l hk hl := h.vv _ _ (g1 k hk) (g1 l hl)

/-- No adjacent pairs between contacts of different lines. -/
theorem Bl (hF : KF G r) {𝓛 : Finset (Finset V)} (hl : ∀ L ∈ 𝓛, IsLine G L) {Q : ℕ}
    (hQ : r + 3 ≤ Q) (R : ℕ → ℕ → Finset V) (Y W : ℕ → ℕ → ℕ → V)
    (hR : ∀ e p, e < Q → p < Q → R e p ∈ 𝓛)
    (hne : ∀ e p f q, e < Q → p < Q → f < Q → q < Q → ¬ (e = f ∧ p = q) → R e p ≠ R f q)
    (hct : ∀ e p, e < Q → p < Q → Ct G 𝓛 Q (R e p) (Y e p) (W e p))
    (k1 : Hom Q fun e p s f q t => G.Adj (Y e p s) (Y f q t))
    (k2 : Hom Q fun e p s f q t => G.Adj (W e p s) (Y f q t))
    (k3 : Hom Q fun e p s f q t => G.Adj (W e p s) (W f q t)) :
    ∀ e p s f q t, e < Q → p < Q → s < Q → f < Q → q < Q → t < Q → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (Y e p s) (Y f q t) ∧ ¬ G.Adj (W e p s) (Y f q t) ∧ ¬ G.Adj (W e p s) (W f q t) := by
  have n3 : ∀ e p s f q t, e < Q → p < Q → s < Q → f < Q → q < Q → t < Q →
      (e < f ∨ e = f ∧ p < q) → ¬ G.Adj (W e p s) (W f q t) := by
    intro e p s f q t he hp hs hf hq ht hn h
    rcases hn with h' | ⟨rfl, h'⟩
    · have c := hct 0 0 (by omega) (by omega)
      exact F3 hF (fun i s => W i 0 s) (c.vne 0 1 (by omega) (by omega))
        (c.vv 0 1 (by omega) (by omega)) fun i j hij hj s' t' hs' ht' =>
        k3 e p s f q t i 0 s' j 0 t' (by omega) (by omega) (by unfold ST; omega) h
    · have c := hct e 0 (by omega) (by omega)
      exact F3 hF (fun i s => W e i s) (c.vne 0 1 (by omega) (by omega))
        (c.vv 0 1 (by omega) (by omega)) fun i j hij hj s' t' hs' ht' =>
        k3 e p s e q t e i s' e j t' (by omega) (by omega) (by unfold ST; omega) h
  intro e p s f q t he hp hs hf hq ht hn
  have cf := hct f q hf hq
  have ce := hct e p he hp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := F1seq hF (hl _ (hR f q hf hq)) cf.yne 0 Q le_rfl (by omega) fun k a b =>
      ⟨cf.yL k b, k1 e p s f q t e p s f q k (by omega) (by omega) (by unfold ST; omega) h⟩
    exact hne e p f q he hp hf hq hn (ce.only s hs _ (hR f q hf hq) this).symm
  · have : ∀ i < Q, W e p i ∈ R f q := fun i hi =>
      F1seq hF (hl _ (hR f q hf hq)) cf.yne 0 Q le_rfl (by omega) fun k a b =>
      ⟨cf.yL k b, k2 e p s f q t e p i f q k (by omega) (by omega) (by unfold ST; omega) h⟩
    have := ce.one (hl _ (hR f q hf hq)) (by omega) (by omega) (this 0 (by omega))
      (this 1 (by omega))
    omega
  · by_cases h' : e < f ∨ e = f ∧ p < q
    · exact n3 e p s f q t he hp hs hf hq ht h' h
    · exact n3 f q t e p s hf hq ht he hp hs (by omega) h.symm

end PTDMAXP
