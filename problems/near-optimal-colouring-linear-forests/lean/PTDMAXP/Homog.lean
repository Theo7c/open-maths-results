import PTDMAXP.Ramsey
import PTDMAXP.Lines

/-! # Homogeneous families: `tree3` for finitely many relations, and the two standard endings -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

/-- The relation depends only on the order type of the pair of triples (below `Q`). -/
def Hom (Q : ℕ) (R : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a p s b q t a' p' s' b' q' t',
    (a < Q ∧ p < Q ∧ s < Q ∧ b < Q ∧ q < Q ∧ t < Q) →
    (a' < Q ∧ p' < Q ∧ s' < Q ∧ b' < Q ∧ q' < Q ∧ t' < Q) →
    ST a p s b q t a' p' s' b' q' t' → R a p s b q t → R a' p' s' b' q' t'

structure Reindex (N Q : ℕ) (α : ℕ → ℕ) (β : ℕ → ℕ → ℕ) (γ : ℕ → ℕ → ℕ → ℕ) : Prop where
  a : ∀ a < Q, α a < N
  b : ∀ a < Q, ∀ p < Q, β a p < N
  c : ∀ a < Q, ∀ p < Q, ∀ s < Q, γ a p s < N
  a' : ∀ a b, a < b → b < Q → α a < α b
  b' : ∀ a < Q, ∀ p q, p < q → q < Q → β a p < β a q
  c' : ∀ a < Q, ∀ p < Q, ∀ s t, s < t → t < Q → γ a p s < γ a p t

theorem tree (K Q : ℕ) (hQ : 2 ≤ Q) : ∃ N, ∀ R : Fin K → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop,
    ∃ α β γ, Reindex N Q α β γ ∧ ∀ k, Hom Q fun a p s b q t =>
      R k (α a) (β a p) (γ a p s) (α b) (β b q) (γ b q t) := by
  obtain ⟨N, hN⟩ := tree3 (κ := Fin K → Prop) Q hQ
  refine ⟨N, fun R => ?_⟩
  obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6, h7⟩ := hN fun a p s b q t k => R k a p s b q t
  refine ⟨α, β, γ, ⟨h1, h2, h3, h4, h5, h6⟩, fun k => ?_⟩
  intro a p s b q t a' p' s' b' q' t' hb hb' hst h
  exact (congrFun (h7 a p s b q t a' p' s' b' q' t' hb hb' hst) k) ▸ h

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

/-- Ending with free ends. Half paths `x y z`, and a free end in the line `Λ`. -/
theorem finish3 {m : ℕ} (hF : KF G r) (x y z : ℕ → ℕ → V) (Λ : ℕ → ℕ → Finset V)
    (hΛ : ∀ e p, e < m → p < 2 → IsLine G (Λ e p) ∧ 8 * m * r + 1 < #(Λ e p) ∧
      z e p ∈ Λ e p ∧ y e p ∉ Λ e p)
    (h : ∀ e p, e < m → p < 2 → G.Adj (x e p) (y e p) ∧ G.Adj (y e p) (z e p) ∧
      ¬ G.Adj (x e p) (z e p))
    (hx : ∀ e, e < m → G.Adj (x e 0) (x e 1))
    (hxx : ∀ e f p q, e < m → f < m → p < 2 → q < 2 → e ≠ f → ¬ G.Adj (x e p) (x f q))
    (hc : ∀ e f p q, e < m → f < m → p < 2 → q < 2 → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (x e p) (y f q) ∧ ¬ G.Adj (x e p) (z f q) ∧ ¬ G.Adj (y e p) (y f q) ∧
      ¬ G.Adj (y e p) (z f q) ∧ ¬ G.Adj (z e p) (z f q)) : (eightPaths m).IsIndContained G := by
  refine finish1 hF (fun e p i => match i with | 0 => x e p | 1 => y e p | _ => z e p) Λ hΛ ?_ ?_ ?_
  · intro e p i j he hp hi hj
    obtain ⟨a1, a2, a3⟩ := h e p he hp
    interval_cases i <;> interval_cases j <;>
      simp [a1, a2, a3, a1.symm, a2.symm, G.adj_comm (z e p) (x e p)]
  · intro e p q i j he hp hq hpq hi hj
    obtain ⟨b1, b2, b3, b4, b5⟩ := hc e e p q he he hp hq (by omega)
    obtain ⟨c1, c2, -, c4, -⟩ := hc e e q p he he hq hp (by omega)
    have hx' : G.Adj (x e p) (x e q) := by
      have := hx e he
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
      exacts [this, this.symm]
    interval_cases i <;> interval_cases j <;>
      simp [hx', b1, b2, b3, b4, b5, G.adj_comm (y e p) (x e q), c1, G.adj_comm (z e p) (x e q), c2,
        G.adj_comm (z e p) (y e q), c4]
  · intro e f p q i j he hf hef hp hq hi hj
    obtain ⟨b1, b2, b3, b4, b5⟩ := hc e f p q he hf hp hq (by omega)
    obtain ⟨c1, c2, -, c4, -⟩ := hc f e q p hf he hq hp (by omega)
    have hx' := hxx e f p q he hf hp hq hef
    interval_cases i <;> interval_cases j <;>
      simp [hx', b1, b2, b3, b4, b5, G.adj_comm (y e p) (x f q), c1, G.adj_comm (z e p) (x f q), c2,
        G.adj_comm (z e p) (y f q), c4]

/-- Ending without free ends. Half paths `x y z w`. -/
theorem finish4 {m : ℕ} (x y z w : ℕ → ℕ → V)
    (h : ∀ e p, e < m → p < 2 → G.Adj (x e p) (y e p) ∧ G.Adj (y e p) (z e p) ∧
      G.Adj (z e p) (w e p) ∧ ¬ G.Adj (x e p) (z e p) ∧ ¬ G.Adj (x e p) (w e p) ∧
      ¬ G.Adj (y e p) (w e p))
    (hx : ∀ e, e < m → G.Adj (x e 0) (x e 1))
    (hxx : ∀ e f p q, e < m → f < m → p < 2 → q < 2 → e ≠ f → ¬ G.Adj (x e p) (x f q))
    (hc : ∀ e f p q, e < m → f < m → p < 2 → q < 2 → ¬ (e = f ∧ p = q) →
      ¬ G.Adj (x e p) (y f q) ∧ ¬ G.Adj (x e p) (z f q) ∧ ¬ G.Adj (x e p) (w f q) ∧
      ¬ G.Adj (y e p) (y f q) ∧ ¬ G.Adj (y e p) (z f q) ∧ ¬ G.Adj (y e p) (w f q) ∧
      ¬ G.Adj (z e p) (z f q) ∧ ¬ G.Adj (z e p) (w f q) ∧ ¬ G.Adj (w e p) (w f q)) :
    (eightPaths m).IsIndContained G := by
  refine finish0 (fun e p i => match i with | 0 => x e p | 1 => y e p | 2 => z e p | _ => w e p)
    ?_ ?_ ?_
  · intro e p i j he hp hi hj
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h e p he hp
    interval_cases i <;> interval_cases j <;>
      simp [a1, a2, a3, a4, a5, a6, a1.symm, a2.symm, a3.symm, G.adj_comm (z e p) (x e p),
        G.adj_comm (w e p) (x e p), G.adj_comm (w e p) (y e p)]
  · intro e p q i j he hp hq hpq hi hj
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hc e e p q he he hp hq (by omega)
    obtain ⟨c1, c2, c3, -, c5, c6, -, c8, -⟩ := hc e e q p he he hq hp (by omega)
    have hx' : G.Adj (x e p) (x e q) := by
      have := hx e he
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
      exacts [this, this.symm]
    interval_cases i <;> interval_cases j <;>
      simp [hx', b1, b2, b3, b4, b5, b6, b7, b8, b9, G.adj_comm (y e p) (x e q), c1,
        G.adj_comm (z e p) (x e q), c2, G.adj_comm (w e p) (x e q), c3,
        G.adj_comm (z e p) (y e q), c5, G.adj_comm (w e p) (y e q), c6,
        G.adj_comm (w e p) (z e q), c8]
  · intro e f p q i j he hf hef hp hq hi hj
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hc e f p q he hf hp hq (by omega)
    obtain ⟨c1, c2, c3, -, c5, c6, -, c8, -⟩ := hc f e q p hf he hq hp (by omega)
    have hx' := hxx e f p q he hf hp hq hef
    interval_cases i <;> interval_cases j <;>
      simp [hx', b1, b2, b3, b4, b5, b6, b7, b8, b9, G.adj_comm (y e p) (x f q), c1,
        G.adj_comm (z e p) (x f q), c2, G.adj_comm (w e p) (x f q), c3,
        G.adj_comm (z e p) (y f q), c5, G.adj_comm (w e p) (y f q), c6,
        G.adj_comm (w e p) (z f q), c8]

end PTDMAXP
