# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | no computation |
| Early review | Gemini 4 Neon (Google), medium effort | holds; hand checks only; not counted as the final review |
| First review | Claude Opus 5.6 (Anthropic), same family as the author | holds; a random test of 87,598 small representations (57,884 of flag type) found no failure of Propositions 5 and 6; the test script was not saved |
| Final review | GPT 6.2 Sol (OpenAI), medium effort, 28 December 2026, of the statement and proof given here | holds (full resolution); two optional wording points not applied (matching left ends in X in the Corollary; discarded edges could be kept with weight zero); earlier work unverified |
| Search for earlier work | Claude (several runs) | see [prior art](PRIOR-ART.md) |

**Text changes after the final review.** The statement and proof are unchanged; only the title and status lines of proof.md differ. Both earlier reviews read the same statement and proof. Optional wording notes from the reviews are not applied.

**Relies on (cited, not proved here).** The matroid union theorem and the Rado-Perfect theorem on matroids induced by bipartite graphs.

**Lean.** None. Target statement below (written by hand, **not compiled or type-checked**):

```lean
import Mathlib
open scoped Classical
variable {E : Type} [Fintype E]

def rk (M : Matroid E) (X : Finset E) : ℕ := (M.eRk (X : Set E)).toNat

/-- J is a matching in G whose right ends are independent in N. -/
def Feasible {V : Type} (G : Finset (E × V)) (N : Matroid V) (J : Finset (E × V)) : Prop :=
  J ⊆ G ∧ Set.InjOn Prod.fst (J : Set (E × V)) ∧ Set.InjOn Prod.snd (J : Set (E × V)) ∧
  N.Indep (Prod.snd '' (J : Set (E × V)))

def IsRado (f : Finset E → ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : Finset (E × V)) (c : E × V → ℝ) (N : Matroid V),
    N.E = Set.univ ∧ ∀ X : Finset E,
      IsGreatest {w : ℝ | ∃ J, Feasible G N J ∧ (∀ p ∈ J, p.1 ∈ X) ∧ w = ∑ p ∈ J, c p} (f X)

theorem rado_weights_irrelevant (k : ℕ) (M : Fin k → Matroid E)
    (hE : ∀ i, (M i).E = Set.univ)
    (hq : ∀ i j, i ≤ j → ∀ X Y : Finset E, X ⊆ Y →
      (rk (M i) Y : ℤ) - rk (M i) X ≤ (rk (M j) Y : ℤ) - rk (M j) X)
    (a b : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : IsRado (fun X => ∑ i, a i * (rk (M i) X : ℝ))) :
    IsRado (fun X => ∑ i, b i * (rk (M i) X : ℝ)) := by
  sorry
```
