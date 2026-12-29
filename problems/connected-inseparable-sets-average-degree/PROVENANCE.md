# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic), following J. Devine's method | on paper |
| First review | Claude Opus 5.6 (Anthropic), same family as the author | no error found in the theorems; one overstated credit sentence and some attributions corrected afterwards. Its random graph tests rarely reached the case with blocks present and did not test the side-graph construction |
| Final review | GPT 6.2 Sol (OpenAI), read-only | every checked claim holds, including all 42 items taken from Devine; it asked for two wording changes to the credit paragraph, made afterwards and not reviewed again. It did not compare the text with the original papers or judge novelty |
| Search for earlier work | Claude (several runs) | see [prior art](PRIOR-ART.md) |

**Checksums (SHA-256).** The final review read a proof.md with checksum `107c851b783844a5c6129cad1b68f4f0a8d655701802ed50be4236656dc81115`. proof.md here has `10c1e7993f11c419be632c8e270d20af7cab316cc28b2f26f5e689b17889b5bd`: it differs in the two credit-paragraph wording changes, in its status line, and in backslashes that make the text display correctly.

**Relies on (cited, not proved here).** Konig's theorem on bipartite matchings.

**Lean.** None. Target statement (written by hand, **not compiled or type-checked**):

```lean
import Mathlib
variable {V : Type} [Fintype V] [DecidableEq V]

/-- x and y cannot be separated by deleting fewer than k other vertices. -/
def Insep (G : SimpleGraph V) (k : ℕ) (x y : V) : Prop :=
  ∀ (S : Set V), S.ncard < k → ∀ (hx : x ∉ S) (hy : y ∉ S),
    (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩

theorem connected_inseparable_of_average_degree
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (k : ℕ) (hk : 3 ≤ k)
    (h : (2 * k - 3) * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    ∃ X : Finset V, k ≤ X.card ∧ (∀ x ∈ X, ∀ y ∈ X, Insep G k x y) ∧
      (G.induce (X : Set V)).Connected := by
  sorry
```
