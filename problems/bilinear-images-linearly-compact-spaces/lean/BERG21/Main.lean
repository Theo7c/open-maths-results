import BERG21.ThmA
import BERG21.ThmB4
import BERG21.Explicit

/-! The Corollary (Question 21) and the axiom report. -/

open Cardinal

universe u

namespace BERG21

theorem corollary21 : Corollary21.{u} := by
  intro k _
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  have hfin : Finite k → Question21Sep k := by
    intro _ A B C _ _ _ _ _ _ _ _ _ hA hB hC f hf
    exact closedSep_of_hasC (theoremB1 k (weight k C)) A B C hA hB hC le_rfl f hf
  have hsep : Question21Sep k → Question21 k :=
    fun h A B C _ _ _ _ _ _ _ _ _ hA hB hC f hf => h A B C hA hB hC f hf.separately
  have hinf : Question21 k → Finite k := by
    intro h
    by_contra hk
    have : Infinite k := not_finite_iff_infinite.1 hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := explicitCounterexample k
    -- `Fin 2` is replaced by a copy in the universe of `k`
    let e : (ULift.{u} (Fin 2) → k) ≃L[k] (Fin 2 → k) :=
      ContinuousLinearEquiv.piCongrLeft k (fun _ => k) Equiv.ulift
    have h6 := h (ULift.{u} (Fin 2) → k) (Option k → k) (Option k → k)
      isLinearlyCompact_pi h2 h2 ((explicitMap k).comp (e : (ULift.{u} (Fin 2) → k) →ₗ[k] (Fin 2 → k)))
      (h3.comp (e.continuous.prodMap continuous_id))
    have h7 : image ((explicitMap k).comp (e : (ULift.{u} (Fin 2) → k) →ₗ[k] (Fin 2 → k))) = image (explicitMap k) := by
      ext c
      constructor
      · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨(e a, b), rfl⟩
      · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨(e.symm a, b), by simp⟩
    rw [h7] at h6
    exact h5 (h6.closure_eq ▸ h4)
  exact ⟨⟨hinf, fun h => hsep (hfin h)⟩, ⟨fun h => hinf (hsep h), hfin⟩⟩

/-- The last sentence of the Corollary: for `k` algebraically closed the image is closed when the
weight of the target is below `|k|`; weight at most `|k|` is not enough. -/
theorem corollary_algClosed (k : Type u) [Field k] [IsAlgClosed k] [TopologicalSpace k]
    [DiscreteTopology k] :
    (∀ κ < #k, ClosedImages κ k) ∧ ¬ ClosedImages #k k ∧ weight k (Option k → k) = #k := by
  have hinf : ℵ₀ ≤ #k := by
    have : Infinite k := IsAlgClosed.instInfinite
    exact aleph0_le_mk k
  refine ⟨fun κ hκ => ?_, fun h => ?_, ?_⟩
  · rcases lt_or_ge κ ℵ₀ with h | h
    · -- finite weight: the image is closed because the target is discrete
      intro A B C _ _ _ _ _ _ _ _ _ hA hB hC hw f _
      obtain ⟨J, hJ, ⟨e⟩⟩ := hC.exists_equiv
      have : Finite J := lt_aleph0_iff_finite.1 ((hJ.trans_le hw).trans_lt h)
      have : DiscreteTopology C := e.toHomeomorph.isEmbedding.discreteTopology
      exact isClosed_discrete _
    · exact ((theoremA k κ h).1).2 ((theoremB3 k κ h).2 hκ)
  · exact lt_irrefl _ ((theoremB3 k #k hinf).1 (((theoremA k #k hinf).1).1 h))
  · rw [weight_pi, mk_option, add_one_eq hinf]

end BERG21

open BERG21
#print axioms isLinearlyCompact_iff
#print axioms weight_pi
#print axioms explicitCounterexample
#print axioms corollary21
#print axioms corollary_algClosed
#print axioms SeparatelyCont.jointly
#print axioms theoremA
#print axioms theoremB1
#print axioms theoremB2
#print axioms theoremB3
#print axioms theoremB4Real
#print axioms theoremB4Henselian
#print axioms padic_fails
#print axioms laurent_fails
