import BERG21.LinCpt

/-! Section 1: the explicit counterexample over every infinite field. -/

open Topology

universe u

namespace BERG21

theorem explicitCounterexample : ExplicitCounterexample.{u} := by
  classical
  intro k _ _ _ _
  refine ⟨isLinearlyCompact_pi, isLinearlyCompact_pi, ?_, ?_, ?_⟩
  · refine continuous_pi fun o => ?_
    rcases o with _ | t
    · change Continuous fun p : (Fin 2 → k) × (Option k → k) => p.1 1 * p.2 none
      fun_prop
    · change Continuous fun p : (Fin 2 → k) × (Option k → k) =>
        (p.1 0 - t * p.1 1) * p.2 (some t)
      fun_prop
  · rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨F, hF⟩ := mem_nhds_pi_iff.1 hU
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (F.preimage some (by simp))
    let b : Option k → k := fun o => o.elim 1 fun t => (x - t)⁻¹
    refine ⟨explicitMap k ![x, 1] b, hF _ ?_, ⟨(_, _), rfl⟩⟩
    rintro (_ | t) ht
    · simp [explicitMap, b]
    · have : x - t ≠ 0 := sub_ne_zero.2 fun h => hx (by simpa [h] using ht)
      simp [explicitMap, b, this]
  · rintro ⟨⟨a, b⟩, h⟩
    have h0 : a 1 * b none = 1 := congrFun h none
    have h1 : (a 0 - a 0 / a 1 * a 1) * b (some (a 0 / a 1)) = 1 :=
      congrFun h (some (a 0 / a 1))
    have hz : a 1 ≠ 0 := left_ne_zero_of_mul_eq_one h0
    rw [div_mul_cancel₀ _ hz, sub_self, zero_mul] at h1
    exact zero_ne_one h1

end BERG21
