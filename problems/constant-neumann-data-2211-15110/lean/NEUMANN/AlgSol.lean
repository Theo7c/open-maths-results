import NEUMANN.Algebra
namespace Neumann
namespace Sys
variable {W : Type*} [AddCommGroup W] [Module ℝ W] (S : Sys W)

/-- Lemma 1: a solution gives the minimiser and the value. -/
lemma sol {c : ℝ} (h0 : 0 < c) (hm : c < S.m) {u : W} (hu : ∀ p, S.D u p - c * S.M u p = -S.l p) :
    ∃ z, S.s z = z ∧ S.M z S.e = 0 ∧
      c * S.l u = S.l S.e ^ 2 / S.M S.e S.e + c * (S.D z z - c * S.M z z + 2 * S.l z) ∧
      ∀ p, S.s p = p → S.M p S.e = 0 →
        S.D z z - c * S.M z z + 2 * S.l z ≤ S.D p p - c * S.M p p + 2 * S.l p := by
  have hA := S.A
  obtain ⟨o, v, rfl, ho, hv⟩ := S.split u
  have hlo := (S.cross ho hv).2.2
  have hve : ∀ p, S.s p = p → S.D v p - c * S.M v p = -S.l p := by
    intro p hp
    have := hu p
    obtain ⟨c1, c2, -⟩ := S.cross ho hp
    simpa [c1, c2] using this
  have h1 := hve S.e S.se
  rw [S.Dc, S.De] at h1
  set t : ℝ := S.l S.e / (c * S.M S.e S.e) with ht
  obtain ⟨z, hz⟩ : ∃ z, z = v - t • S.e := ⟨_, rfl⟩
  have hzs : S.s z = z := by rw [hz, map_sub, map_smul, S.se, hv]
  have hM : S.M v S.e = S.l S.e / c := by field_simp; linarith
  have hz0 : S.M z S.e = 0 := by
    rw [hz]; simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ht, hM]
    field_simp; ring
  have hzp : ∀ p, S.s p = p → S.M p S.e = 0 → S.D z p - c * S.M z p = -S.l p := by
    intro p hp hp0
    rw [← hve p hp, hz]
    simp [S.De, S.Mc S.e p, hp0]
  have hzz := hzp z hzs hz0
  refine ⟨z, hzs, hz0, ?_, fun p hp hp0 => ?_⟩
  · have hlz : S.l z = S.l v - t * S.l S.e := by rw [hz]; simp
    have : S.D z z - c * S.M z z + 2 * S.l z = S.l z := by linarith
    rw [this, hlz, map_add, hlo, ht]; field_simp; ring
  · have h2 := hzp p hp hp0
    have h3 := S.m_low (u := p - z) (by rw [map_sub, hp, hzs]) (by simp [hp0, hz0])
    have h4 := mul_le_mul_of_nonneg_right hm.le (S.M0 (p - z))
    have h5 := h4.trans h3
    simp only [map_sub, LinearMap.sub_apply, S.Dc p z, S.Mc p z] at h5
    linarith

end Sys
end Neumann
