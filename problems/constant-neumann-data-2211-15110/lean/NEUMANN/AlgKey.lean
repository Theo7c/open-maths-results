import NEUMANN.Algebra
namespace Neumann
namespace Sys
variable {W : Type*} [AddCommGroup W] [Module ℝ W] (S : Sys W)

/-- `0 ≤ F(c)`, written without division by `g`. -/
def Fnn (c : ℝ) : Prop := ∀ z, S.s z = z → S.M z S.e = 0 →
  0 ≤ S.l S.e ^ 2 / S.M S.e S.e + c * (S.D z z - c * S.M z z + 2 * S.l z)

lemma key (h : S.mu < S.m) : S.ka = S.mu ↔ S.Fnn S.mu := by
  have hA := S.A
  have hP := S.P
  set c := S.mu with hc
  have c0 : 0 ≤ c := S.mu_nn
  constructor
  · intro hk z hz hz0
    set t : ℝ := -(S.l z / S.l S.e)
    have hl : S.l (z + t • S.e) = 0 := by
      simp only [map_add, map_smul, smul_eq_mul, t]; field_simp; ring
    have h1 := S.ka_low hl
    rw [hk] at h1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, S.De,
      S.Dc z S.e, S.Mc S.e z, hz0, mul_zero, add_zero, zero_add] at h1
    have h2 : c * (t * (t * S.M S.e S.e)) ≤ S.D z z - c * S.M z z := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 c0
    have h4 : S.l S.e ^ 2 / S.M S.e S.e + c * (c * (t * (t * S.M S.e S.e))) + 2 * c * S.l z =
        (S.l S.e + c * S.M S.e S.e * S.l z / S.l S.e) ^ 2 / S.M S.e S.e := by
      simp only [t]; field_simp; ring
    have h5 : 0 ≤ (S.l S.e + c * S.M S.e S.e * S.l z / S.l S.e) ^ 2 / S.M S.e S.e := by positivity
    linarith
  · intro hF
    refine le_antisymm (S.ka_le h) ?_
    have hb : ∀ w, S.l w = 0 → c * S.M w w ≤ S.D w w := by
      intro w hw
      rcases c0.eq_or_lt with h0 | c1
      · rw [← h0, zero_mul]; exact S.D0 w
      obtain ⟨o, v, rfl, ho, hv⟩ := S.split w
      obtain ⟨d1, d2, d3⟩ := S.cross ho hv
      have d4 := S.mu_low (S.cross ho S.se).2.1
      rw [← hc] at d4
      set t : ℝ := S.M v S.e / S.M S.e S.e with ht
      obtain ⟨z, hz⟩ : ∃ z, z = v - t • S.e := ⟨_, rfl⟩
      have hv' : v = z + t • S.e := by rw [hz]; module
      have hzs : S.s z = z := by rw [hz, map_sub, map_smul, S.se, hv]
      have hz0 : S.M z S.e = 0 := by
        rw [hz]; simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ht]
        field_simp; ring
      have hlz : S.l z = -(t * S.l S.e) := by
        have : S.l o + S.l v = 0 := by simpa using hw
        rw [d3, hv'] at this
        simp only [map_add, map_smul, smul_eq_mul] at this; linarith
      -- discriminant
      have hd := discrim_le_zero (a := c * (S.D z z - c * S.M z z)) (b := 2 * c * S.l z)
        (c := S.l S.e ^ 2 / S.M S.e S.e) fun x => by
          have := hF (x • z) (by rw [map_smul, hzs]) (by simp [hz0])
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
          linarith
      rw [discrim, hlz] at hd
      have hd2 : (c * S.l S.e ^ 2) * (c * t^2 * S.M S.e S.e) ≤
          (c * S.l S.e ^ 2) * (S.D z z - c * S.M z z) := by
        have e1 : 4 * (c * (S.D z z - c * S.M z z)) * (S.l S.e ^ 2 / S.M S.e S.e) * S.M S.e S.e =
          4 * (c * (S.D z z - c * S.M z z)) * S.l S.e ^ 2 := by field_simp
        have := mul_le_mul_of_nonneg_right (sub_nonpos.1 hd) hA.le
        rw [e1] at this; linarith
      have hd3 := le_of_mul_le_mul_left hd2 (by positivity)
      have ev : S.D v v = S.D z z ∧ S.M v v = S.M z z + t^2 * S.M S.e S.e := by
        constructor <;> rw [hv'] <;>
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, S.De,
          S.Dc z S.e, S.Mc S.e z, hz0] <;> ring
      simp only [map_add, LinearMap.add_apply, S.Dc v o, S.Mc v o, d1, d2, ev.1, ev.2]
      linarith
    -- the set for `ka` is nonempty unless `mu = 0`
    by_cases hne : {q | ∃ u, S.l u = 0 ∧ 0 < S.M u u ∧ q = S.D u u / S.M u u}.Nonempty
    · refine le_csInf hne ?_
      rintro q ⟨w, hw, hp, rfl⟩
      exact (le_div_iff₀ hp).2 (hb w hw)
    · -- then every odd function has zero mass, contradicting `mu < m`
      exfalso
      obtain ⟨r, h1, h2⟩ := exists_between h
      have ho : ∀ o, S.s o = -o → S.M o o = 0 := by
        intro o ho
        by_contra hn
        exact hne ⟨_, o, (S.cross ho S.se).2.2, (S.M0 o).lt_of_ne (Ne.symm hn), rfl⟩
      have hle : ∀ u, S.M u S.e = 0 → S.m * S.M u u ≤ S.D u u := by
        intro u hu
        obtain ⟨o, v, rfl, h1, h2⟩ := S.split u
        obtain ⟨c1, c2, -⟩ := S.cross h1 h2
        have := S.m_low h2 (by simpa [(S.cross h1 S.se).2.1] using hu)
        simp only [map_add, LinearMap.add_apply, S.Dc v o, S.Mc v o, c1, c2, ho o h1]
        have := S.D0 o
        linarith
      by_cases hs : {q | ∃ u, S.M u S.e = 0 ∧ 0 < S.M u u ∧ q = S.D u u / S.M u u}.Nonempty
      · refine h.not_ge (le_csInf hs ?_)
        rintro q ⟨w, hw, hp, rfl⟩
        exact (le_div_iff₀ hp).2 (hle w hw)
      · rw [Set.not_nonempty_iff_eq_empty] at hs
        have hm : {q | ∃ u, S.s u = u ∧ S.M u S.e = 0 ∧ 0 < S.M u u ∧ q = S.D u u / S.M u u} = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem] at hs ⊢
          rintro q ⟨u, -, h⟩; exact hs q ⟨u, h⟩
        rw [m, hm, Real.sInf_empty] at h
        exact absurd c0 h.not_ge

end Sys
end Neumann
