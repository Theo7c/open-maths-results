import Mathlib
/-! The algebra of Lemmas 1-3, for two symmetric nonnegative forms on a real vector space. -/
namespace Neumann

structure Sys (W : Type*) [AddCommGroup W] [Module ℝ W] where
  D : W →ₗ[ℝ] W →ₗ[ℝ] ℝ
  M : W →ₗ[ℝ] W →ₗ[ℝ] ℝ
  l : W →ₗ[ℝ] ℝ
  s : W →ₗ[ℝ] W
  e : W
  Dc : ∀ u v, D u v = D v u
  Mc : ∀ u v, M u v = M v u
  D0 : ∀ u, 0 ≤ D u u
  M0 : ∀ u, 0 ≤ M u u
  ss : ∀ u, s (s u) = u
  sD : ∀ u v, D (s u) (s v) = D u v
  sM : ∀ u v, M (s u) (s v) = M u v
  sl : ∀ u, l (s u) = l u
  se : s e = e
  De : ∀ u, D e u = 0
  A : 0 < M e e
  P : 0 < l e

namespace Sys
variable {W : Type*} [AddCommGroup W] [Module ℝ W] (S : Sys W)

noncomputable def mu : ℝ := sInf {q | ∃ u, S.M u S.e = 0 ∧ 0 < S.M u u ∧ q = S.D u u / S.M u u}
noncomputable def m : ℝ :=
  sInf {q | ∃ u, S.s u = u ∧ S.M u S.e = 0 ∧ 0 < S.M u u ∧ q = S.D u u / S.M u u}
noncomputable def ka : ℝ := sInf {q | ∃ u, S.l u = 0 ∧ 0 < S.M u u ∧ q = S.D u u / S.M u u}

lemma low {p : W → Prop} {u : W} (hu : p u) :
    sInf {q | ∃ u, p u ∧ 0 < S.M u u ∧ q = S.D u u / S.M u u} * S.M u u ≤ S.D u u := by
  rcases (S.M0 u).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact S.D0 u
  · rw [← le_div_iff₀ h]
    refine csInf_le ⟨0, ?_⟩ ⟨u, hu, h, rfl⟩
    rintro q ⟨v, -, -, rfl⟩
    exact div_nonneg (S.D0 v) (S.M0 v)

lemma mu_low {u} (h : S.M u S.e = 0) : S.mu * S.M u u ≤ S.D u u := S.low (p := fun u => S.M u S.e = 0) h
lemma ka_low {u} (h : S.l u = 0) : S.ka * S.M u u ≤ S.D u u := S.low (p := fun u => S.l u = 0) h
lemma m_low {u} (h : S.s u = u) (h' : S.M u S.e = 0) : S.m * S.M u u ≤ S.D u u := by
  have := S.low (p := fun u => S.s u = u ∧ S.M u S.e = 0) ⟨h, h'⟩
  rw [m]; simpa only [and_assoc] using this

lemma nn_sInf {p : W → Prop} : 0 ≤ sInf {q | ∃ u, p u ∧ 0 < S.M u u ∧ q = S.D u u / S.M u u} := by
  refine Real.sInf_nonneg ?_
  rintro q ⟨v, -, -, rfl⟩
  exact div_nonneg (S.D0 v) (S.M0 v)
lemma mu_nn : 0 ≤ S.mu := S.nn_sInf (p := fun u => S.M u S.e = 0)

lemma cross {o v : W} (ho : S.s o = -o) (hv : S.s v = v) : S.D o v = 0 ∧ S.M o v = 0 ∧ S.l o = 0 := by
  have h1 := S.sD o v
  have h2 := S.sM o v
  have h3 := S.sl o
  rw [ho] at h3
  rw [ho, hv] at h1 h2
  simp only [map_neg, LinearMap.neg_apply] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

lemma split (u : W) : ∃ o v, u = o + v ∧ S.s o = -o ∧ S.s v = v := by
  refine ⟨(1/2:ℝ) • (u - S.s u), (1/2:ℝ) • (u + S.s u), by module, ?_, ?_⟩
  · simp only [map_smul, map_sub, S.ss]; module
  · simp only [map_smul, map_add, S.ss]; module

lemma ka_le (h : S.mu < S.m) : S.ka ≤ S.mu := by
  refine le_of_forall_gt_imp_ge_of_dense fun q hq => ?_
  wlog hqm : q < S.m generalizing q
  · obtain ⟨r, h1, h2⟩ := exists_between h
    exact (this r h1 h2).trans (h2.le.trans (not_lt.1 hqm))
  have hne : {q | ∃ u, S.M u S.e = 0 ∧ 0 < S.M u u ∧ q = S.D u u / S.M u u}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    have h0 : S.mu = 0 := by rw [mu, hc, Real.sInf_empty]
    have : {q | ∃ u, S.s u = u ∧ S.M u S.e = 0 ∧ 0 < S.M u u ∧ q = S.D u u / S.M u u} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem] at hc ⊢
      rintro q ⟨u, -, h⟩; exact hc q ⟨u, h⟩
    rw [m, this, Real.sInf_empty, h0] at h
    exact lt_irrefl _ h
  obtain ⟨_, ⟨u, hu, hp, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hq
  rw [div_lt_iff₀ hp] at hlt
  obtain ⟨o, v, rfl, ho, hv⟩ := S.split u
  obtain ⟨c1, c2, c3⟩ := S.cross ho hv
  have c4 := (S.cross ho S.se).2.1
  have hv0 : S.M v S.e = 0 := by simpa [c4] using hu
  have c5 := S.m_low hv hv0
  have c6 := S.ka_low c3
  simp only [map_add, LinearMap.add_apply, S.Dc v o, S.Mc v o, c1, c2] at hlt
  have hv1 := mul_le_mul_of_nonneg_right hqm.le (S.M0 v)
  have h7 : S.D o o < q * S.M o o := by linarith
  have h8 : 0 < S.M o o := by
    refine (S.M0 o).lt_of_ne fun h => ?_
    rw [← h] at h7; have := S.D0 o; linarith
  exact (lt_of_mul_lt_mul_right (c6.trans_lt h7) h8.le).le

end Sys
end Neumann
