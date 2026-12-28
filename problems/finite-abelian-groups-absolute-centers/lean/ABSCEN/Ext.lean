import Mathlib

/-! Automorphisms glued from a normal subgroup and a complement. -/

namespace ABSCEN

theorem exists_ext {T : Type*} [Group T] {N K : Subgroup T} [hN : N.Normal]
    (h : N.IsComplement' K) (φ : N ≃* N) (θ : K ≃* K)
    (hc : ∀ (k : K) (n : N), (φ ⟨k * n * (k : T)⁻¹, hN.conj_mem n n.2 k⟩ : T) =
      θ k * φ n * (θ k : T)⁻¹) :
    ∃ α : T ≃* T, (∀ n : N, α n = φ n) ∧ ∀ k : K, α k = θ k := by
  let e := SemidirectProduct.mulEquivSubgroup h
  have hcomp : ∀ g : K, (((N.normalizerMonoidHom).comp
      (Subgroup.inclusion (N.normalizer_eq_top ▸ le_top))) g).trans φ =
      φ.trans (((N.normalizerMonoidHom).comp
      (Subgroup.inclusion (N.normalizer_eq_top ▸ le_top))) (θ g)) := by
    intro k
    ext n
    exact hc k n
  let c := SemidirectProduct.congr φ θ hcomp
  have he1 : ∀ n : N, e (SemidirectProduct.inl n) = n := by
    intro n; simp [e]
  have he2 : ∀ k : K, e (SemidirectProduct.inr k) = k := by
    intro n; simp [e]
  refine ⟨(e.symm.trans c).trans e, fun n => ?_, fun k => ?_⟩
  · have : e.symm n = SemidirectProduct.inl n := by rw [MulEquiv.symm_apply_eq, he1]
    simp only [MulEquiv.trans_apply, this]
    rw [← he1 (φ n)]
    congr 1
    ext <;> simp [c]
  · have : e.symm k = SemidirectProduct.inr k := by rw [MulEquiv.symm_apply_eq, he2]
    simp only [MulEquiv.trans_apply, this]
    rw [← he2 (θ k)]
    congr 1
    ext <;> simp [c]

end ABSCEN
