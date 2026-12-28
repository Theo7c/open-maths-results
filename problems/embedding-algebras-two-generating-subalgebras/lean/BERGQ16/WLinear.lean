import Mathlib

/-! # Two facts of plain linear algebra used in the step -/
namespace BERGQ16.W
open Finsupp Cardinal
universe u

/-- A left inverse on a subspace. -/
theorem exists_retract {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (S : Submodule k V) (h : ∀ x ∈ S, f x = 0 → x = 0) :
    ∃ g : W →ₗ[k] V, ∀ x ∈ S, g (f x) = x := by
  obtain ⟨g, hg⟩ := (f ∘ₗ S.subtype).exists_leftInverse_of_injective (by
    rw [LinearMap.ker_eq_bot']
    exact fun x hx => Subtype.ext (h x x.2 hx))
  exact ⟨S.subtype ∘ₗ g, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hg ⟨x, hx⟩)⟩

/-- Solve `T ∘ K = τ` on `W`, with values in `Q`. -/
theorem exists_factor {k V F : Type u} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup F] [Module k F]
    (W Q : Submodule k V) (τ : V →ₗ[k] V) (κ : V →ₗ[k] F) (hQ : ∀ v ∈ W, τ v ∈ Q)
    (hk : ∀ v ∈ W, κ v = 0 → τ v = 0) :
    ∃ T : F →ₗ[k] V, (∀ v ∈ W, T (κ v) = τ v) ∧ ∀ z, T z ∈ Q := by
  let κ' : W →ₗ[k] F := κ ∘ₗ W.subtype
  obtain ⟨σ, hσ⟩ := κ'.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨p, hp⟩ := (LinearMap.range κ').subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨τ ∘ₗ W.subtype ∘ₗ σ ∘ₗ p, fun v hv => ?_, fun z => hQ _ (Subtype.prop _)⟩
  have h1 : p (κ v) = κ'.rangeRestrict ⟨v, hv⟩ := LinearMap.congr_fun hp (κ'.rangeRestrict ⟨v, hv⟩)
  have h2 : κ (σ (p (κ v)) : V) = κ v := by
    have := congrArg Subtype.val (LinearMap.congr_fun hσ (p (κ v)))
    rw [h1] at this ⊢
    exact this
  have h3 := hk ((σ (p (κ v)) : V) - v) (sub_mem (Subtype.prop _) hv) (by rw [map_sub, h2, sub_self])
  rw [map_sub, sub_eq_zero] at h3
  exact h3

/-- A complement of `H` in `W` with a basis indexed inside `K`. -/
theorem exists_compl {k V K : Type u} [Field k] [AddCommGroup V] [Module k V] (hK : Module.rank k V ≤ #K)
    (H W : Submodule k V) (hHW : H ≤ W) :
    ∃ (J : Type u) (ι : J → K) (c : J → V) (P : V →ₗ[k] V) (γ : V →ₗ[k] (J →₀ k)),
      Function.Injective ι ∧ (∀ j, c j ∈ W) ∧ (∀ v, P v ∈ H) ∧
      (∀ v ∈ W, v = P v + linearCombination k c (γ v)) ∧ (∀ h ∈ H, P h = h ∧ γ h = 0) ∧
      (∀ h ∈ H, ∀ ψ, h + linearCombination k c ψ = 0 → h = 0 ∧ ψ = 0) := by
  obtain ⟨C₀, hC⟩ := H.exists_isCompl
  let C := C₀ ⊓ W
  let b := Module.Basis.ofVectorSpace k C
  have hcard : #(Module.Basis.ofVectorSpaceIndex k C) ≤ #K := by
    rw [b.mk_eq_rank'']; exact (Submodule.rank_le _).trans hK
  obtain ⟨ι⟩ := hcard
  obtain ⟨Q, hQ⟩ := C.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hQ' : ∀ y : C, Q y = y := fun y => LinearMap.congr_fun hQ y
  let P : V →ₗ[k] V := H.subtype ∘ₗ Submodule.linearProjOfIsCompl H C₀ hC
  have hP : ∀ v, P v ∈ H := fun v => Subtype.prop _
  have hPH : ∀ h ∈ H, P h = h := fun h hh =>
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hC ⟨h, hh⟩)
  have hPC : ∀ v, v - P v ∈ C₀ := fun v => by
    rw [← Submodule.linearProjOfIsCompl_ker hC, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (Submodule.linearProjOfIsCompl_apply_left hC _).symm
  have hlc : ∀ ψ, linearCombination k (fun j => (b j : V)) ψ = (linearCombination k b ψ : C) := fun ψ => by
    rw [← Submodule.subtype_apply, Finsupp.apply_linearCombination]; rfl
  refine ⟨_, ι, fun j => b j, P, b.repr.toLinearMap ∘ₗ Q ∘ₗ (LinearMap.id - P), ι.injective,
    fun j => (b j).2.2, hP, fun v hv => ?_, fun h hh => ⟨hPH h hh, ?_⟩, fun h hh ψ h0 => ?_⟩
  · have : Q (v - P v) = ⟨v - P v, hPC v, sub_mem hv (hHW (hP v))⟩ := hQ' ⟨v - P v, _⟩
    rw [hlc]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, this,
      LinearEquiv.coe_coe, b.linearCombination_repr]
    abel
  · simp [hPH h hh]
  · rw [hlc] at h0
    have hz : ((linearCombination k b ψ : C) : V) = 0 := by
      have h1 : h = -((linearCombination k b ψ : C) : V) := eq_neg_of_add_eq_zero_left h0
      have h2 : h ∈ C₀ := by rw [h1]; exact neg_mem (Subtype.prop _ : _ ∈ C).1
      have h3 : h = 0 := Submodule.disjoint_def.1 hC.disjoint h hh h2
      rwa [h3, zero_add] at h0
    refine ⟨by rwa [hz, add_zero] at h0, ?_⟩
    have := congrArg b.repr (Subtype.ext hz : linearCombination k b ψ = 0)
    simpa using this

end BERGQ16.W
