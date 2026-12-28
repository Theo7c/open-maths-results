import Mathlib

/-! # Choosing operators that generate a copy of `S`
On a big space `M` we choose operators such that a given family `σ` lies in the algebra they generate with
a family `c`. -/
namespace BERGQ16.W
open Finsupp Cardinal
universe u
variable {k M : Type u} [Field k] [AddCommGroup M] [Module k M]

/-- `p₁ ∘ c γ ∘ p₂ = σ γ` once the vectors `c γ (p₂ v)` are independent. -/
theorem exists_p1 {Γ : Type u} (c σ : Γ → Module.End k M) (p₂ : Module.End k M)
    (h : ∀ f : Γ →₀ M, f.sum (fun γ v => c γ (p₂ v)) = 0 → f = 0) :
    ∃ p₁ : Module.End k M, ∀ γ, p₁ * c γ * p₂ = σ γ := by
  let F : (Γ →₀ M) →ₗ[k] M := Finsupp.lsum k fun γ => c γ ∘ₗ p₂
  have hF : LinearMap.ker F = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    exact h f hf
  obtain ⟨g, hg⟩ := F.exists_leftInverse_of_injective hF
  refine ⟨(Finsupp.lsum k σ) ∘ₗ g, fun γ => LinearMap.ext fun v => ?_⟩
  have h1 : F (single γ v) = c γ (p₂ v) := by simp [F]
  have h2 := LinearMap.congr_fun hg (single γ v)
  change (Finsupp.lsum k σ) (g (c γ (p₂ v))) = _
  rw [← h1, show g (F (single γ v)) = single γ v from h2]
  simp

/-- Countably many operators from three: `p₁ hⁱ p₂ = σ i`. -/
theorem exists_three (hM : ℵ₀ ≤ Module.rank k M) (σ : ℕ → Module.End k M) :
    ∃ p₁ h p₂ : Module.End k M, ∀ i, p₁ * h ^ i * p₂ = σ i := by
  have e : Nonempty (M ≃ₗ[k] (ℕ →₀ M)) := by
    have : Module.rank k (ℕ →₀ M) = Module.rank k M := by
      rw [rank_finsupp, Cardinal.lift_uzero, mk_nat, lift_aleph0, aleph0_mul_eq hM]
    exact Module.nonempty_linearEquiv_iff_rank_eq.2 this.symm
  obtain ⟨e⟩ := e
  let sh : (ℕ →₀ M) →ₗ[k] (ℕ →₀ M) := Finsupp.lmapDomain M k Nat.succ
  let h : Module.End k M := e.symm.toLinearMap ∘ₗ sh ∘ₗ e.toLinearMap
  let p₂ : Module.End k M := e.symm.toLinearMap ∘ₗ Finsupp.lsingle 0
  have hi : ∀ (i : ℕ) v, (h ^ i) (p₂ v) = e.symm (single i v) := by
    intro i v
    induction i with
    | zero => simp [p₂]
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih]; simp [h, sh, Finsupp.mapDomain_single]
  obtain ⟨p₁, hp⟩ := exists_p1 (k := k) (Γ := ULift.{u} ℕ) (fun i => h ^ i.down) (fun i => σ i.down) p₂ (by
    intro f hf
    have h1 : f.sum (fun i v => (h ^ i.down) (p₂ v)) = e.symm (f.mapDomain ULift.down) := by
      rw [Finsupp.mapDomain, map_finsuppSum]
      exact Finsupp.sum_congr fun i _ => hi _ _
    rw [h1] at hf
    have h2 := e.symm.map_eq_zero_iff.1 hf
    exact Finsupp.mapDomain_injective ULift.down_injective (by rw [h2, Finsupp.mapDomain_zero]))
  exact ⟨p₁, h, p₂, fun i => hp ⟨i⟩⟩

/-- Few operators are values of a surjection-like family. -/
theorem exists_cover {Γ X : Type u} [Nonempty Γ] (h : #Γ ≤ #X) : ∃ f : X → Γ, Function.Surjective f := by
  obtain ⟨i⟩ := h
  exact ⟨Function.invFun i, Function.invFun_surjective i.injective⟩

/-- `A` acting on `Y →₀ A`: operators from a basis of `A` and two more, when `Y` is as big as the space. -/
theorem exists_two {A Y Γ : Type u} [Ring A] [Algebra k A] (hY : Module.rank k (Y →₀ A) ≤ #Y)
    (c : Γ → A) (hc : LinearIndependent k c) (σ : Γ → Module.End k (Y →₀ A)) :
    ∃ p₁ p₂ : Module.End k (Y →₀ A), ∀ γ, p₁ * Finsupp.mapRange.linearMap (LinearMap.mulLeft k (c γ)) * p₂ = σ γ := by
  let b := Module.Basis.ofVectorSpace k (Y →₀ A)
  obtain ⟨ι⟩ : #(Module.Basis.ofVectorSpaceIndex k (Y →₀ A)) ≤ #Y := by rwa [b.mk_eq_rank'']
  -- `p₂ v = Σ_y (coordinate y of v) • 1`
  let p₂ : Module.End k (Y →₀ A) :=
    (Finsupp.mapRange.linearMap (Algebra.linearMap k A)) ∘ₗ (Finsupp.lmapDomain k k ι) ∘ₗ b.repr.toLinearMap
  have hp : ∀ v, p₂ v = 0 → v = 0 := by
    intro v hv
    by_cases hA : Subsingleton A
    · exact Subsingleton.elim _ _
    have : Nontrivial A := not_subsingleton_iff_nontrivial.1 hA
    have h1 : Finsupp.mapDomain ι (b.repr v) = 0 := by
      ext y
      have := DFunLike.congr_fun hv y
      simpa [p₂] using this
    exact b.repr.map_eq_zero_iff.1 (Finsupp.mapDomain_injective ι.injective (by rw [h1, Finsupp.mapDomain_zero]))
  have hs : ∀ v y, ∃ r : k, p₂ v y = algebraMap k A r := fun v y => ⟨_, by simp [p₂]; rfl⟩
  choose r hr using hs
  obtain ⟨p₁, h⟩ := exists_p1 (k := k) (fun γ => Finsupp.mapRange.linearMap (LinearMap.mulLeft k (c γ))) σ p₂ (by
    intro f hf
    ext1 γ
    refine hp _ ?_
    ext y
    have h1 := DFunLike.congr_fun hf y
    rw [Finsupp.sum, Finsupp.finsetSum_apply] at h1
    have h2 : ∑ γ ∈ f.support, r (f γ) y • c γ = 0 := by
      rw [← h1.trans (Finsupp.zero_apply)]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp [hr, Algebra.smul_def, Algebra.commutes]
    by_cases hγ : γ ∈ f.support
    · rw [hr, linearIndependent_iff'.1 hc _ _ h2 γ hγ]; simp
    · rw [Finsupp.notMem_support_iff.1 hγ, map_zero])
  exact ⟨p₁, p₂, h⟩

end BERGQ16.W
