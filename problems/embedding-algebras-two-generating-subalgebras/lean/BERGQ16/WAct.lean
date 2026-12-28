import BERGQ16.WFacts
import BERGQ16.WLinear

/-! # Extending the action of `B` by one level -/
namespace BERGQ16.W
open Finsupp
open scoped Classical
universe u
variable {k M B X K J Λ : Type u} [Field k] [AddCommGroup M] [Module k M] [Ring B] [Algebra k B]

namespace Lay
variable (L : Lay k M B X K J Λ)

/-- Left multiplication by `b` on the source. -/
noncomputable def mu (b : B) : L.Src →ₗ[k] L.Src := Finsupp.mapRange.linearMap (LinearMap.mulLeft k b)
@[simp] theorem mu_apply (b : B) (φ : L.Src) (w) : L.mu b φ w = b * φ w := by simp [mu]

/-- `Φ` is injective on sources supported on factors, also modulo `H`. -/
theorem Φ_inj {L : Lay k M B X K J Λ} {l : ℕ} (ok : L.Ok l) {H : Submodule k (Big M X K)}
    (hH : ∀ h ∈ H, ∀ i, i.1 = L.n → h i = 0)
    (hcl : ∀ h ∈ H, ∀ ψ, h + linearCombination k L.c ψ = 0 → h = 0 ∧ ψ = 0)
    {h : Big M X K} (hh : h ∈ H) {φ : L.Src} (hφ : L.Sup l φ) (h0 : h + L.Φ φ = 0) : h = 0 ∧ φ = 0 := by
  have hV : L.Van 0 φ := van_of_comp ok hφ fun q _ b j => by
    have := DFunLike.congr_fun h0 (L.n, q, b, L.ι j)
    rwa [Finsupp.add_apply, hH h hh _ rfl, zero_add] at this
  let ψ : J →₀ k := (φ.comapDomain (fun j => (([] : List Bool), j))
    (fun _ _ _ _ h => (Prod.mk.inj h).2)).mapRange (L.bB.coord none) (map_zero _)
  have hψ : ∀ j, ψ j = L.co [] j none φ := fun j => rfl
  have hφψ : φ = linearCombination k (fun j => (single (([] : List Bool), j) (L.bB none) : L.Src)) ψ := by
    ext ⟨u, j⟩ : 1
    have e : φ (u, j) = L.co u j none φ • L.bB none := eq_smul_of_co fun b => (hV u (Nat.zero_le _)).1 b j
    rw [e, linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, Prod.mk.injEq]
    rcases u with _ | ⟨a, u⟩
    · simp only [true_and, smul_ite, smul_zero]
      rw [Finset.sum_ite_eq' ψ.support j]
      split_ifs with hj
      · rw [hψ]
      · rw [← hψ, Finsupp.notMem_support_iff.1 hj, zero_smul]
    · rw [(hV u (Nat.zero_le _)).2]; simp
  have e2 : L.Φ φ = linearCombination k L.c ψ := by
    conv_lhs => rw [hφψ]
    rw [Finsupp.apply_linearCombination]
    exact congrArg (fun f => linearCombination k f ψ) (funext fun j => L.Φ_none [] j)
  rw [e2] at h0
  obtain ⟨h1, h2⟩ := hcl h hh ψ h0
  exact ⟨h1, by rw [hφψ, h2, map_zero]⟩

variable (l : ℕ)

/-- Sources supported on factors. -/
def supS : Submodule k L.Src where
  carrier := {φ | L.Sup l φ}
  add_mem' := fun ha hb u j h => by rw [Finsupp.add_apply, ha u j h, hb u j h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c φ hφ u j h => by rw [Finsupp.smul_apply, hφ u j h, smul_zero]

theorem mem_supS {φ : L.Src} : φ ∈ L.supS l ↔ L.Sup l φ := Iff.rfl

/-- The new domain as a submodule. -/
noncomputable def domS (H : Submodule k (Big M X K)) : Submodule k (Big M X K) := H ⊔ (L.supS l).map L.Φ

theorem mem_domS {H : Submodule k (Big M X K)} {y : Big M X K} : y ∈ L.domS l H ↔ y ∈ Dom L l H := by
  rw [domS, Submodule.mem_sup]
  constructor
  · rintro ⟨h, hh, _, ⟨φ, hφ, rfl⟩, rfl⟩; exact ⟨h, hh, φ, hφ, rfl⟩
  · rintro ⟨h, hh, φ, hφ, rfl⟩; exact ⟨h, hh, _, ⟨φ, hφ, rfl⟩, rfl⟩

variable {L l}

/-- The extended action. -/
theorem exists_act (ok : L.Ok l) {H : Submodule k (Big M X K)}
    (hH : ∀ h ∈ H, ∀ i, i.1 = L.n → h i = 0)
    (hcl : ∀ h ∈ H, ∀ ψ, h + linearCombination k L.c ψ = 0 → h = 0 ∧ ψ = 0)
    (β : B →ₗ[k] Module.End k (Big M X K)) :
    ∃ β' : B →ₗ[k] Module.End k (Big M X K), ∀ b, ∀ h ∈ H, ∀ φ, L.Sup l φ →
      β' b (h + L.Φ φ) = β b h + L.Φ (L.mu b φ) := by
  let S : Submodule k (Big M X K × L.Src) := H.prod (L.supS l)
  let Ψ : (Big M X K × L.Src) →ₗ[k] Big M X K := LinearMap.coprod LinearMap.id L.Φ
  have hΨ : ∀ h φ, Ψ (h, φ) = h + L.Φ φ := fun h φ => by simp [Ψ]
  obtain ⟨g, hg⟩ := exists_retract Ψ S (by
    rintro ⟨h, φ⟩ hs h0
    obtain ⟨rfl, rfl⟩ := Φ_inj ok hH hcl hs.1 hs.2 ((hΨ h φ).symm.trans h0)
    rfl)
  let ac : B →ₗ[k] ((Big M X K × L.Src) →ₗ[k] Big M X K) :=
    { toFun := fun b => LinearMap.coprod (β b) (L.Φ ∘ₗ L.mu b)
      map_add' := fun b b' => by
        have : L.mu (b + b') = L.mu b + L.mu b' := 
          LinearMap.ext fun φ => Finsupp.ext fun w => by simp [mu_apply, add_mul]
        rw [this, map_add, LinearMap.comp_add]
        ext x <;> simp
      map_smul' := fun r b => by
        have : L.mu (r • b) = r • L.mu b := 
          LinearMap.ext fun φ => Finsupp.ext fun w => by simp [mu_apply]
        rw [this, map_smul, LinearMap.comp_smul]
        ext x <;> simp }
  refine ⟨{ toFun := fun b => ac b ∘ₗ g
            map_add' := fun b b' => by rw [map_add, LinearMap.add_comp]
            map_smul' := fun r b => by rw [map_smul, LinearMap.smul_comp]; rfl }, fun b h hh φ hφ => ?_⟩
  have h1 : g (h + L.Φ φ) = (h, φ) := by
    rw [← hΨ]; exact hg (h, φ) ⟨hh, hφ⟩
  change ac b (g (h + L.Φ φ)) = _
  rw [h1]
  simp [ac]

/-- Linear combinations of arguments. -/
theorem Φ_lc_none (u : List Bool) (ζ : J →₀ k) (b : B) :
    L.Φ (L.mu b (linearCombination k (fun j => (single (u, j) (L.bB none) : L.Src)) ζ)) =
      linearCombination k (fun j => L.Φ (single (u, j) (b * L.bB none))) ζ := by
  rw [Finsupp.apply_linearCombination, Finsupp.apply_linearCombination]
  refine congrArg (fun f => linearCombination k f ζ) (funext fun j => ?_)
  simp [mu, Function.comp]

theorem lc_sup {u : List Bool} (hu : InT (code2 L.code) l u) (ζ : J →₀ k) :
    L.Sup l (linearCombination k (fun j => (single (u, j) (L.bB none) : L.Src)) ζ) := by
  rw [← mem_supS, linearCombination_apply]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ fun u' j' h => ?_
  rw [Finsupp.single_apply, ite_eq_right]
  rintro h'
  exact h ((Prod.mk.inj h').1 ▸ hu)

theorem lc_arg_mem {H : Submodule k (Big M X K)} {u : List Bool} (hu : InT (code2 L.code) l u) (ζ : J →₀ k) :
    linearCombination k (L.arg u) ζ ∈ L.domS l H := by
  refine Submodule.mem_sup_right ⟨_, lc_sup hu ζ, ?_⟩
  rw [Finsupp.apply_linearCombination]
  exact congrArg (fun f => linearCombination k f ζ) (funext fun j => L.Φ_none u j)

/-- `b · arg = out`. -/
theorem act_arg (h1 : L.bB none = 1) {H : Submodule k (Big M X K)} {β β' : B →ₗ[k] Module.End k (Big M X K)}
    (h : ∀ b, ∀ h ∈ H, ∀ φ, L.Sup l φ → β' b (h + L.Φ φ) = β b h + L.Φ (L.mu b φ))
    {u : List Bool} (hu : InT (code2 L.code) l u) (ζ : J →₀ k) (b : X) :
    β' (L.bB (some b)) (linearCombination k (L.arg u) ζ) = linearCombination k (fun j => L.out u b j) ζ := by
  have h2 := h (L.bB (some b)) 0 H.zero_mem _ (lc_sup hu ζ)
  rw [map_zero, zero_add, zero_add, Φ_lc_none, h1, mul_one] at h2
  rw [← h1, Finsupp.apply_linearCombination] at h2
  have e1 : (L.Φ ∘ fun j => (single (u, j) (L.bB none) : L.Src)) = L.arg u := by
    ext1 j; exact L.Φ_none u j
  have e2 : (fun j => L.Φ (single (u, j) (L.bB (some b)))) = fun j => L.out u b j := by
    ext1 j; exact L.Φ_some u j b
  rw [e1, e2] at h2
  exact h2

end Lay
end BERGQ16.W
