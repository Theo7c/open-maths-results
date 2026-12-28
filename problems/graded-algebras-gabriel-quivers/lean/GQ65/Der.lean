import GQ65.Rank

/-! Derivations with values in `Hom_k(V, W)`, and Lemma 2 for them. -/

namespace GQ65

section
variable {k : Type*} [Field k] {C D : Type*} [Ring C] [Algebra k C] [Ring D] [Algebra k D]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Derivations `C → Hom_k(V, W)`: `δ (a b) = a δ(b) + δ(a) b`. -/
def Der (ρ : C →ₐ[k] Module.End k V) (σ : C →ₐ[k] Module.End k W) :
    Submodule k (C →ₗ[k] V →ₗ[k] W) where
  carrier := {δ | ∀ a b v, δ (a * b) v = σ a (δ b v) + δ a (ρ b v)}
  zero_mem' := by intro a b v; simp
  add_mem' := by
    intro x y hx hy a b v
    simp only [LinearMap.add_apply, hx a b v, hy a b v, map_add]; abel
  smul_mem' := by
    intro r x hx a b v
    simp only [LinearMap.smul_apply, hx a b v, map_smul, smul_add]

/-- `Hom_C(V, W)`. -/
def Intw (ρ : C →ₐ[k] Module.End k V) (σ : C →ₐ[k] Module.End k W) :
    Submodule k (V →ₗ[k] W) where
  carrier := {h | ∀ a v, σ a (h v) = h (ρ a v)}
  zero_mem' := by intro a v; simp
  add_mem' := by
    intro x y hx hy a v
    simp only [LinearMap.add_apply, map_add, hx a v, hy a v]
  smul_mem' := by
    intro r x hx a v
    simp only [LinearMap.smul_apply, map_smul, hx a v]

variable {ρ : C →ₐ[k] Module.End k V} {σ : C →ₐ[k] Module.End k W}

theorem Der.map_mul {δ : C →ₗ[k] V →ₗ[k] W} (h : δ ∈ Der ρ σ) (a b : C) (v : V) :
    δ (a * b) v = σ a (δ b v) + δ a (ρ b v) := h a b v

theorem Der.map_one {δ : C →ₗ[k] V →ₗ[k] W} (h : δ ∈ Der ρ σ) : δ 1 = 0 := by
  ext v
  have := h 1 1 v
  simpa using this

/-- Pulling derivations back along a surjection whose kernel all derivations kill. -/
theorem der_comp_equiv (π : C →ₐ[k] D) (hπ : Function.Surjective π)
    (ρ : D →ₐ[k] Module.End k V) (σ : D →ₐ[k] Module.End k W)
    (hk : ∀ δ ∈ Der (ρ.comp π) (σ.comp π), ∀ c, π c = 0 → δ c = 0) :
    Nonempty (Der ρ σ ≃ₗ[k] Der (ρ.comp π) (σ.comp π)) := by
  let F : Der ρ σ →ₗ[k] Der (ρ.comp π) (σ.comp π) :=
    { toFun := fun δ => ⟨δ.1.comp π.toLinearMap, fun a b v => by simpa using δ.2 (π a) (π b) v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro x y h
    ext d v
    obtain ⟨c, rfl⟩ := hπ d
    exact LinearMap.congr_fun (LinearMap.congr_fun (congrArg Subtype.val h) c) v
  · intro δ
    obtain ⟨s, hs⟩ := π.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hπ)
    have hs' : ∀ d, π (s d) = d := fun d => LinearMap.congr_fun hs d
    have key : ∀ c d, π c = d → δ.1 (s d) = δ.1 c := by
      intro c d h
      rw [← sub_eq_zero, ← map_sub]
      exact hk _ δ.2 _ (by rw [map_sub, hs', h, sub_self])
    refine ⟨⟨δ.1.comp s, fun a b v => ?_⟩, ?_⟩
    · have := δ.2 (s a) (s b) v
      simp only [LinearMap.comp_apply]
      rw [key (s a * s b) (a * b) (by rw [_root_.map_mul, hs', hs']), this]
      simp [hs']
    · ext c v
      exact LinearMap.congr_fun (key c _ rfl) v

theorem ideal_sq (I : Ideal C) : I ^ 2 = I * I := by
  rw [Submodule.pow_succ, Submodule.pow_one]

/-- A derivation kills `I²` when `I` acts as zero on both modules. -/
theorem der_kills_sq (I : Ideal C) (hρ : ∀ a ∈ I, ρ a = 0) (hσ : ∀ a ∈ I, σ a = 0)
    {δ : C →ₗ[k] V →ₗ[k] W} (h : δ ∈ Der ρ σ) {c : C} (hc : c ∈ I ^ 2) : δ c = 0 := by
  rw [ideal_sq] at hc
  refine Submodule.mul_induction_on hc (fun a ha b hb => ?_) fun x y hx hy => ?_
  · ext v
    rw [Der.map_mul h, hσ a ha, hρ b hb]; simp
  · rw [map_add, hx, hy, add_zero]

end
end GQ65
