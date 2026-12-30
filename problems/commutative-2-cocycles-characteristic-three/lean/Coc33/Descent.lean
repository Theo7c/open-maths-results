/-
Descent: both statements pass from a Lie algebra over a field extension `E` to its `K`-forms.
AI-written. Apache 2.0.
-/
import Coc33.Vanish

open Module TensorProduct

namespace Coc33

variable {K E L M : Type*} [Field K] [Field E] [Algebra K E] [LieRing L] [LieAlgebra K L]
  [LieRing M] [LieAlgebra E M]

/-- A trilinear identity on `E ⊗ L` may be checked on elements `1 ⊗ x`. -/
lemma tri_ext (T T' : (E ⊗[K] L) →ₗ[E] (E ⊗[K] L) →ₗ[E] (E ⊗[K] L) →ₗ[E] E)
    (h : ∀ x y z : L, T (1 ⊗ₜ x) (1 ⊗ₜ y) (1 ⊗ₜ z) = T' (1 ⊗ₜ x) (1 ⊗ₜ y) (1 ⊗ₜ z))
    (x y z : E ⊗[K] L) : T x y z = T' x y z := by
  have : T = T' := by
    refine TensorProduct.AlgebraTensorModule.curry_injective ?_
    ext x y z
    simpa using h x y z
  rw [this]

/-- The trilinear map `(x, y, z) ↦ φ([x, y], z)`. -/
noncomputable def brk (φ : LinearMap.BilinForm E (E ⊗[K] L)) :
    (E ⊗[K] L) →ₗ[E] (E ⊗[K] L) →ₗ[E] (E ⊗[K] L) →ₗ[E] E :=
  (LieModule.toEnd E (E ⊗[K] L) (E ⊗[K] L) : (E ⊗[K] L) →ₗ[E] _).compr₂ φ

lemma brk_apply (φ : LinearMap.BilinForm E (E ⊗[K] L)) (x y z : E ⊗[K] L) :
    brk φ x y z = φ ⁅x, y⁆ z := rfl

/-- The trilinear map `(x, y, z) ↦ φ(x, [y, z])`. -/
noncomputable def brk' (φ : LinearMap.BilinForm E (E ⊗[K] L)) :
    (E ⊗[K] L) →ₗ[E] (E ⊗[K] L) →ₗ[E] (E ⊗[K] L) →ₗ[E] E :=
  LinearMap.mk₂ E (fun x y => (φ x) ∘ₗ (LieAlgebra.ad E (E ⊗[K] L) y))
    (fun x x' y => by ext; simp) (fun c x y => by ext; simp)
    (fun x y y' => by ext; simp) (fun c x y => by ext; simp)

lemma brk'_apply (φ : LinearMap.BilinForm E (E ⊗[K] L)) (x y z : E ⊗[K] L) :
    brk' φ x y z = φ x ⁅y, z⁆ := rfl

lemma symm_ext {φ : LinearMap.BilinForm E (E ⊗[K] L)}
    (h : ∀ x y : L, φ (1 ⊗ₜ x) (1 ⊗ₜ y) = φ (1 ⊗ₜ y) (1 ⊗ₜ x)) (x y : E ⊗[K] L) :
    φ x y = φ y x := by
  have : φ = φ.flip := by
    refine TensorProduct.AlgebraTensorModule.curry_injective ?_
    ext x y
    simpa using h x y
  exact LinearMap.congr_fun₂ this x y

lemma bilin_ext {φ ψ : LinearMap.BilinForm E (E ⊗[K] L)}
    (h : ∀ x y : L, φ (1 ⊗ₜ x) (1 ⊗ₜ y) = ψ (1 ⊗ₜ x) (1 ⊗ₜ y)) : φ = ψ := by
  refine TensorProduct.AlgebraTensorModule.curry_injective ?_
  ext x y
  simpa using h x y

lemma bc_apply (φ : LinearMap.BilinForm K L) (x y : L) :
    φ.baseChange E ((1 : E) ⊗ₜ[K] x) ((1 : E) ⊗ₜ[K] y) = algebraMap K E (φ x y) := by
  rw [LinearMap.BilinForm.baseChange_tmul]
  simp [Algebra.algebraMap_eq_smul_one]

lemma bc_cocycle {φ : LinearMap.BilinForm K L} (h : IsCommTwoCocycle φ) :
    IsCommTwoCocycle (φ.baseChange E) := by
  have hs : ∀ x y, φ.baseChange E x y = φ.baseChange E y x :=
    symm_ext fun x y => by rw [bc_apply, bc_apply, h.1]
  refine ⟨hs, fun x y z => ?_⟩
  -- `φ([z,x],y) = -φ(y,[x,z])` and `φ([y,z],x) = φ(x,[y,z])`
  have hT := tri_ext (brk (φ.baseChange E) + brk' (φ.baseChange E))
    (brk' (φ.baseChange E)).flip (fun x y z => by
      simp only [LinearMap.add_apply, brk_apply, brk'_apply,
        LinearMap.flip_apply, LieAlgebra.ExtendScalars.bracket_tmul, mul_one, bc_apply]
      rw [← map_add]
      congr 1
      have h1 := h.2 x y z
      have h2 : φ ⁅z, x⁆ y = -φ y ⁅x, z⁆ := by
        rw [h.1, ← lie_skew, map_neg]
      rw [h2, h.1 ⁅y, z⁆ x] at h1
      linear_combination h1) x y z
  simp only [LinearMap.add_apply, brk_apply, brk'_apply,
    LinearMap.flip_apply] at hT
  have h2 : φ.baseChange E ⁅z, x⁆ y = -φ.baseChange E y ⁅x, z⁆ := by
    rw [hs, ← lie_skew, map_neg]
  rw [h2, hs ⁅y, z⁆ x]
  linear_combination hT

lemma bc_invariant {φ : LinearMap.BilinForm K L} (h : IsSymmInvariant φ) :
    IsSymmInvariant (φ.baseChange E) := by
  refine ⟨symm_ext fun x y => by rw [bc_apply, bc_apply, h.1], fun x y z => ?_⟩
  have hT := tri_ext (brk (φ.baseChange E)) (brk' (φ.baseChange E)) (fun x y z => by
    simp only [brk_apply, brk'_apply,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one, bc_apply]
    rw [h.2]) x y z
  exact hT

lemma invariant_of_bc {φ : LinearMap.BilinForm K L} (h : IsSymmInvariant (φ.baseChange E)) :
    IsSymmInvariant φ := by
  constructor
  · intro x y
    apply (algebraMap K E).injective
    rw [← bc_apply, ← bc_apply, h.1]
  · intro x y z
    apply (algebraMap K E).injective
    rw [← bc_apply, ← bc_apply]
    have := h.2 (1 ⊗ₜ x) (1 ⊗ₜ y) (1 ⊗ₜ z)
    simpa only [LieAlgebra.ExtendScalars.bracket_tmul, mul_one] using this

/-- Transport of a form along an isomorphism. -/
def tr {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra E L₁] [LieRing L₂] [LieAlgebra E L₂]
    (e : L₁ ≃ₗ⁅E⁆ L₂) (φ : LinearMap.BilinForm E L₁) : LinearMap.BilinForm E L₂ :=
  φ.compl₁₂ (e.symm : L₂ →ₗ[E] L₁) (e.symm : L₂ →ₗ[E] L₁)

section tr
variable {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra E L₁] [LieRing L₂] [LieAlgebra E L₂]
  (e : L₁ ≃ₗ⁅E⁆ L₂) {φ : LinearMap.BilinForm E L₁}

lemma tr_apply (x y : L₂) : tr e φ x y = φ (e.symm x) (e.symm y) := rfl

lemma tr_cocycle (h : IsCommTwoCocycle φ) : IsCommTwoCocycle (tr e φ) := by
  refine ⟨fun x y => h.1 _ _, fun x y z => ?_⟩
  simp only [tr_apply, LieEquiv.map_lie]
  exact h.2 _ _ _

lemma tr_invariant (h : IsSymmInvariant φ) : IsSymmInvariant (tr e φ) := by
  refine ⟨fun x y => h.1 _ _, fun x y z => ?_⟩
  simp only [tr_apply, LieEquiv.map_lie]
  exact h.2 _ _ _

lemma tr_tr : tr e.symm (tr e φ) = φ := by
  refine LinearMap.ext₂ fun x y => ?_
  change φ (e.symm (e x)) (e.symm (e y)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]
end tr

/-- Theorem 1 passes to forms. -/
theorem cocycle_iff_of_form (e : E ⊗[K] L ≃ₗ⁅E⁆ M)
    (hM : ∀ ψ : LinearMap.BilinForm E M, IsCommTwoCocycle ψ → IsSymmInvariant ψ)
    (hK : ∀ φ : LinearMap.BilinForm K L, IsSymmInvariant φ → IsCommTwoCocycle φ)
    (φ : LinearMap.BilinForm K L) : IsCommTwoCocycle φ ↔ IsSymmInvariant φ := by
  refine ⟨fun h => ?_, hK φ⟩
  have h1 := tr_invariant e.symm (hM _ (tr_cocycle e (bc_cocycle (E := E) h)))
  rw [tr_tr] at h1
  exact invariant_of_bc h1

/-- Theorem 2 passes to forms. -/
theorem finrank_of_form (e : E ⊗[K] L ≃ₗ⁅E⁆ M)
    (hM : finrank E (symmInvariantForms E M) = 1) : finrank K (symmInvariantForms K L) = 1 := by
  let i1 : AddCommGroup (LinearMap.BilinForm E M) := LinearMap.addCommGroup
  let i2 : AddCommGroup (symmInvariantForms E M) := Submodule.addCommGroup _
  obtain ⟨⟨ψ₀, hψ₀⟩, hne, hall⟩ :=
    (finrank_eq_one_iff' (K := E) (V := symmInvariantForms E M)).mp hM
  have hne : ψ₀ ≠ 0 := fun h => hne (Subtype.ext h)
  have hall : ∀ ψ, IsSymmInvariant ψ → ∃ c : E, c • ψ₀ = ψ := fun ψ hψ => by
    obtain ⟨c, hc⟩ := hall ⟨ψ, hψ⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  -- a nonzero form on `L`
  have hψ := tr_invariant e.symm hψ₀
  obtain ⟨x, y, hxy⟩ : ∃ x y : L, tr e.symm ψ₀ (1 ⊗ₜ x) (1 ⊗ₜ y) ≠ 0 := by
    by_contra! h
    apply hne
    have h0 : tr e.symm ψ₀ = 0 := bilin_ext fun x y => by rw [h]; rfl
    refine LinearMap.ext₂ fun x y => ?_
    have := LinearMap.congr_fun₂ h0 (e.symm x) (e.symm y)
    change ψ₀ (e (e.symm x)) (e (e.symm y)) = _ at this
    rwa [e.apply_symm_apply, e.apply_symm_apply] at this
  obtain ⟨f, hf⟩ : ∃ f : E →ₗ[K] K, f (tr e.symm ψ₀ (1 ⊗ₜ x) (1 ⊗ₜ y)) ≠ 0 := by
    by_contra! h
    exact hxy ((Module.forall_dual_apply_eq_zero_iff K _).mp h)
  let φ₀ : LinearMap.BilinForm K L := LinearMap.mk₂ K
    (fun x y => f (tr e.symm ψ₀ (1 ⊗ₜ x) (1 ⊗ₜ y)))
    (fun x x' y => by simp only [tmul_add, map_add, LinearMap.add_apply])
    (fun c x y => by
      rw [show (1 : E) ⊗ₜ[K] (c • x) = algebraMap K E c • ((1 : E) ⊗ₜ[K] x) by
        rw [algebraMap_smul, tmul_smul]]
      rw [map_smul, LinearMap.smul_apply, algebraMap_smul, map_smul])
    (fun x y y' => by simp only [tmul_add, map_add])
    (fun c x y => by
      rw [show (1 : E) ⊗ₜ[K] (c • y) = algebraMap K E c • ((1 : E) ⊗ₜ[K] y) by
        rw [algebraMap_smul, tmul_smul]]
      rw [map_smul, algebraMap_smul, map_smul])
  have hφ₀ : IsSymmInvariant φ₀ := by
    refine ⟨fun x y => congrArg f (hψ.1 _ _), fun x y z => congrArg f ?_⟩
    have := hψ.2 (1 ⊗ₜ x) (1 ⊗ₜ y) (1 ⊗ₜ z)
    simpa only [LieAlgebra.ExtendScalars.bracket_tmul, mul_one] using this
  have hxy₀ : φ₀ x y ≠ 0 := hf
  have hφ0 : φ₀ ≠ 0 := fun h => hxy₀ (by rw [h]; rfl)
  -- proportionality
  have hprop : ∀ φ, IsSymmInvariant φ → ∃ c : E, c • ψ₀ = tr e (φ.baseChange E) := fun φ hφ =>
    hall _ (tr_invariant e (bc_invariant hφ))
  have hval : ∀ (φ : LinearMap.BilinForm K L) (c : E), c • ψ₀ = tr e (φ.baseChange E) →
      ∀ u v, algebraMap K E (φ u v) = c * tr e.symm ψ₀ (1 ⊗ₜ u) (1 ⊗ₜ v) := by
    intro φ c hc u v
    rw [← bc_apply, ← tr_tr e (φ := φ.baseChange E), ← hc]; rfl
  obtain ⟨c₀, hc₀⟩ := hprop φ₀ hφ₀
  have hv₀ := hval φ₀ c₀ hc₀
  refine finrank_one (symmInvariantForms K L) φ₀ hφ₀ hφ0 fun φ hφ => ?_
  obtain ⟨c, hc⟩ := hprop φ hφ
  have hv := hval φ c hc
  refine ⟨φ x y / φ₀ x y, LinearMap.ext₂ fun u v => ?_⟩
  change φ x y / φ₀ x y * φ₀ u v = φ u v
  rw [div_mul_eq_mul_div, div_eq_iff hxy₀]
  apply (algebraMap K E).injective
  rw [map_mul, map_mul, hv, hv, hv₀, hv₀]
  ring

end Coc33
