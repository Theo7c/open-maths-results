import GQ65.Der

/-! The link with Mathlib's `Ext`:
`dim Ext¹_R(M,N) + dim Hom_k(M,N) = dim Der(R, Hom_k(M,N)) + dim Hom_R(M,N)`. -/

universe v u

namespace GQ65
open CategoryTheory Abelian TensorProduct
open scoped ModuleCat

variable {k : Type v} [Field k] {R : Type u} [Ring R] [Algebra k R]

/-- The representation of a module. -/
noncomputable abbrev rp (k : Type v) [Field k] {R : Type u} [Ring R] [Algebra k R]
    (M : Type u) [AddCommGroup M] [Module k M]
    [Module R M] [IsScalarTower k R M] : R →ₐ[k] Module.End k M := Algebra.lsmul k k M

variable {M N : Type u} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]

variable (R) in
/-- `r ⊗ m ↦ r h(m)`. -/
noncomputable def ext0 (h : M →ₗ[k] N) : R ⊗[k] M →ₗ[R] N :=
  AlgebraTensorModule.lift
    { toFun := fun r => (rp k N r).comp h
      map_add' := by intro a b; ext m; simp
      map_smul' := by intro a b; ext m; simp }

omit [Module R M] [IsScalarTower k R M] in
@[simp] theorem ext0_tmul (h : M →ₗ[k] N) (r : R) (m : M) : ext0 R h (r ⊗ₜ m) = r • h m := rfl

variable (k R M) in
/-- The multiplication map `R ⊗ M → M`. -/
noncomputable def mu : R ⊗[k] M →ₗ[R] M := ext0 R LinearMap.id

theorem mu_surj : Function.Surjective (mu k R M) := fun m => ⟨1 ⊗ₜ m, by simp [mu]⟩

theorem lift_smul {δ : R →ₗ[k] M →ₗ[k] N} (h : δ ∈ Der (rp k M) (rp k N)) (a : R)
    (x : R ⊗[k] M) :
    TensorProduct.lift δ (a • x) = a • TensorProduct.lift δ x + δ a (mu k R M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
    rw [TensorProduct.smul_tmul', TensorProduct.lift.tmul, TensorProduct.lift.tmul, smul_eq_mul,
      Der.map_mul h]
    simp [mu]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, map_add, smul_add, map_add]; abel

/-- The map `ker μ → N` attached to a derivation. -/
noncomputable def kap (δ : Der (rp (R := R) k M) (rp k N)) : LinearMap.ker (mu k R M) →ₗ[R] N where
  toFun x := TensorProduct.lift δ.1 x.1
  map_add' x y := by simp
  map_smul' a x := by
    have := lift_smul δ.2 a x.1
    rw [LinearMap.mem_ker.mp x.2, map_zero, add_zero] at this
    exact this

theorem kap_surj (f : LinearMap.ker (mu k R M) →ₗ[R] N) :
    ∃ δ : Der (rp (R := R) k M) (rp k N), kap δ = f := by
  have hmem : ∀ (a : R) (m : M), a ⊗ₜ[k] m - 1 ⊗ₜ[k] (a • m) ∈ LinearMap.ker (mu k R M) := by
    intro a m; simp [mu]
  have hf : ∀ (r : k) x, f (r • x) = r • f x := fun r x => by
    rw [← algebraMap_smul R r x, map_smul, algebraMap_smul]
  let δ : R →ₗ[k] M →ₗ[k] N := LinearMap.mk₂ k (fun a m => f ⟨_, hmem a m⟩)
    (by intro a b m; rw [← map_add]; congr 1; ext1
        simp only [Submodule.coe_add, add_smul, tmul_add, add_tmul]; abel)
    (by intro r a m; rw [← hf]; congr 1; ext1
        simp only [Submodule.coe_smul_of_tower, smul_sub, smul_tmul', smul_assoc, tmul_smul])
    (by intro a b m; rw [← map_add]; congr 1; ext1
        simp only [Submodule.coe_add, smul_add, tmul_add]; abel)
    (by intro r a m; rw [← hf]; congr 1; ext1
        simp only [Submodule.coe_smul_of_tower, smul_sub, tmul_smul, smul_comm a r m])
  have hδ : ∀ a m, δ a m = f ⟨_, hmem a m⟩ := fun _ _ => rfl
  have hD : δ ∈ Der (rp (R := R) k M) (rp k N) := by
    intro a b m
    change δ (a * b) m = a • δ b m + δ a (b • m)
    rw [hδ, hδ, hδ, ← map_smul, ← map_add]; congr 1; ext1
    simp only [Submodule.coe_add, Submodule.coe_smul, smul_sub, smul_tmul', smul_eq_mul, mul_one,
      mul_smul]
    abel
  refine ⟨⟨δ, hD⟩, ?_⟩
  have key : ∀ x : R ⊗[k] M, ∃ h : x - 1 ⊗ₜ[k] (mu k R M x) ∈ LinearMap.ker (mu k R M),
      TensorProduct.lift δ x = f ⟨_, h⟩ := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r m => exact ⟨hmem r m, rfl⟩
    | add x y hx hy =>
      obtain ⟨h1, e1⟩ := hx
      obtain ⟨h2, e2⟩ := hy
      refine ⟨by simp [mu], ?_⟩
      rw [map_add, e1, e2, ← map_add]; congr 1; ext1
      simp only [Submodule.coe_add, map_add, tmul_add]; abel
  ext x
  obtain ⟨h, e⟩ := key x.1
  change TensorProduct.lift δ x.1 = f x
  rw [e]; congr 1; ext1
  simp [LinearMap.mem_ker.mp x.2]

/-- Inner derivations. -/
noncomputable def inner (k R M N) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N] :
    (M →ₗ[k] N) →ₗ[k] Der (rp (R := R) k M) (rp k N) where
  toFun h := ⟨LinearMap.mk₂ k (fun a m => a • h m - h (a • m))
      (by intro a b m; simp only [add_smul, map_add]; abel)
      (by intro r a m; simp only [smul_assoc, map_smul, smul_sub])
      (by intro a b m; simp only [smul_add, map_add]; abel)
      (by intro r a m; simp only [map_smul, smul_sub, smul_comm a r]), by
    intro a b m
    simp [mul_smul, smul_sub]⟩
  map_add' x y := by ext a m; simp; abel
  map_smul' r x := by ext a m; simp [smul_sub, smul_comm a r]

theorem inner_apply (h : M →ₗ[k] N) (a : R) (m : M) :
    (inner k R M N h).1 a m = a • h m - h (a • m) := rfl

theorem ker_inner : LinearMap.ker (inner k R M N) = Intw (rp (R := R) k M) (rp k N) := by
  ext h
  constructor
  · intro hh a m
    have := LinearMap.congr_fun (LinearMap.congr_fun
      (congrArg Subtype.val (LinearMap.mem_ker.mp hh)) a) m
    exact sub_eq_zero.mp this
  · intro hh
    refine LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.ext fun a => LinearMap.ext fun m => ?_))
    exact sub_eq_zero.mpr (hh a m)

theorem kap_inner (h : M →ₗ[k] N) :
    kap (inner k R M N h) = (ext0 R h).comp (LinearMap.ker (mu k R M)).subtype := by
  have key : ∀ x : R ⊗[k] M,
      TensorProduct.lift (inner k R M N h).1 x = ext0 R h x - h (mu k R M x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r m => rw [TensorProduct.lift.tmul, inner_apply]; simp [mu]
    | add x y hx hy => simp only [map_add, hx, hy]; abel
  ext x
  change TensorProduct.lift (inner k R M N h).1 x.1 = ext0 R h x.1
  rw [key, LinearMap.mem_ker.mp x.2, map_zero, sub_zero]

/-- A derivation whose map extends to `R ⊗ M` is inner. -/
theorem inner_of_extends (δ : Der (rp (R := R) k M) (rp k N)) (g : R ⊗[k] M →ₗ[R] N)
    (hg : kap δ = g.comp (LinearMap.ker (mu k R M)).subtype) :
    ∃ h, inner k R M N h = δ := by
  have hgk : ∀ (r : k) x, g (r • x) = r • g x := fun r x => by
    rw [← algebraMap_smul R r x, map_smul, algebraMap_smul]
  refine ⟨{ toFun := fun m => g (1 ⊗ₜ m), map_add' := by simp [tmul_add],
            map_smul' := fun r m => by rw [tmul_smul, hgk]; rfl }, ?_⟩
  ext a m
  rw [inner_apply]
  have hmem : a ⊗ₜ[k] m - 1 ⊗ₜ[k] (a • m) ∈ LinearMap.ker (mu k R M) := by simp [mu]
  have h1 := LinearMap.congr_fun hg ⟨_, hmem⟩
  have h2 : kap δ ⟨_, hmem⟩ = δ.1 a m - δ.1 1 (a • m) := by
    change TensorProduct.lift δ.1 (a ⊗ₜ[k] m - 1 ⊗ₜ[k] (a • m)) = _
    rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  rw [h2, Der.map_one δ.2] at h1
  change a • g (1 ⊗ₜ m) - g (1 ⊗ₜ (a • m)) = δ.1 a m
  rw [← map_smul, ← map_sub, smul_tmul', smul_eq_mul, mul_one]
  simpa using h1.symm

end GQ65
