import GQ65.Idem
import GQ65.ExtLink
import GQ65.Lemma2

/-! Degeneration as restriction of scalars, and the comparison of simple modules and arrows. -/

universe v u

namespace GQ65
open CategoryTheory Abelian
open scoped ModuleCat

variable {k : Type v} [Field k]

/-! ### Restriction of scalars -/

section Res
variable {R R' : Type u} [Ring R] [Algebra k R] [Ring R'] [Algebra k R']

/-- `M` with `R'` acting through `f`. -/
@[nolint unusedArguments]
def Res (_ : R' →ₐ[k] R) (M : Type u) : Type u := M

variable (f : R' →ₐ[k] R) (M : Type u) [AddCommGroup M] [Module R M]

instance : AddCommGroup (Res f M) := inferInstanceAs (AddCommGroup M)
instance [Module k M] : Module k (Res f M) := inferInstanceAs (Module k M)
instance [Module k M] [FiniteDimensional k M] : FiniteDimensional k (Res f M) :=
  inferInstanceAs (FiniteDimensional k M)
instance : Module R' (Res f M) := Module.compHom M f.toRingHom

variable {M} in
/-- The identity, seen as a map from `Res f M` to `M`. -/
def unres (m : Res f M) : M := m

theorem res_smul (a : R') (m : Res f M) : unres f (a • m) = f a • unres f m := rfl

instance [Module k M] [IsScalarTower k R M] : IsScalarTower k R' (Res f M) where
  smul_assoc r a m := by
    change f (r • a) • unres f m = r • (f a • unres f m)
    rw [map_smul, smul_assoc]

theorem rp_res [Module k M] [IsScalarTower k R M] :
    rp (R := R') k (Res f M) = (rp (R := R) k M).comp f := rfl

/-- Restriction of an isomorphism. -/
def resEquiv {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : Res f M ≃ₗ[R'] Res f N :=
  { e.toAddEquiv with map_smul' := fun a m => e.map_smul (f a) m }

theorem simple_of_res (h : IsSimpleModule R' (Res f M)) : IsSimpleModule R M := by
  have : Nontrivial M := IsSimpleModule.nontrivial R' (Res f M)
  refine { toIsSimpleOrder := { eq_bot_or_eq_top := fun N => ?_ } }
  let N' : Submodule R' (Res f M) :=
    { N.toAddSubmonoid with smul_mem' := fun a m hm => N.smul_mem (f a) hm }
  rcases eq_bot_or_eq_top N' with h | h
  · left; ext x; exact SetLike.ext_iff.mp h x
  · right; ext x; exact SetLike.ext_iff.mp h x

end Res

/-! ### The truncation -/

section Trunc
variable {A : Type u} [Ring A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- The quotient map. -/
noncomputable abbrev pr : A →ₐ[k] Trunc 𝒜 := Ideal.Quotient.mkₐ k _

theorem pr_surj : Function.Surjective (pr 𝒜) := Ideal.Quotient.mkₐ_surjective k _

theorem pr_eq_zero {a : A} : pr 𝒜 a = 0 ↔ a ∈ plus 𝒜 ^ 2 := Ideal.Quotient.eq_zero_iff_mem

theorem P0_sq {a : A} (h : a ∈ plus 𝒜 ^ 2) : P0 𝒜 a = 0 :=
  (mem_plus_iff 𝒜 a).mp (Ideal.pow_le_self two_ne_zero h)

theorem trunc_finite (hf : LocallyFinite 𝒜) (hs : Standard 𝒜) : FiniteDimensional k (Trunc 𝒜) := by
  have := hf 0
  have := hf 1
  let W : Submodule k (Trunc 𝒜) := (𝒜 0 ⊔ 𝒜 1).map (pr 𝒜).toLinearMap
  have h0 : ∀ a ∈ 𝒜 0, pr 𝒜 a ∈ W := fun a ha => ⟨a, Submodule.mem_sup_left ha, rfl⟩
  have h1 : ∀ a ∈ 𝒜 1, pr 𝒜 a ∈ W := fun a ha => ⟨a, Submodule.mem_sup_right ha, rfl⟩
  have hp : ∀ a ∈ 𝒜 1, a ∈ plus 𝒜 := fun a ha =>
    DirectSum.decompose_of_mem_ne 𝒜 ha (by decide)
  have hW : W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, rfl⟩ := pr_surj 𝒜 x
    have ha : a ∈ Algebra.adjoin k ((𝒜 0 : Set A) ∪ (𝒜 1 : Set A)) := by
      rw [show Algebra.adjoin k _ = ⊤ from hs]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim (h0 x) (h1 x)
    | algebraMap r => exact h0 _ (SetLike.algebraMap_mem_graded 𝒜 r)
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem (hx trivial) (hy trivial)
    | mul x y _ _ hx hy =>
      obtain ⟨x', hx', ex⟩ := hx trivial
      obtain ⟨y', hy', ey⟩ := hy trivial
      obtain ⟨a0, ha0, a1, ha1, rfl⟩ := Submodule.mem_sup.mp hx'
      obtain ⟨b0, hb0, b1, hb1, rfl⟩ := Submodule.mem_sup.mp hy'
      change pr 𝒜 _ = _ at ex ey
      rw [map_mul, ← ex, ← ey, ← map_mul]
      have e : (a0 + a1) * (b0 + b1) = a0 * b0 + (a0 * b1 + a1 * b0) + a1 * b1 := by noncomm_ring
      have e2 : pr 𝒜 (a1 * b1) = 0 := (pr_eq_zero 𝒜).mpr (by
        rw [ideal_sq]; exact Ideal.mul_mem_mul (hp _ ha1) (hp _ hb1))
      rw [e, map_add, e2, add_zero, map_add]
      refine W.add_mem (h0 _ ?_) (h1 _ ((𝒜 1).add_mem ?_ ?_))
      · exact SetLike.mul_mem_graded ha0 hb0
      · exact SetLike.mul_mem_graded ha0 hb1
      · exact SetLike.mul_mem_graded ha1 hb0
  have : FiniteDimensional k W := inferInstanceAs (FiniteDimensional k (Submodule.map _ _))
  exact Module.finite_def.mpr (hW ▸ (Module.Finite.iff_fg.mp this))

variable {S : Type u} [AddCommGroup S] [Module (Trunc 𝒜) S] [IsSimpleModule (Trunc 𝒜) S]

/-- `A_+` acts as zero on the simple modules of `A / A_+²`. -/
theorem plus_smul {a : A} (ha : a ∈ plus 𝒜) (s : S) : pr 𝒜 a • s = 0 := by
  let Z : Submodule (Trunc 𝒜) S :=
    { carrier := {s | ∀ a ∈ plus 𝒜, pr 𝒜 a • s = 0}
      zero_mem' := fun a _ => smul_zero _
      add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
      smul_mem' := fun c x hx a ha => by
        obtain ⟨c, rfl⟩ := pr_surj 𝒜 c
        rw [smul_smul, ← map_mul]
        exact hx _ (Ideal.mul_mem_right c _ ha) }
  have h : ∀ b ∈ plus 𝒜, ∀ s : S, pr 𝒜 b • s ∈ Z := fun b hb s a ha => by
    rw [smul_smul, ← map_mul, (pr_eq_zero 𝒜).mpr, zero_smul]
    rw [ideal_sq]; exact Ideal.mul_mem_mul ha hb
  rcases eq_bot_or_eq_top Z with hZ | hZ
  · have := h a ha s
    rw [hZ] at this
    exact (Submodule.mem_bot _).mp this
  · have : s ∈ Z := by rw [hZ]; trivial
    exact this a ha

theorem P0_smul (a : A) (s : S) : pr 𝒜 (P0 𝒜 a) • s = pr 𝒜 a • s := by
  have : a - P0 𝒜 a ∈ plus 𝒜 := by rw [mem_plus_iff, map_sub, P0_P0, sub_self]
  have := plus_smul 𝒜 this s
  rw [map_sub, sub_smul, sub_eq_zero] at this
  exact this.symm

/-- The section `A / A_+² → A_0 ⊆ A`. -/
noncomputable def sect : Trunc 𝒜 →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (P0 𝒜) fun _ h => P0_sq 𝒜 h

theorem sect_pr (a : A) : sect 𝒜 (pr 𝒜 a) = P0 𝒜 a := rfl

end Trunc

/-! ### Two gradings -/

section Two
variable {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (ℬ : ℕ → Submodule k B) [GradedAlgebra ℬ]
  (φ : A ≃ₐ[k] B)

/-- `B/B_+² → B_0 ⊆ B ≅ A → A/A_+²`. Restriction along it is the `B`-degeneration. -/
noncomputable def dg : Trunc ℬ →ₐ[k] Trunc 𝒜 :=
  ((pr 𝒜).comp φ.symm.toAlgHom).comp (sect ℬ)

theorem dg_pr (b : B) : dg 𝒜 ℬ φ (pr ℬ b) = pr 𝒜 (φ.symm (P0 ℬ b)) := rfl

variable {S T : Type u} [AddCommGroup S] [Module k S] [Module (Trunc 𝒜) S]
  [IsScalarTower k (Trunc 𝒜) S] [IsSimpleModule (Trunc 𝒜) S]
  [AddCommGroup T] [Module k T] [Module (Trunc 𝒜) T]
  [IsScalarTower k (Trunc 𝒜) T] [IsSimpleModule (Trunc 𝒜) T]

variable (S) in
theorem simple_finite [FiniteDimensional k (Trunc 𝒜)] : FiniteDimensional k S :=
  Module.Finite.trans (Trunc 𝒜) S

variable (S) in
/-- Step 3: degenerating along one grading and then along the other gives the simple module back. -/
theorem res_res [FiniteDimensional k (Trunc 𝒜)] :
    Nonempty (Res (dg ℬ 𝒜 φ.symm) (Res (dg 𝒜 ℬ φ) S) ≃ₗ[Trunc 𝒜] S) := by
  have : IsArtinianRing (Trunc 𝒜) := isArtinian_of_tower k inferInstance
  have := simple_finite 𝒜 (k := k) S
  have : Nontrivial S := IsSimpleModule.nontrivial (Trunc 𝒜) S
  have : Nontrivial (Res (dg ℬ 𝒜 φ.symm) (Res (dg 𝒜 ℬ φ) S)) := inferInstanceAs (Nontrivial S)
  obtain ⟨f, hf, h1, h0⟩ := exists_idem.{u} (R := Trunc 𝒜) S
  refine iso_of_idem (k := k) (R := Trunc 𝒜) (V := S)
    (M := Res (dg ℬ 𝒜 φ.symm) (Res (dg 𝒜 ℬ φ) S)) rfl h0 fun m => ?_
  obtain ⟨a, rfl⟩ := pr_surj 𝒜 f
  let ρ : B →ₐ[k] Module.End k S := (rp (R := Trunc 𝒜) k S).comp ((pr 𝒜).comp φ.symm.toAlgHom)
  have he : IsIdempotentElem (φ (P0 𝒜 a)) := (hf.map (sect 𝒜)).map φ
  have h2 : ρ (φ (P0 𝒜 a)) = 1 := by
    ext s
    change pr 𝒜 (φ.symm (φ (P0 𝒜 a))) • s = s
    rw [AlgEquiv.symm_apply_apply, P0_smul, h1]
  exact LinearMap.congr_fun (idem_degenerate ℬ ρ he h2) m

variable (S) in
theorem res_simple [FiniteDimensional k (Trunc 𝒜)] :
    IsSimpleModule (Trunc ℬ) (Res (dg 𝒜 ℬ φ) S) := by
  obtain ⟨e⟩ := res_res 𝒜 ℬ φ S
  exact simple_of_res (dg ℬ 𝒜 φ.symm) _ (IsSimpleModule.congr e)

variable (S T) in
/-- Step 4: arrows can only increase under degeneration. -/
theorem finrank_ext_le [FiniteDimensional k (Trunc 𝒜)] [FiniteDimensional k (Trunc ℬ)]
    (hs : Standard ℬ) :
    Module.finrank k (Ext (ModuleCat.of (Trunc 𝒜) S) (ModuleCat.of (Trunc 𝒜) T) 1) ≤
    Module.finrank k (Ext (ModuleCat.of (Trunc ℬ) (Res (dg 𝒜 ℬ φ) S))
      (ModuleCat.of (Trunc ℬ) (Res (dg 𝒜 ℬ φ) T)) 1) := by
  have := simple_finite 𝒜 (k := k) S
  have := simple_finite 𝒜 (k := k) T
  have e1 := finrank_ext k (Trunc 𝒜) S T
  have e2 := finrank_ext k (Trunc ℬ) (Res (dg 𝒜 ℬ φ) S) (Res (dg 𝒜 ℬ φ) T)
  have hE : Module.finrank k (Res (dg 𝒜 ℬ φ) S →ₗ[k] Res (dg 𝒜 ℬ φ) T) =
      Module.finrank k (S →ₗ[k] T) := rfl
  have hI : Module.finrank k (Intw (rp (R := Trunc 𝒜) k S) (rp k T)) ≤
      Module.finrank k (Intw (rp (R := Trunc ℬ) k (Res (dg 𝒜 ℬ φ) S)) (rp k (Res (dg 𝒜 ℬ φ) T))) :=
    Submodule.finrank_mono (s := Intw (rp (R := Trunc 𝒜) k S) (rp k T))
      (t := (Intw (rp (R := Trunc ℬ) k (Res (dg 𝒜 ℬ φ) S)) (rp k (Res (dg 𝒜 ℬ φ) T)) :
        Submodule k (S →ₗ[k] T))) fun h hh a v => hh (dg 𝒜 ℬ φ a) v
  -- derivations
  let ρ := (rp (R := Trunc 𝒜) k S).comp (pr 𝒜)
  let σ := (rp (R := Trunc 𝒜) k T).comp (pr 𝒜)
  obtain ⟨i1⟩ := der_comp_equiv (pr 𝒜) (pr_surj 𝒜) (rp k S) (rp k T) fun δ hδ c hc =>
    der_kills_sq (plus 𝒜) (fun a ha => LinearMap.ext fun s => plus_smul 𝒜 ha s)
      (fun a ha => LinearMap.ext fun s => plus_smul 𝒜 ha s) hδ ((pr_eq_zero 𝒜).mp hc)
  obtain ⟨i2⟩ := der_comp_equiv φ.symm.toAlgHom φ.symm.surjective ρ σ fun δ _ c hc => by
    rw [show c = 0 from φ.symm.injective (hc.trans (map_zero _).symm), map_zero]
  obtain ⟨i3⟩ := der_comp_equiv (pr ℬ) (pr_surj ℬ) (rp k (Res (dg 𝒜 ℬ φ) S))
    (rp k (Res (dg 𝒜 ℬ φ) T)) fun δ hδ c hc =>
    der_kills_sq (plus ℬ)
      (fun a ha => LinearMap.ext fun s => by
        change dg 𝒜 ℬ φ (pr ℬ a) • unres (dg 𝒜 ℬ φ) s = 0
        rw [dg_pr, (mem_plus_iff ℬ a).mp ha, map_zero, map_zero, zero_smul])
      (fun a ha => LinearMap.ext fun s => by
        change dg 𝒜 ℬ φ (pr ℬ a) • unres (dg 𝒜 ℬ φ) s = 0
        rw [dg_pr, (mem_plus_iff ℬ a).mp ha, map_zero, map_zero, zero_smul])
      hδ ((pr_eq_zero ℬ).mp hc)
  let ρ' := ρ.comp φ.symm.toAlgHom
  let σ' := σ.comp φ.symm.toAlgHom
  have i3' : Der (rp (R := Trunc ℬ) k (Res (dg 𝒜 ℬ φ) S)) (rp k (Res (dg 𝒜 ℬ φ) T)) ≃ₗ[k]
      Der (ρ'.comp (P0 ℬ)) (σ'.comp (P0 ℬ)) := i3
  have f1 : FiniteDimensional k (Der ρ' σ') := Module.Finite.equiv (i1.trans i2)
  have f2 : FiniteDimensional k (Der (ρ'.comp (P0 ℬ)) (σ'.comp (P0 ℬ))) := Module.Finite.equiv i3'
  have hD := finrank_der_le (ρ := ρ') (σ := σ') ℬ hs
  rw [← (i1.trans i2).finrank_eq, ← i3'.finrank_eq] at hD
  omega

end Two
end GQ65
