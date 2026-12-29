import TRACE216.ExtLem

/-! The dual `Om D R = Hom_D(R, D)` of a `D`-algebra `R`, as an `R`-module. -/

open CategoryTheory Abelian

namespace TRACE216

/-- `Hom_D(R, D)` -/
def Om (D R : Type) [CommRing D] [CommRing R] [Algebra D R] : Type := R →ₗ[D] D

section
variable {D R : Type} [CommRing D] [CommRing R] [Algebra D R]

noncomputable instance : AddCommGroup (Om D R) := inferInstanceAs (AddCommGroup (R →ₗ[D] D))
instance : FunLike (Om D R) R D := inferInstanceAs (FunLike (R →ₗ[D] D) R D)
instance : LinearMapClass (Om D R) D R D :=
  inferInstanceAs (LinearMapClass (R →ₗ[D] D) D R D)

@[ext] lemma Om.ext {a b : Om D R} (h : ∀ r, a r = b r) : a = b := LinearMap.ext h
@[simp] lemma Om.add_apply (a b : Om D R) (r : R) : (a + b) r = a r + b r := rfl
@[simp] lemma Om.sub_apply (a b : Om D R) (r : R) : (a - b) r = a r - b r := rfl
@[simp] lemma Om.zero_apply (r : R) : (0 : Om D R) r = 0 := rfl

noncomputable instance : SMul R (Om D R) :=
  ⟨fun r a => LinearMap.comp (show R →ₗ[D] D from a) (LinearMap.mulLeft D r)⟩
@[simp] lemma Om.smul_apply (a : Om D R) (r s : R) : (r • a) s = a (r * s) := rfl

noncomputable instance : Module R (Om D R) where
  one_smul a := by ext; simp
  mul_smul r s a := by ext x; simp only [Om.smul_apply]; congr 1; ring
  smul_zero r := by ext; simp
  smul_add r a b := by ext; simp
  add_smul r s a := by ext x; simp [add_mul]
  zero_smul a := by ext; simp

variable {M : Type} [AddCommGroup M] [Module R M] [Module D M] [IsScalarTower D R M]

/-- `D`-functionals give `R`-maps to `Om` -/
noncomputable def toOm (f : M →ₗ[D] D) : M →ₗ[R] Om D R where
  toFun m := (show R →ₗ[D] D from
    { toFun := fun r => f (r • m)
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp })
  map_add' a b := Om.ext fun r => show f (r • (a + b)) = f (r • a) + f (r • b) by simp
  map_smul' s a := Om.ext fun r => show f (r • (s • a)) = f ((s * r) • a) by
    rw [smul_smul, mul_comm]

@[simp] lemma toOm_apply (f : M →ₗ[D] D) (m : M) (r : R) : toOm (R := R) f m r = f (r • m) := rfl

/-- `R`-maps to `Om` give `D`-functionals -/
def ofOm (g : M →ₗ[R] Om D R) : M →ₗ[D] D where
  toFun m := g m 1
  map_add' a b := by simp
  map_smul' d a := by
    rw [← algebraMap_smul R d a, map_smul, Om.smul_apply, ← Algebra.smul_def, map_smul]; rfl

@[simp] lemma ofOm_apply (g : M →ₗ[R] Om D R) (m : M) : ofOm g m = g m 1 := rfl

lemma om_apply (g : M →ₗ[R] Om D R) (m : M) (r : R) : g m r = ofOm g (r • m) := by simp

lemma om_ext {g h : M →ₗ[R] Om D R} (H : ofOm g = ofOm h) : g = h := by
  ext m r; rw [om_apply, om_apply, H]

variable {K F N : Type} [AddCommGroup K] [Module R K] [Module D K] [IsScalarTower D R K]
  [AddCommGroup F] [Module R F] [Module D F] [IsScalarTower D R F]
  [AddCommGroup N] [Module R N] [Module D N] [IsScalarTower D R N]

/-- functionals extend when the quotient is `D`-projective -/
lemma extend [Module.Projective D N] {i : K →ₗ[R] F} {q : F →ₗ[R] N}
    (hi : Function.Injective i) (hex : Function.Exact i q) (hq : Function.Surjective q)
    (g : K →ₗ[R] Om D R) : ∃ H : F →ₗ[R] Om D R, H ∘ₗ i = g := by
  have hex' : Function.Exact (i.restrictScalars D) (q.restrictScalars D) := hex
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (q.restrictScalars D) LinearMap.id hq
  obtain ⟨-, l, hl⟩ := ((hex'.split_tfae').out 1 2 rfl rfl).mp ⟨hi, s, hs⟩
  refine ⟨toOm (ofOm g ∘ₗ l), om_ext (LinearMap.ext fun k => ?_)⟩
  have : l (i k) = k := LinearMap.congr_fun hl k
  simp [this]

end

section
variable {D R : Type} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D] [CommRing R] [Algebra D R]
  [Module.Finite D R] [Module.IsTorsionFree D R]

/-- `Ext^j(N, ω) = 0` for `j ≥ 1` and `N` finite and torsion-free over `D` -/
lemma ext_om_zero (j : ℕ) : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module D N]
    [IsScalarTower D R N] [Module.Finite R N] [Module.IsTorsionFree D N],
    Subsingleton (ExtM R N (Om D R) (j + 1)) := by
  have hN : IsNoetherianRing R := IsNoetherianRing.of_finite D R
  induction j with
  | zero =>
    intro N _ _ _ _ _ _
    obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' R N
    have : Module.Finite D N := Module.Finite.trans R N
    rw [sub_of_one]
    refine kill_one (LinearMap.ker q).injective_subtype (LinearMap.exact_subtype_ker_map q) hq 1
      fun g => ?_
    rw [one_smul]
    exact extend (LinearMap.ker q).injective_subtype (LinearMap.exact_subtype_ker_map q) hq g
  | succ j ih =>
    intro N _ _ _ _ _ _
    obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' R N
    rw [sub_of_one]
    refine kill_succ (LinearMap.ker q).injective_subtype (LinearMap.exact_subtype_ker_map q) hq 1
      _ (sub_of_one.1 ?_)
    exact ih (LinearMap.ker q)

/-- a nonzero multiple of any functional on a submodule extends, uniformly -/
lemma extend_mult {F : Type} [AddCommGroup F] [Module D F] [Module.Finite D F] [Module.Free D F]
    (N : Submodule D F) : ∃ a : D, a ≠ 0 ∧ ∀ f : N →ₗ[D] D, ∃ P : F →ₗ[D] D,
      ∀ n : N, P n = a * f n := by
  classical
  obtain ⟨n, B⟩ := N.smithNormalForm (Module.Free.chooseBasis D F)
  have h0 : ∀ i, B.a i ≠ 0 := fun i h => by
    have := B.snf i
    rw [h, zero_smul] at this
    exact B.bN.ne_zero i (Subtype.ext this)
  refine ⟨∏ i, B.a i, Finset.prod_ne_zero_iff.2 fun i _ => h0 i, fun f => ?_⟩
  refine ⟨∑ i, ((∏ j ∈ Finset.univ.erase i, B.a j) * f (B.bN i)) • B.bM.coord (B.f i), ?_⟩
  suffices h : (∑ i, ((∏ j ∈ Finset.univ.erase i, B.a j) * f (B.bN i)) • B.bM.coord (B.f i))
      ∘ₗ N.subtype = (∏ i, B.a i) • f from fun n => LinearMap.congr_fun h n
  refine B.bN.ext fun k => ?_
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, B.snf k, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · rw [Finsupp.single_eq_same, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]; ring
  · intro b _ hb
    rw [Finsupp.single_eq_of_ne (fun h => hb (B.f.injective h))]; simp
  · simp

end
end TRACE216
