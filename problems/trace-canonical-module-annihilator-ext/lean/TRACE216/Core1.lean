import TRACE216.Dual

/-! The general argument behind part 1. -/

open CategoryTheory Abelian

namespace TRACE216

lemma lift_pt {R F A B : Type*} [CommRing R] [AddCommGroup F] [Module R F] [Module.Projective R F]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (f : F →ₗ[R] B) (g : A →ₗ[R] B)
    (h : ∀ x, ∃ a, g a = f x) : ∃ l : F →ₗ[R] A, ∀ x, g (l x) = f x := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g.rangeRestrict
    (f.codRestrict (LinearMap.range g) h) g.surjective_rangeRestrict
  exact ⟨l, fun x => congrArg Subtype.val (LinearMap.congr_fun hl x)⟩

section
variable {D R : Type} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D] [CommRing R] [Algebra D R]
  [Module.Finite D R] [Module.IsTorsionFree D R]

lemma core {b c n m : ℕ} (x : R) (i : R →ₗ[R] (Fin b → Om D R))
    (j : (Fin b → Om D R) →ₗ[R] (Fin c → Om D R)) (hi : Function.Injective i)
    (hex : Function.Exact i j) (hx : ∀ w, ∃ v, j v = x • w)
    (N : Submodule R (Fin n → R)) (q : (Fin m → R) →ₗ[R] N) (hq : Function.Surjective q) :
    ∃ a : D, a ≠ 0 ∧ ∀ g : LinearMap.ker q →ₗ[R] R, ∃ H : (Fin m → R) →ₗ[R] R,
      H ∘ₗ (LinearMap.ker q).subtype = (algebraMap D R a * x) • g := by
  have : Module.Finite D N :=
    inferInstanceAs (Module.Finite D (N.restrictScalars D))
  obtain ⟨a, ha, hN⟩ := extend_mult (N.restrictScalars D)
  refine ⟨a, ha, fun g => ?_⟩
  have hG : ∀ k, ∃ G : (Fin m → R) →ₗ[R] Om D R,
      G ∘ₗ (LinearMap.ker q).subtype = LinearMap.proj k ∘ₗ i ∘ₗ g := fun k =>
    extend (LinearMap.ker q).injective_subtype (LinearMap.exact_subtype_ker_map q) hq _
  choose G' hG' using hG
  let G : (Fin m → R) →ₗ[R] (Fin b → Om D R) := LinearMap.pi G'
  have hGk : ∀ k : LinearMap.ker q, G k = i (g k) := fun k => funext fun s =>
    LinearMap.congr_fun (hG' s) k
  have hker : LinearMap.ker q ≤ LinearMap.ker (j ∘ₗ G) := fun k hk => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hGk ⟨k, hk⟩]
    exact (hex _).2 ⟨_, rfl⟩
  let gh : N →ₗ[R] (Fin c → Om D R) :=
    (LinearMap.ker q).liftQ _ hker ∘ₗ (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  have hgh : ∀ f, gh (q f) = j (G f) := fun f => by
    have : (q.quotKerEquivOfSurjective hq).symm (q f) = Submodule.Quotient.mk f := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [gh, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    rfl
  have hP : ∀ k, ∃ P : (Fin n → R) →ₗ[D] D, ∀ y : N, P y = a * gh y k 1 := fun k => by
    let pk : (Fin c → Om D R) →ₗ[R] Om D R := LinearMap.proj k
    obtain ⟨P, hP⟩ := hN (ofOm (M := N) (pk ∘ₗ gh) : N →ₗ[D] D)
    exact ⟨P, fun y => hP y⟩
  choose P' hP' using hP
  let P : (Fin n → R) →ₗ[R] (Fin c → Om D R) := LinearMap.pi fun k => toOm (P' k)
  have hPy : ∀ y : N, P y = algebraMap D R a • gh y := fun y => funext fun k => Om.ext fun r => by
    have h1 := hP' k (r • y)
    have h2 : (algebraMap D R a • gh y k) r = a * gh y k r := by
      rw [Om.smul_apply, ← Algebra.smul_def, map_smul]; rfl
    change P' k (r • (y : Fin n → R)) = (algebraMap D R a • gh y k) r
    rw [h2]
    refine h1.trans ?_
    rw [map_smul, Pi.smul_apply, Om.smul_apply, mul_one]
  obtain ⟨Q, hQ⟩ := lift_pt (x • P) j (fun y => hx (P y))
  obtain ⟨H, hH⟩ := lift_pt ((algebraMap D R a * x) • G - Q ∘ₗ N.subtype ∘ₗ q) i (fun f => by
    refine (hex _).1 ?_
    rw [LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_smul]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [hQ, LinearMap.smul_apply, hPy, hgh, smul_smul, mul_comm x, sub_self])
  refine ⟨H, LinearMap.ext fun k => hi ?_⟩
  have hk : q (k : Fin m → R) = 0 := k.2
  rw [LinearMap.comp_apply, Submodule.subtype_apply, hH, LinearMap.sub_apply]
  simp only [LinearMap.comp_apply, hk, map_zero, sub_zero, LinearMap.smul_apply]
  rw [hGk, map_smul]

/-- some `a x`, `a ≠ 0` in `D`, kills `Ext^2(M, R)` -/
theorem kill_two {b c : ℕ} (x : R) (i : R →ₗ[R] (Fin b → Om D R))
    (j : (Fin b → Om D R) →ₗ[R] (Fin c → Om D R)) (hi : Function.Injective i)
    (hex : Function.Exact i j) (hx : ∀ w, ∃ v, j v = x • w)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ a : D, a ≠ 0 ∧ algebraMap D R a * x ∈ annExt R M R 2 := by
  have hNo : IsNoetherianRing R := IsNoetherianRing.of_finite D R
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' R (LinearMap.ker p)
  obtain ⟨a, ha, h⟩ := core x i j hi hex hx _ q hq
  exact ⟨a, ha, kill_succ (LinearMap.ker p).injective_subtype (LinearMap.exact_subtype_ker_map p)
    hp _ 1 (kill_one (LinearMap.ker q).injective_subtype (LinearMap.exact_subtype_ker_map q) hq _ h)⟩

end
end TRACE216
