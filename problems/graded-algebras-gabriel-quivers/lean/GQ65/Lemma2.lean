import GQ65.Der

/-! Lemma 2: the space of derivations can only grow under degeneration. The proof differs from the
paper: with generation in degrees `0` and `1` there is an explicit argument, without limits. -/

namespace GQ65

section
variable {k : Type*} [Field k] {C : Type*} [Ring C] [Algebra k C]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : C →ₐ[k] Module.End k V} {σ : C →ₐ[k] Module.End k W}

/-! ### Lemma 2 -/

variable (𝒞 : ℕ → Submodule k C) [GradedAlgebra 𝒞]

theorem proj_one_mul (a b : C) : GradedAlgebra.proj 𝒞 1 (a * b) =
    P0 𝒞 a * GradedAlgebra.proj 𝒞 1 b + GradedAlgebra.proj 𝒞 1 a * P0 𝒞 b := by
  rw [← theta_coeff, _root_.map_mul, Polynomial.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, theta_coeff, P0_apply]

theorem der_eq_zero (hs : Standard 𝒞) {δ : C →ₗ[k] V →ₗ[k] W} (h : δ ∈ Der ρ σ)
    (h0 : ∀ a ∈ 𝒞 0, δ a = 0) (h1 : ∀ a ∈ 𝒞 1, δ a = 0) : δ = 0 := by
  ext c v
  have hc : c ∈ Algebra.adjoin k ((𝒞 0 : Set C) ∪ (𝒞 1 : Set C)) := by
    rw [show Algebra.adjoin k _ = ⊤ from hs]; trivial
  have : δ c = 0 := by
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim (h0 x) (h1 x)
    | algebraMap r => exact h0 _ (SetLike.algebraMap_mem_graded 𝒞 r)
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => ext v; rw [Der.map_mul h, hx, hy]; simp
  rw [this]; rfl

theorem rank_aux {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [FiniteDimensional k X] [FiniteDimensional k Y] (Q : X →ₗ[k] Y) (J : LinearMap.ker Q →ₗ[k] Y)
    (hJ : ∀ x, J x = 0 → x = 0) (hd : ∀ x y, J y = Q x → Q x = 0) :
    Module.finrank k X ≤ Module.finrank k Y := by
  have hJ' : Function.Injective J := (injective_iff_map_eq_zero J).mpr hJ
  have hd' : Disjoint (LinearMap.range Q) (LinearMap.range J) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hd x y hy
  have h3 := Submodule.finrank_add_finrank_le_of_disjoint hd'
  rwa [LinearMap.finrank_range_of_inj hJ', LinearMap.finrank_range_add_finrank_ker Q] at h3

theorem rank_aux' {F : Type*} [AddCommGroup F] [Module k F] (D D0 : Submodule k F)
    [FiniteDimensional k D] [FiniteDimensional k D0] (Q J : F →ₗ[k] F)
    (hQ : ∀ x ∈ D, Q x ∈ D0) (hJ : ∀ x ∈ D, Q x = 0 → J x ∈ D0)
    (h0 : ∀ x ∈ D, Q x = 0 → J x = 0 → x = 0)
    (hd : ∀ x ∈ D, ∀ y ∈ D, Q y = 0 → J y = Q x → Q x = 0) :
    Module.finrank k D ≤ Module.finrank k D0 := by
  have hk : ∀ y : LinearMap.ker (Q.restrict hQ), Q y.1.1 = 0 := fun y =>
    congrArg Subtype.val (LinearMap.mem_ker.mp y.2)
  refine rank_aux (Q.restrict hQ)
    ((J.comp (D.subtype.comp (LinearMap.ker (Q.restrict hQ)).subtype)).codRestrict D0
      fun y => hJ _ y.1.2 (hk y)) (fun y hy => ?_) fun x y h => ?_
  · exact Subtype.ext (Subtype.ext (h0 _ y.1.2 (hk y) (congrArg Subtype.val hy)))
  · exact Subtype.ext (hd _ x.2 _ y.1.2 (hk y) (congrArg Subtype.val h))

theorem derQ_mem {δ : C →ₗ[k] V →ₗ[k] W} (h : δ ∈ Der ρ σ) :
    δ.comp (P0 𝒞).toLinearMap ∈ Der (ρ.comp (P0 𝒞)) (σ.comp (P0 𝒞)) :=
  fun a b v => by simpa using h (P0 𝒞 a) (P0 𝒞 b) v

theorem derJ_mem {δ : C →ₗ[k] V →ₗ[k] W} (h : δ ∈ Der ρ σ) (h0 : ∀ a, δ (P0 𝒞 a) = 0) :
    δ.comp (GradedAlgebra.proj 𝒞 1) ∈ Der (ρ.comp (P0 𝒞)) (σ.comp (P0 𝒞)) := by
  intro a b v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, proj_one_mul, map_add,
    LinearMap.add_apply, Der.map_mul h, Der.map_mul h, h0, h0]
  simp

/-- Lemma 2 for derivations. -/
theorem finrank_der_le (hs : Standard 𝒞)
    [FiniteDimensional k (Der (ρ.comp (P0 𝒞)) (σ.comp (P0 𝒞)))]
    [FiniteDimensional k (Der ρ σ)] :
    Module.finrank k (Der ρ σ) ≤
      Module.finrank k (Der (ρ.comp (P0 𝒞)) (σ.comp (P0 𝒞))) := by
  refine rank_aux' (Der ρ σ) (Der (ρ.comp (P0 𝒞)) (σ.comp (P0 𝒞)))
    (LinearMap.lcomp k (V →ₗ[k] W) (P0 𝒞).toLinearMap)
    (LinearMap.lcomp k (V →ₗ[k] W) (GradedAlgebra.proj 𝒞 1))
    (fun δ h => derQ_mem 𝒞 h) (fun δ h h0 => derJ_mem 𝒞 h (LinearMap.congr_fun h0))
    (fun δ h h0 h1 => der_eq_zero 𝒞 hs h (fun a ha => ?_) fun a ha => ?_)
    (fun δ hδ ε hε h0 h => LinearMap.ext fun a => ?_)
  · have := LinearMap.congr_fun h0 a
    change δ (P0 𝒞 a) = 0 at this
    rwa [show P0 𝒞 a = a from DirectSum.decompose_of_mem_same 𝒞 ha] at this
  · have := LinearMap.congr_fun h1 a
    change δ (GradedAlgebra.proj 𝒞 1 a) = 0 at this
    rwa [show GradedAlgebra.proj 𝒞 1 a = a from DirectSum.decompose_of_mem_same 𝒞 ha] at this
  · have h2 := LinearMap.congr_fun h (P0 𝒞 a)
    change ε (GradedAlgebra.proj 𝒞 1 (P0 𝒞 a)) = δ (P0 𝒞 (P0 𝒞 a)) at h2
    rw [P0_P0, show GradedAlgebra.proj 𝒞 1 (P0 𝒞 a) = 0 from
      DirectSum.decompose_of_mem_ne 𝒞 (P0_mem 𝒞 a) (by decide), map_zero] at h2
    exact h2.symm

omit [GradedAlgebra 𝒞] in
theorem intw_le_comp (θ : C →ₐ[k] C) : Intw ρ σ ≤ Intw (ρ.comp θ) (σ.comp θ) :=
  fun _ h a v => h (θ a) v

end
end GQ65
