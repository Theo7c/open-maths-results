import BERG21.LinCpt

/-! Lemma 1: a separately continuous bilinear form on `k^I × k^I'` is a finite sum. -/

open Module Topology

namespace BERG21

variable {k : Type*} [Field k] [TopologicalSpace k] [DiscreteTopology k]

theorem lemma1 {I I' : Type*} [DecidableEq I] [DecidableEq I']
    (f : (I → k) →ₗ[k] (I' → k) →ₗ[k] k) (h1 : ∀ a, Continuous fun b => f a b)
    (h2 : ∀ b, Continuous fun a => f a b) :
    ∃ (F : Finset I) (F' : Finset I'), ∀ a b,
      f a b = ∑ i' ∈ F', ∑ i ∈ F, f (Pi.single i 1) (Pi.single i' 1) * a i * b i' := by
  choose G hG using fun a => functional_finite (f a) (h1 a)
  choose H hH using fun i' : I' => functional_finite (f.flip (Pi.single i' 1)) (h2 _)
  simp only [LinearMap.flip_apply] at hH
  let v : I' → (I →₀ k) := fun i' => ∑ i ∈ H i', Finsupp.single i (f (Pi.single i 1) (Pi.single i' 1))
  have hv : ∀ (a : I → k) i', Finsupp.linearCombination k a (v i') = f a (Pi.single i' 1) := by
    intro a i'
    rw [hH i' _ subset_rfl a]
    simp [v, mul_comm]
  have hfin : {i' | v i' ≠ 0}.Finite := by
    refine finite_ne_zero (k := k) v fun L => ?_
    have hL : L = Finsupp.linearCombination k fun i => L (Finsupp.single i 1) := by
      ext i; simp
    rw [hL]
    refine (G fun i => L (Finsupp.single i 1)).finite_toSet.subset fun i' hi' => ?_
    by_contra hcon
    apply hi'
    rw [hv, hG _ _ subset_rfl]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Pi.single_eq_of_ne (by rintro rfl; exact hcon hj), zero_mul]
  let F' := hfin.toFinset
  refine ⟨F'.biUnion H, F', fun a b => ?_⟩
  rw [hG a (G a ∪ F') Finset.subset_union_left b,
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := G a) (s₂ := F'))]
  · refine Finset.sum_congr rfl fun i' hi' => ?_
    rw [hH i' (F'.biUnion H) (Finset.subset_biUnion_of_mem H hi') a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i' _ hi'
    have : v i' = 0 := by simpa [F'] using hi'
    rw [← hv, this, map_zero, mul_zero]

theorem jointlyCont_pi {I I' J : Type*} (f : (I → k) →ₗ[k] (I' → k) →ₗ[k] (J → k))
    (h : SeparatelyCont f) : JointlyCont f := by
  classical
  refine continuous_pi fun j => ?_
  obtain ⟨F, F', hF⟩ := lemma1 (f.compr₂ (LinearMap.proj j))
    (fun a => (continuous_apply j).comp (h.1 a)) (fun b => (continuous_apply j).comp (h.2 b))
  simp only [LinearMap.compr₂_apply, LinearMap.proj_apply] at hF
  have h3 : (fun p : (I → k) × (I' → k) => f p.1 p.2 j) = fun p => ∑ i' ∈ F', ∑ i ∈ F,
      f (Pi.single i 1) (Pi.single i' 1) j * p.1 i * p.2 i' := funext fun p => hF p.1 p.2
  rw [h3]
  fun_prop

theorem JointlyCont.separately {A B C : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {f : A →ₗ[k] B →ₗ[k] C} (h : JointlyCont f) :
    SeparatelyCont f :=
  ⟨fun a => h.comp (Continuous.prodMk_right a), fun b => h.comp (Continuous.prodMk_left b)⟩

/-- A bilinear map in coordinates. -/
def transport {A B C : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {I I' J : Type*} (eA : A ≃L[k] (I → k))
    (eB : B ≃L[k] (I' → k)) (eC : C ≃L[k] (J → k)) (f : A →ₗ[k] B →ₗ[k] C) :
    (I → k) →ₗ[k] (I' → k) →ₗ[k] (J → k) :=
  (f.compl₁₂ (eA.symm : (I → k) →ₗ[k] A) (eB.symm : (I' → k) →ₗ[k] B)).compr₂
    (eC : C →ₗ[k] (J → k))

section
variable {A B C : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {I I' J : Type*} (eA : A ≃L[k] (I → k))
    (eB : B ≃L[k] (I' → k)) (eC : C ≃L[k] (J → k)) (f : A →ₗ[k] B →ₗ[k] C)

theorem transport_apply (a : I → k) (b : I' → k) :
    transport eA eB eC f a b = eC (f (eA.symm a) (eB.symm b)) := rfl

theorem transport_sep (h : SeparatelyCont f) : SeparatelyCont (transport eA eB eC f) :=
  ⟨fun a => eC.continuous.comp ((h.1 _).comp eB.symm.continuous),
    fun b => eC.continuous.comp ((h.2 _).comp eA.symm.continuous)⟩

theorem image_eq_preimage : image f = eC ⁻¹' image (transport eA eB eC f) := by
  ext c
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨(eA a, eB b), by simp [transport_apply]⟩
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨(eA.symm a, eB.symm b), eC.injective h⟩
end

/-- Lemma 1, last sentence, for abstract linearly compact spaces: separate continuity implies
joint continuity. -/
theorem SeparatelyCont.jointly {A B C : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] (hA : IsLinearlyCompact k A)
    (hB : IsLinearlyCompact k B) (hC : IsLinearlyCompact k C) {f : A →ₗ[k] B →ₗ[k] C}
    (h : SeparatelyCont f) : JointlyCont f := by
  obtain ⟨I, -, ⟨eA⟩⟩ := hA.exists_equiv
  obtain ⟨I', -, ⟨eB⟩⟩ := hB.exists_equiv
  obtain ⟨J, -, ⟨eC⟩⟩ := hC.exists_equiv
  have h1 := jointlyCont_pi _ (transport_sep eA eB eC f h)
  have h2 : (fun p : A × B => f p.1 p.2) =
      eC.symm ∘ (fun p : (I → k) × (I' → k) => transport eA eB eC f p.1 p.2) ∘
        Prod.map eA eB := by
    ext p; simp [transport_apply]
  unfold JointlyCont
  rw [h2]
  exact eC.symm.continuous.comp (h1.comp (eA.continuous.prodMap eB.continuous))

end BERG21
