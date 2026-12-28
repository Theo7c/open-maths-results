import BERG21.Defs

/-! Linear algebra: infinite systems of linear conditions on a functional. -/

open Module

namespace BERG21

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] {ι : Type*}

/-- A linear system for a functional is solvable if every finite part is. -/
theorem exists_functional (v : ι → M) (c : ι → k)
    (h : ∀ s : Finset ι, ∃ L : Dual k M, ∀ i ∈ s, L (v i) = c i) :
    ∃ L : Dual k M, ∀ i, L (v i) = c i := by
  classical
  obtain ⟨T, a, -, hsp, hli⟩ := exists_linearIndependent' k v
  obtain ⟨L, hL⟩ := ((Basis.span hli).constr k (fun t => c (a t))).exists_extend
  have hLa : ∀ t, L (v (a t)) = c (a t) := by
    intro t
    have h1 := LinearMap.congr_fun hL (Basis.span hli t)
    rw [Basis.constr_basis] at h1
    simpa [Basis.span_apply] using h1
  refine ⟨L, fun i => ?_⟩
  have hi : v i ∈ Submodule.span k (Set.range (v ∘ a)) :=
    hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨l, hl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hi
  obtain ⟨L', hL'⟩ := h (insert i (l.support.image a))
  rw [← hL' i (Finset.mem_insert_self _ _), ← hl, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [Function.comp, map_smul]
  rw [hLa, hL' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))]

/-- If every functional is nonzero on only finitely many members of a family, then only finitely
many members are nonzero. -/
theorem finite_ne_zero (v : ι → M) (h : ∀ L : Dual k M, {i | L (v i) ≠ 0}.Finite) :
    {i | v i ≠ 0}.Finite := by
  classical
  obtain ⟨T, a, ha, hsp, hli⟩ := exists_linearIndependent' k v
  let B := Basis.span hli
  have hB : ∀ t, ((B t : _) : M) = v (a t) := fun t => by simp [B, Basis.span_apply]
  have hT : Finite T := by
    obtain ⟨L, hL⟩ := (B.constr k (fun _ => (1 : k))).exists_extend
    have h1 : ∀ t, L (v (a t)) = 1 := by
      intro t
      have h1 := LinearMap.congr_fun hL (B t)
      rw [Basis.constr_basis] at h1
      rw [← hB]; simpa using h1
    have : Finite {i | L (v i) ≠ 0} := h L
    exact Finite.of_injective (fun t => (⟨a t, by simp [h1]⟩ : {i | L (v i) ≠ 0}))
      fun s t hst => ha (by simpa using hst)
  choose L hL using fun t => (B.coord t).exists_extend
  refine (Set.finite_iUnion fun t => h (L t)).subset fun i hi => ?_
  have hm : v i ∈ Submodule.span k (Set.range (v ∘ a)) :=
    hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hcon
  apply hi
  have h0 : (⟨v i, hm⟩ : Submodule.span k (Set.range (v ∘ a))) = 0 := by
    apply B.repr.injective
    ext t
    have := LinearMap.congr_fun (hL t) ⟨v i, hm⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, hcon t] at this
    simpa using this.symm
  simpa using congrArg Subtype.val h0

/-- Finitely many independent functionals take arbitrary values. -/
theorem exists_point (φ : ι → Dual k M) (hφ : LinearIndependent k φ) (c : ι → k)
    (s : Finset ι) : ∃ x, ∀ i ∈ s, φ i x = c i := by
  classical
  let g : M →ₗ[k] (s → k) := LinearMap.pi fun i => φ i
  have hg : LinearMap.range g = ⊤ := by
    by_contra hne
    obtain ⟨ψ, hψ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hψ
    have h1 : ∑ i : s, ψ (fun j => if i = j then 1 else 0) • φ i = 0 := by
      ext x
      have h2 : ψ (g x) = 0 := hle ⟨x, rfl⟩
      rw [LinearMap.pi_apply_eq_sum_univ] at h2
      simpa [g, mul_comm] using h2
    have h3 := Fintype.linearIndependent_iff.1
      (hφ.comp (Subtype.val : s → ι) Subtype.val_injective) _ h1
    ext y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [h3]
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 hg (fun i => c i)
  exact ⟨x, fun i hi => congrFun hx ⟨i, hi⟩⟩

end BERG21
