import BERG21.Defs

/-! Theorem B, parts 1-3, and the reduction of `(C_κ)` to at most `κ` variables. -/

open Cardinal MvPolynomial

universe u

namespace BERG21

theorem HasC.family {κ : Cardinal.{u}} {k : Type u} [Field k] (h : HasC κ k) {X : Type u}
    {ι : Type*} (p : ι → MvPolynomial X k) (hc : #(Set.range p) ≤ κ)
    (hf : ∀ s : Finset ι, ∃ x : X → k, ∀ i ∈ s, eval x (p i) = 0) :
    ∃ x : X → k, ∀ i, eval x (p i) = 0 := by
  classical
  obtain ⟨x, hx⟩ := h X (Set.range p) hc (by
    intro T hT
    rw [← Set.image_univ] at hT
    obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 hT
    obtain ⟨x, hx⟩ := hf s
    exact ⟨x, by simpa using hx⟩)
  exact ⟨x, fun i => hx _ ⟨i, rfl⟩⟩

/-- Countable systems in variables from `Type`. -/
theorem HasC.countable_family {κ : Cardinal.{u}} {k : Type u} [Field k] (h : HasC κ k)
    (hκ : ℵ₀ ≤ κ) {X ι : Type} [Countable ι] (p : ι → MvPolynomial X k)
    (hf : ∀ s : Finset ι, ∃ x : X → k, ∀ i ∈ s, eval x (p i) = 0) :
    ∃ x : X → k, ∀ i, eval x (p i) = 0 := by
  obtain ⟨x, hx⟩ := h.family (X := ULift.{u} X) (fun i => rename ULift.up (p i))
    ((Cardinal.mk_le_aleph0_iff.2 (Set.countable_range _).to_subtype).trans hκ) (by
      intro s
      obtain ⟨x, hx⟩ := hf s
      exact ⟨fun i => x i.down, fun i hi => by rw [eval_rename]; exact hx i hi⟩)
  exact ⟨fun i => x ⟨i⟩, fun i => by have := hx i; rwa [eval_rename] at this⟩

/-- It is enough to test `(C_κ)` with at most `κ` variables. -/
theorem hasC_of_small {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {k : Type u} [Field k]
    (h : ∀ (X : Type u) (S : Set (MvPolynomial X k)), #X ≤ κ → #S ≤ κ →
      (∀ T : Finset (MvPolynomial X k), ↑T ⊆ S → ∃ x : X → k, ∀ p ∈ T, eval x p = 0) →
      ∃ x : X → k, ∀ p ∈ S, eval x p = 0) : HasC κ k := by
  classical
  intro X S hS hf
  let V : Set X := ⋃ p : S, (p.1.vars : Set X)
  have hV : #V ≤ κ := by
    refine (mk_iUnion_le _).trans ?_
    refine (mul_le_mul' hS (ciSup_le' fun p => ?_)).trans (mul_eq_self hκ).le
    exact (Cardinal.lt_aleph0_of_finite _).le.trans hκ
  have hinj : Function.Injective (rename (R := k) (Subtype.val : V → X)) :=
    rename_injective _ Subtype.val_injective
  obtain ⟨x, hx⟩ := h V (rename Subtype.val ⁻¹' S) hV
    ((mk_preimage_of_injective _ S hinj).trans hS) (by
      intro T hT
      obtain ⟨x, hx⟩ := hf (T.image (rename Subtype.val)) (by
        intro p hp; simp only [Finset.coe_image, Set.mem_image] at hp
        obtain ⟨q, hq, rfl⟩ := hp; exact hT hq)
      refine ⟨x ∘ Subtype.val, fun p hp => ?_⟩
      rw [← eval_rename]; exact hx _ (Finset.mem_image_of_mem _ hp))
  refine ⟨fun i => if hi : i ∈ V then x ⟨i, hi⟩ else 0, fun p hp => ?_⟩
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range p (Subtype.val : V → X)
    Subtype.val_injective (by
      rw [Subtype.range_coe]; exact Set.subset_iUnion (fun p : S => (p.1.vars : Set X)) ⟨p, hp⟩)
  have hxi : (fun i => if hi : i ∈ V then x ⟨i, hi⟩ else 0) ∘ Subtype.val = x := by
    ext i; simp
  rw [eval_rename, hxi]
  exact hx q hp

theorem theoremB1 : TheoremB1.{u} := by
  intro k _ _ κ X S _ hf
  classical
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  have := CompactSpace.iInter_nonempty (X := X → k) (t := fun p : S => {x | eval x p.1 = 0})
    (fun p => (isClosed_discrete {(0 : k)}).preimage (MvPolynomial.continuous_eval p.1)) (by
      intro s
      obtain ⟨x, hx⟩ := hf (s.image Subtype.val) (by
        intro p hp; simp only [Finset.coe_image, Set.mem_image] at hp
        obtain ⟨q, -, rfl⟩ := hp; exact q.2)
      exact ⟨x, by simpa using hx⟩)
  obtain ⟨x, hx⟩ := this
  exact ⟨x, fun p hp => Set.mem_iInter.1 hx ⟨p, hp⟩⟩

theorem theoremB2 : TheoremB2.{u} := by
  intro k _ _ κ hκ h
  classical
  obtain ⟨x, hx⟩ := h.family (X := Option k)
    (fun t : k => (X none - C t) * X (some t) - 1) (mk_range_le.trans hκ) (by
      intro s
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset s
      refine ⟨fun o => o.elim c fun t => (c - t)⁻¹, fun t ht => ?_⟩
      have : c - t ≠ 0 := sub_ne_zero.2 fun h => hc (h ▸ ht)
      simp [this])
  simpa using hx (x none)

theorem theoremB3 : TheoremB3.{u} := by
  intro k _ _ κ hκ
  have : Infinite k := IsAlgClosed.instInfinite
  refine ⟨fun h => lt_of_not_ge fun hle => theoremB2 k κ hle h, fun hlt => ?_⟩
  refine hasC_of_small hκ fun X S hX _ hf => ?_
  classical
  have hne : Ideal.span S ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial X k) ∈ Submodule.span (MvPolynomial X k) S :=
      (Ideal.eq_top_iff_one _).1 htop
    obtain ⟨T, hT, h1T⟩ := Submodule.mem_span_finite_of_mem_span h1
    obtain ⟨x, hx⟩ := hf T hT
    have h2 : Ideal.span (T : Set (MvPolynomial X k)) ≤ RingHom.ker (eval x) :=
      Ideal.span_le.2 fun p hp => hx p hp
    have h3 : eval x (1 : MvPolynomial X k) = 0 := h2 h1T
    simp at h3
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let _ : Field (MvPolynomial X k ⧸ m) := Ideal.Quotient.field m
  have hrank : Module.rank k (MvPolynomial X k ⧸ m) ≤ κ := by
    refine (LinearMap.rank_le_of_surjective (Ideal.Quotient.mkₐ k m).toLinearMap
      (Ideal.Quotient.mkₐ_surjective k m)).trans ?_
    rw [MvPolynomial.rank_eq]
    rcases isEmpty_or_nonempty X with hE | hN
    · exact (Cardinal.lt_aleph0_of_finite _).le.trans hκ
    · rw [mk_finsupp_nat]; exact max_le hX hκ
  have : Algebra.IsAlgebraic k (MvPolynomial X k ⧸ m) := by
    refine ⟨fun θ => ?_⟩
    by_contra hθ
    have := (Transcendental.linearIndependent_sub_inv hθ).cardinal_le_rank
    exact absurd (this.trans hrank) (not_le.2 hlt)
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := MvPolynomial X k ⧸ m)
  choose x hx using fun i : X => hbij.2 (Ideal.Quotient.mk m (MvPolynomial.X i))
  refine ⟨x, fun p hp => hbij.1 ?_⟩
  have h1 : (IsScalarTower.toAlgHom k k (MvPolynomial X k ⧸ m)).comp (aeval x) =
      Ideal.Quotient.mkₐ k m := by
    ext i; simpa using hx i
  have h2 := DFunLike.congr_fun h1 p
  rw [map_zero]
  have h3 : Ideal.Quotient.mk m p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span hp))
  simpa [h3, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map] using h2

end BERG21
