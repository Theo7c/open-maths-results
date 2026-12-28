import BERG21.LinSys

/-! `IsLinearlyCompact` spaces are exactly the spaces `k^I` with the product topology. -/

open Module Topology Cardinal

universe u v

namespace BERG21

section pi
variable {k : Type u} [Field k] [TopologicalSpace k] [DiscreteTopology k] {I : Type v}

theorem mem_nhds_pi_iff {U : Set (I → k)} {x : I → k} :
    U ∈ 𝓝 x ↔ ∃ F : Finset I, ∀ y, (∀ i ∈ F, y i = x i) → y ∈ U := by
  constructor
  · intro h
    obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.1 h
    obtain ⟨F, u, hu, hF⟩ := isOpen_pi_iff.1 hV x hx
    exact ⟨F, fun y hy => hVU (hF fun i hi => by rw [hy i hi]; exact (hu i hi).2)⟩
  · rintro ⟨F, hF⟩
    have : IsOpen (⋂ i ∈ F, (fun y : I → k => y i) ⁻¹' {x i}) :=
      isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)
    exact Filter.mem_of_superset (this.mem_nhds (by simp)) fun y hy => hF y (by simpa using hy)

theorem lc_sub (x y : I → k) (φ : I →₀ k) :
    Finsupp.linearCombination k (x - y) φ =
      Finsupp.linearCombination k x φ - Finsupp.linearCombination k y φ := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]

/-- A closed subspace is cut out by continuous functionals. -/
theorem exists_separating (W : Submodule k (I → k)) (hW : IsClosed (W : Set (I → k)))
    {z : I → k} (hz : z ∉ W) :
    ∃ φ : I →₀ k, (∀ w ∈ W, Finsupp.linearCombination k w φ = 0) ∧
      Finsupp.linearCombination k z φ ≠ 0 := by
  classical
  obtain ⟨F, hF⟩ := mem_nhds_pi_iff.1 (hW.isOpen_compl.mem_nhds hz)
  let R : (I → k) →ₗ[k] (F → k) := LinearMap.pi fun i => LinearMap.proj (i : I)
  have h1 : R z ∉ W.map R := by
    rintro ⟨w, hw, hwz⟩
    exact hF w (fun i hi => congrFun hwz ⟨i, hi⟩) hw
  obtain ⟨f, hfz, hf⟩ := Submodule.exists_le_ker_of_notMem h1
  let φ : I →₀ k := ∑ i : F, Finsupp.single (i : I) (f fun j => if i = j then 1 else 0)
  have key : ∀ w, Finsupp.linearCombination k w φ = f (R w) := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [φ, R, mul_comm]
  refine ⟨φ, fun w hw => ?_, ?_⟩
  · rw [key]; exact hf ⟨w, hw, rfl⟩
  · rw [key]; exact hfz

theorem isLinearlyCompact_pi : IsLinearlyCompact k (I → k) where
  addGroup := inferInstance
  t2 := inferInstance
  linear U hU := by
    obtain ⟨F, hF⟩ := mem_nhds_pi_iff.1 hU
    let W : Submodule k (I → k) := ⨅ i ∈ F, LinearMap.ker (LinearMap.proj i)
    have hW : ∀ y, y ∈ W ↔ ∀ i ∈ F, y i = 0 := by simp [W]
    refine ⟨W, ?_, fun y hy => hF y fun i hi => by simpa using (hW y).1 hy i hi⟩
    have : IsOpen (⋂ i ∈ F, (fun y : I → k => y i) ⁻¹' {0}) :=
      isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)
    convert this using 1
    ext y
    simp [hW]
  fip S hS hfin := by
    classical
    let E := {e : S × (I →₀ k) // ∀ w ∈ e.1.1.1, Finsupp.linearCombination k w e.2 = 0}
    obtain ⟨L, hL⟩ := exists_functional (k := k) (fun e : E => e.1.2)
      (fun e : E => Finsupp.linearCombination k e.1.1.1.2 e.1.2) (by
        intro s
        obtain ⟨y, hy⟩ := hfin (s.image fun e : E => e.1.1.1) (by
          intro p hp
          simp only [Finset.coe_image, Set.mem_image] at hp
          obtain ⟨e, -, rfl⟩ := hp
          exact e.1.1.2)
        refine ⟨Finsupp.linearCombination k y, fun e he => ?_⟩
        have := e.2 _ (hy _ (Finset.mem_image_of_mem _ he))
        rw [lc_sub] at this
        exact sub_eq_zero.1 this)
    let y : I → k := fun i => L (Finsupp.single i 1)
    have hy : ∀ φ, Finsupp.linearCombination k y φ = L φ := by
      intro φ
      have : Finsupp.linearCombination k y = L := by ext i; simp [y]
      rw [this]
    refine ⟨y, fun e he => ?_⟩
    by_contra hcon
    obtain ⟨φ, h1, h2⟩ := exists_separating e.1 (hS e he) hcon
    apply h2
    rw [lc_sub, hy, sub_eq_zero]
    exact hL ⟨(⟨e, he⟩, φ), h1⟩

/-- A continuous functional on `k^I` involves finitely many coordinates. -/
theorem functional_finite [DecidableEq I] (φ : (I → k) →ₗ[k] k) (hφ : Continuous φ) :
    ∃ F : Finset I, ∀ G, F ⊆ G → ∀ x, φ x = ∑ i ∈ G, x i * φ (Pi.single i 1) := by
  have h0 : φ ⁻¹' {0} ∈ 𝓝 (0 : I → k) :=
    ((isOpen_discrete _).preimage hφ).mem_nhds (by simp)
  obtain ⟨F, hF⟩ := mem_nhds_pi_iff.1 h0
  refine ⟨F, fun G hG x => ?_⟩
  have h1 : φ (x - ∑ i ∈ G, x i • Pi.single i (1 : k)) = 0 := by
    apply hF
    intro i hi
    simp [Finset.sum_apply, Pi.single_apply, hG hi]
  rw [map_sub, map_sum, sub_eq_zero] at h1
  simpa using h1

theorem weight_pi_le (J : Type u) : weight k (J → k) ≤ #J := by
  classical
  let p : J → ((J → k) →L[k] k) := fun j => ContinuousLinearMap.proj j
  have h : Submodule.span k (Set.range p) = ⊤ := by
    refine eq_top_iff.2 fun φ _ => ?_
    obtain ⟨F, hF⟩ := functional_finite (φ : (J → k) →ₗ[k] k) φ.continuous
    have : φ = ∑ i ∈ F, φ (Pi.single i 1) • p i := by
      ext x
      have := hF F subset_rfl x
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [this]
      simp [p, ContinuousLinearMap.sum_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  unfold weight
  rw [← rank_top, ← h]
  exact (rank_span_le _).trans mk_range_le

end pi

section abstract
variable {k : Type u} [Field k] [TopologicalSpace k] [DiscreteTopology k]
  {V : Type v} [AddCommGroup V] [Module k V] [TopologicalSpace V]

theorem continuous_of_open_le_ker [IsTopologicalAddGroup V] (W : Submodule k V)
    (hW : IsOpen (W : Set V)) (φ : V →ₗ[k] k) (h : W ≤ LinearMap.ker φ) : Continuous φ := by
  refine continuous_of_continuousAt_zero φ ?_
  rw [ContinuousAt, map_zero, nhds_discrete k, Filter.tendsto_pure]
  exact Filter.mem_of_superset (hW.mem_nhds W.zero_mem) fun x hx => h hx

theorem IsLinearlyCompact.fip_family (hV : IsLinearlyCompact k V) {ι : Type*}
    (W : ι → Submodule k V) (x : ι → V) (hW : ∀ i, IsClosed (W i : Set V))
    (h : ∀ s : Finset ι, ∃ y, ∀ i ∈ s, y - x i ∈ W i) : ∃ y, ∀ i, y - x i ∈ W i := by
  classical
  obtain ⟨y, hy⟩ := hV.fip (Set.range fun i => (W i, x i)) (by rintro _ ⟨i, rfl⟩; exact hW i) (by
    intro T hT
    rw [← Set.image_univ] at hT
    obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 hT
    obtain ⟨y, hy⟩ := h s
    refine ⟨y, fun e he => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    exact hy i hi)
  exact ⟨y, fun i => hy _ ⟨i, rfl⟩⟩

theorem ker_closed [T2Space V] (φ : V →L[k] k) :
    IsClosed (LinearMap.ker (φ : V →ₗ[k] k) : Set V) :=
  (isClosed_discrete {(0 : k)}).preimage φ.continuous

/-- An open subspace of a linearly compact space is cut out by finitely many continuous
functionals. -/
theorem IsLinearlyCompact.open_finite (hV : IsLinearlyCompact k V) (W : Submodule k V)
    (hW : IsOpen (W : Set V)) :
    ∃ s : Finset (V →L[k] k), ∀ v, (∀ φ ∈ s, φ v = 0) → v ∈ W := by
  classical
  haveI := hV.addGroup
  haveI := hV.t2
  let e := Basis.ofVectorSpace k (V ⧸ W)
  let ψ : Basis.ofVectorSpaceIndex k (V ⧸ W) → (V →L[k] k) := fun b =>
    ⟨(e.coord b).comp W.mkQ, continuous_of_open_le_ker W hW _ fun x hx => by
      simp [(Submodule.Quotient.mk_eq_zero W).2 hx]⟩
  have hψ : ∀ b v, ψ b v = e.repr (W.mkQ v) b := fun b v => rfl
  choose l hl using fun b => W.mkQ_surjective (e b)
  obtain ⟨y, hy⟩ := hV.fip_family (fun b => LinearMap.ker (ψ b : V →ₗ[k] k)) l
    (fun b => ker_closed _) (by
      intro s
      refine ⟨∑ b ∈ s, l b, fun b hb => ?_⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero, hψ, hψ, map_sum]
      simp [hl, Finsupp.single_apply, hb])
  have h1 : ∀ b, e.repr (W.mkQ y) b = 1 := by
    intro b
    have := hy b
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero, hψ, hψ, hl] at this
    simpa using this
  have hfin : Finite (Basis.ofVectorSpaceIndex k (V ⧸ W)) := by
    refine Set.finite_univ_iff.1 ((e.repr (W.mkQ y)).support.finite_toSet.subset fun b _ => ?_)
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, h1]
    exact one_ne_zero
  haveI := Fintype.ofFinite (Basis.ofVectorSpaceIndex k (V ⧸ W))
  refine ⟨Finset.univ.image ψ, fun v hv => ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero W]
  apply e.repr.injective
  ext b
  simpa [hψ] using hv (ψ b) (Finset.mem_image_of_mem _ (Finset.mem_univ b))

/-- Every linearly compact space is some `k^I`, and `|I|` is its weight. -/
theorem IsLinearlyCompact.exists_equiv (hV : IsLinearlyCompact k V) :
    ∃ I : Type (max u v), #I = weight k V ∧ Nonempty (V ≃L[k] (I → k)) := by
  classical
  haveI := hV.addGroup
  haveI := hV.t2
  let b := Basis.ofVectorSpace k (V →L[k] k)
  let Φ : V →ₗ[k] (Basis.ofVectorSpaceIndex k (V →L[k] k) → k) :=
    LinearMap.pi fun i => (b i : V →ₗ[k] k)
  have hΦ : ∀ v i, Φ v i = b i v := fun _ _ => rfl
  have hall : ∀ (φ : V →L[k] k) v, (∀ i ∈ (b.repr φ).support, b i v = 0) → φ v = 0 := by
    intro φ v h
    rw [← b.linearCombination_repr φ, Finsupp.linearCombination_apply, Finsupp.sum,
      ContinuousLinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i hi => by simp [h i hi]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    obtain ⟨W, hWo, hW⟩ := hV.linear {x}ᶜ (isOpen_compl_singleton.mem_nhds (by simpa using Ne.symm hne))
    have hxW : x ∉ W := fun h => hW h rfl
    obtain ⟨f, hfx, hf⟩ := Submodule.exists_le_ker_of_notMem hxW
    exact hfx (hall ⟨f, continuous_of_open_le_ker W hWo f hf⟩ x fun i _ => congrFun hx i)
  have hli : LinearIndependent k fun i => (b i : V →ₗ[k] k) :=
    b.linearIndependent.map' (ContinuousLinearMap.coeLM k)
      (LinearMap.ker_eq_bot.2 ContinuousLinearMap.coe_injective)
  have hsurj : Function.Surjective Φ := by
    intro c
    choose l hl using fun i => exists_point _ hli c {i}
    have hl' : ∀ i, b i (l i) = c i := fun i => hl i i (Finset.mem_singleton_self i)
    obtain ⟨y, hy⟩ := hV.fip_family (fun i => LinearMap.ker (b i : V →ₗ[k] k)) l
      (fun i => ker_closed _) (by
        intro s
        obtain ⟨y, hy⟩ := exists_point _ hli c s
        refine ⟨y, fun i hi => ?_⟩
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero, hy i hi]
        exact (hl' i).symm)
    refine ⟨y, funext fun i => ?_⟩
    have := hy i
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
    exact this.trans (hl' i)
  let e := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  have hc : Continuous e := continuous_pi fun i => (b i).continuous
  have hc' : Continuous e.symm := by
    refine continuous_of_continuousAt_zero e.symm ?_
    rw [ContinuousAt, map_zero]
    intro U hU
    obtain ⟨W, hWo, hW⟩ := hV.linear U hU
    obtain ⟨s, hs⟩ := hV.open_finite W hWo
    refine mem_nhds_pi_iff.2 ⟨s.biUnion fun φ => (b.repr φ).support, fun y hy => hW (hs _ ?_)⟩
    intro φ hφ
    refine hall φ _ fun i hi => ?_
    have h1 : b i (e.symm y) = e (e.symm y) i := rfl
    rw [h1, e.apply_symm_apply]
    exact hy i (Finset.mem_biUnion.2 ⟨φ, hφ, hi⟩)
  exact ⟨_, b.mk_eq_rank'', ⟨⟨e, hc, hc'⟩⟩⟩

/-- Linear compactness is invariant under isomorphism of topological vector spaces. -/
theorem isLinearlyCompact_of_equiv {I : Type*} (e : V ≃L[k] (I → k)) : IsLinearlyCompact k V := by
  classical
  have hP := isLinearlyCompact_pi (k := k) (I := I)
  refine ⟨?_, e.toHomeomorph.symm.t2Space, ?_, ?_⟩
  · exact e.toHomeomorph.isInducing.topologicalAddGroup e.toLinearEquiv
  · intro U hU
    have : e.symm ⁻¹' U ∈ 𝓝 (0 : I → k) :=
      e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨W, hWo, hW⟩ := hP.linear _ this
    refine ⟨W.comap (e : V →ₗ[k] (I → k)), hWo.preimage e.continuous, fun x hx => ?_⟩
    simpa using hW hx
  · intro S hS hfin
    obtain ⟨y, hy⟩ := hP.fip_family
      (fun p : S => p.1.1.comap (e.symm : (I → k) →ₗ[k] V)) (fun p => e p.1.2)
      (fun p => (hS _ p.2).preimage e.symm.continuous) (by
        intro s
        obtain ⟨y, hy⟩ := hfin (s.image Subtype.val) (by
          intro p hp; simp only [Finset.coe_image, Set.mem_image] at hp
          obtain ⟨q, -, rfl⟩ := hp; exact q.2)
        exact ⟨e y, fun p hp => by simpa using hy _ (Finset.mem_image_of_mem _ hp)⟩)
    exact ⟨e.symm y, fun p hp => by simpa using hy ⟨p, hp⟩⟩

/-- The characterisation cited in Section 0 of the paper. -/
theorem isLinearlyCompact_iff :
    IsLinearlyCompact k V ↔ ∃ I : Type (max u v), Nonempty (V ≃L[k] (I → k)) :=
  ⟨fun h => let ⟨I, _, e⟩ := h.exists_equiv; ⟨I, e⟩,
    fun ⟨_, ⟨e⟩⟩ => isLinearlyCompact_of_equiv e⟩

end abstract

/-- The weight of `k^J` is `|J|`. -/
theorem weight_pi {k : Type u} [Field k] [TopologicalSpace k] [DiscreteTopology k] (J : Type u) :
    weight k (J → k) = #J := by
  classical
  refine le_antisymm (weight_pi_le J) ?_
  let p : J → ((J → k) →L[k] k) := fun j => ContinuousLinearMap.proj j
  have h : LinearIndependent k p := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := DFunLike.congr_fun hg (Pi.single i 1)
    simpa [p, ContinuousLinearMap.sum_apply, Pi.single_apply, hi] using this
  exact h.cardinal_le_rank

end BERG21
