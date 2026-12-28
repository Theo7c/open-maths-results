import LCPERF.Defs

/-! # LCPERF: proofs.
Same ingredients as the paper, but one argument covers every infinite `Ω`: instead of a sequence indexed
by `ℕ` we index by `Ω ≃ Finset Ω`. So no cofinality split, and Lemma 2 is only needed when `D = Ω`. -/
namespace LCPERF
open Topology

section
variable {Ω : Type*} [Infinite Ω] [T : TopologicalSpace (Ω → Ω)]

/-- Lemma 1: the topology contains the pointwise topology (its subbasic sets are open). -/
theorem isOpen_eval [T1Space (Ω → Ω)] (hT : Semitopological Ω T) (α β : Ω) :
    IsOpen {h : Ω → Ω | h α = β} := by
  classical
  obtain ⟨γ, hγ⟩ := exists_ne α
  let g : Ω → Ω := fun x => if x = β then γ else α
  have hc : Continuous (fun h : Ω → Ω => g ∘ (h ∘ fun _ => α)) :=
    (hT g).1.comp (hT fun _ => α).2
  have := (isClosed_singleton (x := fun _ : Ω => α)).isOpen_compl.preimage hc
  convert this using 1
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, funext_iff,
    Function.comp, g]
  by_cases hh : h α = β <;> simp [hh, hγ]

/-- (a): the values at a point of the maps in a compact set form a finite set. -/
theorem finite_values [T1Space (Ω → Ω)] (hT : Semitopological Ω T) {K : Set (Ω → Ω)}
    (hK : IsCompact K) (α : Ω) : ((fun f : Ω → Ω => f α) '' K).Finite := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun β => {h : Ω → Ω | h α = β})
    (fun β => isOpen_eval hT α β) (fun f _ => Set.mem_iUnion.2 ⟨f α, rfl⟩)
  refine t.finite_toSet.subset ?_
  rintro _ ⟨f, hf, rfl⟩
  simpa using ht hf

/-- Near `c_γ`, a compact set carries the pointwise topology. -/
theorem exists_finset [T1Space (Ω → Ω)] (hT : Semitopological Ω T) {K V : Set (Ω → Ω)} {γ : Ω}
    (hK : IsCompact K) (hV : IsOpen V) (hγ : (fun _ => γ) ∈ V) :
    ∃ F : Finset Ω, ∀ f ∈ K, (∀ i ∈ F, f i = γ) → f ∈ V := by
  have hopen : ∀ i, IsOpen {f : Ω → Ω | f i ≠ γ} := fun i => by
    have : {f : Ω → Ω | f i ≠ γ} = ⋃ β : {β // β ≠ γ}, {f : Ω → Ω | f i = β} := by
      ext f; simp
    rw [this]
    exact isOpen_iUnion fun β => isOpen_eval hT i β
  obtain ⟨F, hF⟩ := (hK.diff hV).elim_finite_subcover _ hopen (fun f hf => by
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h
    exact hf.2 ((funext h : f = fun _ => γ) ▸ hγ))
  refine ⟨F, fun f hf h => by_contra fun hn => ?_⟩
  obtain ⟨i, hi, hne⟩ := Set.mem_iUnion₂.1 (hF ⟨hf, hn⟩)
  exact hne (h i hi)

omit [Infinite Ω] in
/-- Lemma 2, case `D = Ω`: if some value is never taken near `c_γ`, then `c_γ` is isolated. -/
theorem isolated_of_missing (hT : Semitopological Ω T) {U : Set (Ω → Ω)} {γ β : Ω}
    (hU : IsOpen U) (hγ : (fun _ => γ) ∈ U) (hβ : ∀ f ∈ U, ∀ α, f α ≠ β) :
    IsOpen {fun _ : Ω => γ} := by
  classical
  let g : Ω → Ω := fun x => if x = γ then γ else β
  convert hU.preimage (hT g).1 using 1
  ext y
  constructor
  · rintro rfl
    simpa [g, Function.comp_def] using hγ
  · intro hy
    refine funext fun α => by_contra fun hne => hβ _ hy α ?_
    simp [g, hne]

theorem isolated_const [T1Space (Ω → Ω)] (hT : Semitopological Ω T) {γ : Ω} {W K : Set (Ω → Ω)}
    (hW : IsOpen W) (hγ : (fun _ => γ) ∈ W) (hWK : W ⊆ K) (hK : IsCompact K) :
    IsOpen {fun _ : Ω => γ} := by
  classical
  by_contra hiso
  -- the open sets `V_F` and the choice of `x_β` with `β` a value at `x_β` of a map in `V_{F_β}`
  have hVo : ∀ F : Finset Ω, IsOpen (W ∩ ⋂ i ∈ F, {f : Ω → Ω | f i = γ}) := fun F =>
    hW.inter (isOpen_biInter_finset fun i _ => isOpen_eval hT i γ)
  have key : ∀ (F : Finset Ω) (β : Ω), ∃ x, ∃ f ∈ W, (∀ i ∈ F, f i = γ) ∧ f x = β := by
    intro F β
    by_contra h
    push Not at h
    refine hiso (isolated_of_missing (β := β) hT (hVo F) ⟨hγ, by simp⟩ ?_)
    rintro f ⟨hf, hF⟩ α
    exact h α f hf (by simpa using hF)
  obtain ⟨e⟩ : Nonempty (Ω ≃ Finset Ω) := Cardinal.eq.1 (Cardinal.mk_finset_of_infinite Ω).symm
  choose x hx using fun β => key (e β) β
  choose w hw using fun β => (finite_values hT hK β).exists_notMem
  let a : Ω → Ω := fun k => if k = γ then γ else w k
  have hc : Continuous (fun f : Ω → Ω => a ∘ (f ∘ x)) := (hT a).1.comp (hT x).2
  obtain ⟨F, hF⟩ := exists_finset hT hK (hW.preimage hc) (γ := γ) (by
    simpa [a, Function.comp_def] using hγ)
  -- an index `β ≠ γ` whose finite set contains `F`
  obtain ⟨β, hβ, hFβ⟩ : ∃ β, β ≠ γ ∧ F ⊆ e β := by
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset F
    by_cases h : e.symm F = γ
    · refine ⟨e.symm (insert z F), fun h' => hz ?_, by simp⟩
      have := e.symm.injective (h'.trans h.symm)
      rw [← this]; simp
    · exact ⟨_, h, by simp⟩
  obtain ⟨f, hfW, hfF, hfx⟩ := hx β
  have hmem := hWK (hF f (hWK hfW) fun i hi => hfF i (hFβ hi))
  exact hw β ⟨_, hmem, by simp [a, hfx, hβ]⟩

/-- If all constant maps are isolated then so are all maps of finite rank. -/
theorem isolated_finite (hT : Semitopological Ω T) (hc : ∀ γ : Ω, IsOpen {fun _ : Ω => γ})
    (g : Ω → Ω) (hg : (Set.range g).Finite) : IsOpen {g} := by
  classical
  have h1 : ∀ v ∈ Set.range g, IsOpen {y : Ω → Ω | ∀ x, g x = v → y x = v} := by
    rintro _ ⟨x₀, rfl⟩
    obtain ⟨u, hu⟩ := exists_ne (g x₀)
    let a : Ω → Ω := fun x => if g x = g x₀ then x else x₀
    let b : Ω → Ω := fun z => if z = g x₀ then g x₀ else u
    have hcont : Continuous (fun y : Ω → Ω => b ∘ (y ∘ a)) := (hT b).1.comp (hT a).2
    convert (hc (g x₀)).preimage hcont using 1
    ext y
    have hb : ∀ z, b z = g x₀ ↔ z = g x₀ := fun z => by
      by_cases hz : z = g x₀ <;> simp [b, hz, hu]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Function.comp, hb]
    constructor
    · intro h x
      by_cases hx : g x = g x₀
      · simpa [a, hx] using h x hx
      · simpa [a, hx] using h x₀ rfl
    · intro h x hx
      simpa [a, hx] using h x
  convert hg.isOpen_biInter h1 using 1
  ext y
  simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨by rintro rfl v _ x h; exact h, fun h => funext fun x => h _ ⟨x, rfl⟩ x rfl⟩

end

theorem mainTheorem : MainTheorem := by
  intro Ω _ T _ hT γ W K hW hγ hWK hK
  exact isolated_const hT hW hγ hWK hK

theorem notPerfect : NotPerfect := by
  intro Ω _ T h1 hT hL hP
  obtain ⟨γ⟩ := (inferInstance : Nonempty Ω)
  obtain ⟨W, K, hW, hγ, hWK, hK⟩ := hL fun _ => γ
  exact hP _ (mainTheorem Ω T h1 hT γ W K hW hγ hWK hK)

theorem finiteRank : FiniteRank := by
  intro Ω _ T h1 hT hL g hg
  refine isolated_finite hT (fun γ => ?_) g hg
  obtain ⟨W, K, hW, hγ, hWK, hK⟩ := hL fun _ => γ
  exact mainTheorem Ω T h1 hT γ W K hW hγ hWK hK

/-- The hypotheses can hold together: the discrete topology satisfies all of them. -/
example (Ω : Type*) : @T1Space (Ω → Ω) ⊥ ∧ Semitopological Ω ⊥ ∧ LocCompact (⊥ : TopologicalSpace (Ω → Ω)) := by
  let _ : TopologicalSpace (Ω → Ω) := ⊥
  have : DiscreteTopology (Ω → Ω) := ⟨rfl⟩
  exact ⟨inferInstance, fun g => ⟨continuous_of_discreteTopology, continuous_of_discreteTopology⟩,
    fun x => ⟨{x}, {x}, isOpen_discrete _, rfl, subset_rfl, isCompact_singleton⟩⟩

end LCPERF

#print axioms LCPERF.mainTheorem
#print axioms LCPERF.notPerfect
#print axioms LCPERF.finiteRank
