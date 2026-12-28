import GAM.Rel
import GAM.Lin

/-! # The inequality for tight families of relations (the key step, replaces the regions of the written proof). -/

namespace GAM
open Submodule Module

variable {V ι : Type*} [Fintype V] [DecidableEq V]

/-- Independent relations such that every relation living on a flat is a combination of members living on it. -/
structure Tight (ρ : ι → V → ℝ) [Fintype ι] : Prop where
  indep : LinearIndependent ℝ ρ
  key : ∀ L : Submodule ℝ ((V → ℝ) ⧸ rel ρ), ∀ c ∈ rel ρ, (∀ z, c z ≠ 0 → vec ρ z ∈ L) →
    ∃ a : ι → ℝ, c = ∑ i, a i • ρ i ∧ ∀ i, a i ≠ 0 → ∀ z, ρ i z ≠ 0 → vec ρ z ∈ L

/-- Relations living on `B`. -/
def relOn (ρ : ι → V → ℝ) (B : Finset V) : Submodule ℝ (V → ℝ) where
  carrier := {c | c ∈ rel ρ ∧ ∀ z ∉ B, c z = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun z hz => by simp [ha.2 z hz, hb.2 z hz]⟩
  smul_mem' := fun r _ ha => ⟨smul_mem _ r ha.1, fun z hz => by simp [ha.2 z hz]⟩

theorem finrank_relOn (ρ : ι → V → ℝ) (B : Finset V) :
    finrank ℝ (relOn ρ B) + finrank ℝ (span ℝ (vec ρ '' (B : Set V))) = B.card := by
  let f : (B → ℝ) →ₗ[ℝ] ((V → ℝ) ⧸ rel ρ) := Fintype.linearCombination ℝ (fun b : B => vec ρ b)
  have hr : LinearMap.range f = span ℝ (vec ρ '' (B : Set V)) := by
    rw [Fintype.range_linearCombination, Set.image_eq_range]
    rfl
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  have e : relOn ρ B ≃ₗ[ℝ] LinearMap.ker f :=
    { toFun := fun c => ⟨fun b => c.1 b, by
        rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
        have h1 := (mem_rel_iff ρ c.1).1 c.2.1
        rw [← h1, ← Finset.sum_subset (Finset.subset_univ B)
          (fun z _ hz => by rw [c.2.2 z hz, zero_smul]), ← Finset.sum_coe_sort B]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun z => if h : z ∈ B then g.1 ⟨z, h⟩ else 0, by
        refine ⟨?_, fun z hz => by simp [hz]⟩
        have h1 := g.2
        rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at h1
        rw [mem_rel_iff, ← h1, ← Finset.sum_subset (Finset.subset_univ B)
          (fun z _ hz => by simp [hz]), ← Finset.sum_coe_sort B]
        exact Finset.sum_congr rfl fun z _ => by simp⟩
      left_inv := fun c => by
        ext z
        by_cases hz : z ∈ B
        · simp [hz]
        · simp [hz, c.2.2 z hz]
      right_inv := fun g => by
        ext z
        simp }
  rw [e.finrank_eq]
  omega

/-- Relations living on different lines of a simple configuration never cancel. -/
theorem Tight.lines_indep [Fintype ι] {ρ : ι → V → ℝ} (h : Tight ρ) {S : Finset V} (hS : Simple (vec ρ) S)
    (𝓛 : Finset (Submodule ℝ ((V → ℝ) ⧸ rel ρ))) (hL : ∀ L ∈ 𝓛, finrank ℝ L = 2)
    (c : 𝓛 → V → ℝ) (hc : ∀ L : 𝓛, c L ∈ relOn ρ (on (vec ρ) S L)) (h0 : ∑ L, c L = 0) : ∀ L, c L = 0 := by
  classical
  have hsupp : ∀ (L : 𝓛) z, c L z ≠ 0 → z ∈ S ∧ vec ρ z ∈ (L : Submodule ℝ _) := by
    intro L z hz
    by_contra hh
    exact hz ((hc L).2 z fun h' => hh (mem_on.1 h'))
  choose b hb hb' using fun L : 𝓛 => h.key L (c L) (hc L).1 fun z hz => (hsupp L z hz).2
  have hsum : ∀ i, ∑ L, b L i = 0 := by
    have : ∑ i, (∑ L, b L i) • ρ i = 0 := by
      rw [← h0]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun L _ => (hb L).symm
    exact fun i => Fintype.linearIndependent_iff.1 h.indep _ this i
  intro L₀
  ext e
  by_contra he
  obtain ⟨heS, heL⟩ := hsupp L₀ e he
  have he0 := hS.1 e heS
  let P : ι → Prop := fun i => ∀ z, ρ i z ≠ 0 → vec ρ z ∈ span ℝ {vec ρ e}
  let g : V → ℝ := ∑ i ∈ Finset.univ.filter P, b L₀ i • ρ i
  have hg : g ∈ rel ρ := sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hgP : ∀ z, vec ρ z ∉ span ℝ {vec ρ e} → g z = 0 := by
    intro z hz
    simp only [g, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := (Finset.mem_filter.1 hi).2 z
    by_cases h1 : ρ i z = 0
    · simp [h1]
    · exact (hz (this h1)).elim
  have hgc : ∀ z, vec ρ z ∈ span ℝ {vec ρ e} → vec ρ z ≠ 0 → g z = c L₀ z := by
    intro z hz hz0
    rw [hb L₀]
    simp only [g, Finset.sum_apply]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    by_contra hne
    have hb0 : b L₀ i ≠ 0 := fun h1 => hne (by simp [h1])
    have hρ : ρ i z ≠ 0 := fun h1 => hne (by simp [h1])
    apply hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨L₁, hL₁, hne1⟩ : ∃ L₁, b L₁ i ≠ 0 ∧ L₁ ≠ L₀ := by
      by_contra hh
      push Not at hh
      have := hsum i
      rw [Finset.sum_eq_single L₀ (fun L _ hL => by
        by_contra h2; exact hL (hh L h2)) (by simp)] at this
      exact hb0 this
    have hinf := inf_line (hL _ L₀.2) (hL _ L₁.2) (fun hh => hne1 (Subtype.ext hh.symm)) hz0
      (hb' L₀ i hb0 z hρ) (hb' L₁ i hL₁ z hρ)
    intro w hw
    have hw1 : vec ρ w ∈ (L₀ : Submodule ℝ _) ⊓ L₁ := ⟨hb' L₀ i hb0 w hw, hb' L₁ i hL₁ w hw⟩
    rw [hinf] at hw1
    exact (span_singleton_le_iff_mem _ _).2 hz hw1
  have h1 := (mem_rel_iff ρ g).1 hg
  rw [Finset.sum_eq_single e (fun z _ hz => by
    by_cases h2 : vec ρ z ∈ span ℝ {vec ρ e}
    · by_cases h3 : vec ρ z = 0
      · rw [h3, smul_zero]
      · rw [hgc z h2 h3]
        by_cases h4 : c L₀ z = 0
        · rw [h4, zero_smul]
        · exact (hz (hS.2 z (hsupp L₀ z h4).1 e heS h2)).elim
    · rw [hgP z h2, zero_smul]) (by simp), hgc e (mem_span_singleton_self _) he0] at h1
  exact (smul_ne_zero he he0) h1

/-- Lemma 1 of the written proof (Chen and Li, arXiv:2609.21315, Proposition 1.3). -/
theorem Tight.ineq [Fintype ι] {ρ : ι → V → ℝ} (h : Tight ρ) : Ineq (vec ρ) := by
  classical
  intro S hS 𝓛 hL
  let F : (∀ L : 𝓛, relOn ρ (on (vec ρ) S L)) →ₗ[ℝ] (V → ℝ) :=
    ∑ L : 𝓛, (relOn ρ (on (vec ρ) S L)).subtype ∘ₗ LinearMap.proj L
  have hF : ∀ c, F c = ∑ L, (c L : V → ℝ) := fun c => by simp [F]
  have hmem : ∀ c, F c ∈ relOn ρ S := by
    intro c
    rw [hF]
    refine sum_mem fun L _ => ⟨(c L).2.1, fun z hz => (c L).2.2 z fun h' => hz (mem_on.1 h').1⟩
  have hinj : Function.Injective (F.codRestrict (relOn ρ S) hmem) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h1 : F c = 0 := congrArg Subtype.val hc
    rw [hF] at h1
    funext L
    exact Subtype.ext (h.lines_indep hS 𝓛 hL (fun L => c L) (fun L => (c L).2) h1 L)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi_fintype] at h1
  have h2 : ∑ L ∈ 𝓛, ((on (vec ρ) S L).card - 2) ≤ ∑ L : 𝓛, finrank ℝ (relOn ρ (on (vec ρ) S L)) := by
    rw [← Finset.sum_coe_sort 𝓛]
    refine Finset.sum_le_sum fun L _ => ?_
    have h3 := finrank_relOn ρ (on (vec ρ) S L)
    have h4 : finrank ℝ (span ℝ (vec ρ '' (on (vec ρ) S L : Set V))) ≤ finrank ℝ (L : Submodule ℝ _) :=
      finrank_mono (span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact (mem_on.1 (by exact_mod_cast ha)).2))
    rw [hL _ L.2] at h4
    omega
  have h3 := finrank_relOn ρ S
  omega

/-- Adding the unit vector of `v` to the relations: contraction of `v`. -/
def contr (ρ : ι → V → ℝ) (v : V) : Option ι → V → ℝ
  | none => Pi.single v 1
  | some i => ρ i

theorem rel_contr (ρ : ι → V → ℝ) (v : V) : rel (contr ρ v) = span ℝ {Pi.single v 1} ⊔ rel ρ := by
  rw [rel, rel, ← span_union]
  congr 1
  ext c
  constructor
  · rintro ⟨_ | i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩

theorem rel_le_contr (ρ : ι → V → ℝ) (v : V) : rel ρ ≤ rel (contr ρ v) := by
  rw [rel_contr]; exact le_sup_right

/-- The projection from `v`. -/
def cmap (ρ : ι → V → ℝ) (v : V) : ((V → ℝ) ⧸ rel ρ) →ₗ[ℝ] ((V → ℝ) ⧸ rel (contr ρ v)) :=
  Submodule.factor (rel_le_contr ρ v)

theorem cmap_vec (ρ : ι → V → ℝ) (v z : V) : cmap ρ v (vec ρ z) = vec (contr ρ v) z := rfl

theorem ker_cmap (ρ : ι → V → ℝ) (v : V) : LinearMap.ker (cmap ρ v) = span ℝ {vec ρ v} := by
  ext y
  obtain ⟨c, rfl⟩ := (rel ρ).mkQ_surjective y
  have : cmap ρ v ((rel ρ).mkQ c) = (rel (contr ρ v)).mkQ c := rfl
  rw [LinearMap.mem_ker, this, mkQ_apply, Quotient.mk_eq_zero, rel_contr, mem_sup, mem_span_singleton]
  constructor
  · rintro ⟨y, hy, r, hr, rfl⟩
    obtain ⟨t, rfl⟩ := mem_span_singleton.1 hy
    refine ⟨t, ?_⟩
    rw [map_add, map_smul, (by simpa using hr : (rel ρ).mkQ r = 0), add_zero]
    rfl
  · rintro ⟨t, ht⟩
    refine ⟨t • Pi.single v 1, mem_span_singleton.2 ⟨t, rfl⟩, c - t • Pi.single v 1, ?_, by abel⟩
    rw [← Quotient.mk_eq_zero, ← mkQ_apply, map_sub, map_smul, ← ht]
    exact sub_self _

theorem Tight.contr [Fintype ι] {ρ : ι → V → ℝ} (h : Tight ρ) {v : V} (hv : vec ρ v ≠ 0) :
    Tight (contr ρ v) := by
  have hv' : (Pi.single v 1 : V → ℝ) ∉ rel ρ := fun hh => hv (by simpa [vec] using hh)
  refine ⟨?_, ?_⟩
  · rw [linearIndependent_option]
    exact ⟨h.indep, hv'⟩
  · intro L c hc hsupp
    rw [rel_contr, mem_sup] at hc
    obtain ⟨y, hy, r, hr, rfl⟩ := hc
    obtain ⟨t, rfl⟩ := mem_span_singleton.1 hy
    have hvL : vec (GAM.contr ρ v) v = 0 := by
      have : (Pi.single v 1 : V → ℝ) ∈ rel (GAM.contr ρ v) := subset_span ⟨none, rfl⟩
      simpa [vec] using this
    obtain ⟨a, ha, ha'⟩ := h.key (L.comap (cmap ρ v)) r hr (by
      intro z hz
      rw [mem_comap, cmap_vec]
      by_cases hzv : z = v
      · subst hzv; rw [hvL]; exact zero_mem _
      · exact hsupp z (by simpa [hzv] using hz))
    refine ⟨fun o => o.elim t a, ?_, ?_⟩
    · rw [Fintype.sum_option, ha]; rfl
    · rintro (_ | i) hi z hz
      · have : z = v := by
          by_contra hne
          exact hz (by simp [GAM.contr, hne])
        subst this; rw [hvL]; exact zero_mem _
      · exact ha' i hi z hz

end GAM
