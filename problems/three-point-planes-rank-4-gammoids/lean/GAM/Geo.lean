import GAM.Geo3

/-! # The theorem for vector configurations. -/

namespace GAM
open Submodule Module

universe u
variable {V : Type*} {Q : Type u} [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]

/-- Step 4: exactly two long lines through `v`. -/
theorem two_heavy {q : V → Q} (hq : Ineq q) {S : Finset V} (hS : Simple q S)
    (hr : 4 ≤ finrank ℝ (span ℝ (q '' (S : Set V)))) {v : V} (hv : v ∈ S) {F₁ F₂ : Submodule ℝ Q}
    (hF₁ : finrank ℝ F₁ = 2) (hF₂ : finrank ℝ F₂ = 2) (hne : F₁ ≠ F₂)
    (hvF₁ : q v ∈ F₁) (hvF₂ : q v ∈ F₂) (hF₁3 : 3 ≤ (on q S F₁).card) (hF₂3 : 3 ≤ (on q S F₂).card)
    {T : Set V} (hTS : T ⊆ S) (hvT : v ∉ T)
    (hP : finrank ℝ (span ℝ (insert (q v) (q '' T))) ≤ 3) (hcov : ∀ x ∈ S, q x ∈ F₁ ∨ q x ∈ F₂ ∨ x ∈ T)
    (hcon : ∀ v ∈ S, ∃ (Q' : Type u) (_ : AddCommGroup Q') (_ : Module ℝ Q') (_ : FiniteDimensional ℝ Q')
      (f : Q →ₗ[ℝ] Q'), LinearMap.ker f = span ℝ {q v} ∧ Ineq (f ∘ q)) : ThreePt q S := by
  classical
  set P := span ℝ (insert (q v) (q '' T)) with hPdef
  have hvP : q v ∈ P := subset_span (Set.mem_insert _ _)
  have hTP : ∀ x ∈ T, q x ∈ P := fun x hx => subset_span (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)
  have hv0 := hS.1 v hv
  have hinf : F₁ ⊓ F₂ = span ℝ {q v} := inf_line hF₁ hF₂ hne hv0 hvF₁ hvF₂
  have hE3 : finrank ℝ (F₁ ⊔ F₂ : Submodule ℝ Q) = 3 := by
    have := finrank_sup_add_finrank_inf_eq F₁ F₂
    rw [hinf, finrank_span_singleton hv0] at this
    omega
  obtain ⟨t, htT, htE⟩ : ∃ t ∈ T, q t ∉ F₁ ⊔ F₂ := by
    by_contra h
    push Not at h
    have : finrank ℝ (span ℝ (q '' (S : Set V))) ≤ finrank ℝ (F₁ ⊔ F₂ : Submodule ℝ Q) := by
      refine finrank_mono (span_le.2 ?_)
      rintro _ ⟨x, hx, rfl⟩
      rcases hcov x hx with h' | h' | h'
      · exact mem_sup_left h'
      · exact mem_sup_right h'
      · exact h x h'
    omega
  have hnot : ¬ (F₁ ≤ P ∧ F₂ ≤ P) := by
    rintro ⟨h1, h2⟩
    have := eq_of_le_of_finrank_le (sup_le h1 h2) (by omega)
    exact htE (this ▸ hTP t htT)
  have hmeet : ∀ {F : Submodule ℝ Q}, finrank ℝ F = 2 → q v ∈ F → ¬ F ≤ P → F ⊓ P = span ℝ {q v} := by
    intro F hF hvF hn
    symm
    refine eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).2 ⟨hvF, hvP⟩) ?_
    rw [finrank_span_singleton hv0]
    have : F ⊓ P < F := lt_of_le_of_ne inf_le_left fun h => hn (inf_eq_left.1 h)
    have := finrank_lt_finrank_of_lt this
    omega
  set U := (on q S P).erase v with hU
  have hUm : ∀ x, x ∈ U ↔ x ≠ v ∧ x ∈ S ∧ q x ∈ P := fun x => by rw [hU, Finset.mem_erase, mem_on]
  have hTU : ∀ x ∈ T, x ∈ U := fun x hx => (hUm x).2 ⟨fun h => hvT (h ▸ hx), hTS hx, hTP x hx⟩
  -- one long line inside `P`, the other not
  have hone : ∀ {F G : Submodule ℝ Q}, finrank ℝ F = 2 → finrank ℝ G = 2 → q v ∈ G → 3 ≤ (on q S F).card →
      3 ≤ (on q S G).card → F ≤ P → ¬ G ≤ P → q t ∉ F → (∀ x ∈ S, q x ∈ F ∨ q x ∈ G ∨ x ∈ T) → ThreePt q S := by
    intro F G hF hG hvG hF3 hG3 hFP hGP htF hc
    have hi := hmeet hG hvG hGP
    obtain ⟨w, hw, -, -, hwG, -, hwv, -, -⟩ := exists_other hG3 v
    have hwP : q w ∉ P := by
      intro h
      have : q w ∈ G ⊓ P := ⟨hwG, h⟩
      rw [hi] at this
      exact hwv (hS.2 w hw v hv this)
    obtain ⟨a, ha, b, hb, haF, hbF, hav, hbv, hab⟩ := exists_other hF3 v
    refine case_plane hq hS hv hi hw hwG hwP (fun x hx => ?_) ?_
    · rcases hc x hx with h | h | h
      · exact Or.inr (hFP h)
      · exact Or.inl h
      · exact Or.inr (hTP x h)
    · have hn : q t ∉ span ℝ {q a, q b} := by rwa [line_eq hS ha hb hab hF haF hbF]
      have h3 := fr_insert hn
      rw [fr_pair' hS ha hb hab] at h3
      refine le_of_eq_of_le h3.symm (finrank_mono (span_mono ?_))
      rintro _ (rfl | rfl | rfl)
      · exact ⟨t, hTU t htT, rfl⟩
      · exact ⟨a, (hUm a).2 ⟨hav, ha, hFP haF⟩, rfl⟩
      · exact ⟨b, (hUm b).2 ⟨hbv, hb, hFP hbF⟩, rfl⟩
  by_cases h1 : F₁ ≤ P
  · exact hone hF₁ hF₂ hvF₂ hF₁3 hF₂3 h1 (fun h2 => hnot ⟨h1, h2⟩) (fun h => htE (mem_sup_left h)) hcov
  by_cases h2 : F₂ ≤ P
  · exact hone hF₂ hF₁ hvF₁ hF₂3 hF₁3 h2 h1 (fun h => htE (mem_sup_right h)) (fun x hx => by
      have := hcov x hx; tauto)
  have hi₁ := hmeet hF₁ hvF₁ h1
  have hi₂ := hmeet hF₂ hvF₂ h2
  by_cases hUr : 3 ≤ finrank ℝ (span ℝ (q '' (U : Set V)))
  · have hvU : v ∈ on q S P := mem_on.2 ⟨hv, hvP⟩
    obtain ⟨a, ha, b, hb, hab, h⟩ := ordinary hq (hS.mono fun x hx => (mem_on.1 hx).1)
      (Finset.erase_subset v (on q S P)) hUr (by rw [Finset.card_erase_of_mem hvU]; omega)
    have ha := (hUm a).1 ha
    have hb := (hUm b).1 hb
    have hvab : q v ∉ span ℝ {q a, q b} := fun hh =>
      (h v hvU hh).elim (fun e => ha.1 e.symm) fun e => hb.1 e.symm
    have hor : q a ∉ F₁ ⊔ F₂ ∨ q b ∉ F₁ ⊔ F₂ := by
      by_contra hh
      push Not at hh
      have hle : span ℝ {q a, q b} ≤ (F₁ ⊔ F₂) ⊓ P := span_le.2 (by
        rintro _ (rfl | rfl)
        exacts [⟨hh.1, ha.2.2⟩, ⟨hh.2, hb.2.2⟩])
      have hlt : (F₁ ⊔ F₂) ⊓ P < P := lt_of_le_of_ne inf_le_right fun e =>
        htE ((inf_eq_right.1 e) (hTP t htT))
      have hlt := finrank_lt_finrank_of_lt hlt
      have h2 := fr_pair' hS ha.2.1 hb.2.1 hab
      have he : span ℝ {q a, q b} = (F₁ ⊔ F₂) ⊓ P := eq_of_le_of_finrank_le hle (by omega)
      exact hvab (by rw [he]; exact ⟨mem_sup_left hvF₁, hvP⟩)
    have hcov' : ∀ x ∈ S, q x ∈ F₁ ∨ q x ∈ F₂ ∨ q x ∈ P := fun x hx =>
      (hcov x hx).imp_right fun h => h.imp_right (hTP x)
    rcases hor with hh | hh
    · obtain ⟨Q', _, _, _, f, hf, hfq⟩ := hcon a ha.2.1
      exact two_heavy_ordinary hS hv hF₁ hF₂ hne hvF₁ hvF₂ hF₁3 hi₁ hi₂ hcov' ha.2.1 hb.2.1 hab ha.2.2 hb.2.2
        (fun x hx hxP hxl => h x (mem_on.2 ⟨hx, hxP⟩) hxl) ha.1 hb.1 hh hf hfq
    · obtain ⟨Q', _, _, _, f, hf, hfq⟩ := hcon b hb.2.1
      exact two_heavy_ordinary hS hv hF₁ hF₂ hne hvF₁ hvF₂ hF₁3 hi₁ hi₂ hcov' hb.2.1 ha.2.1 hab.symm hb.2.2 ha.2.2
        (fun x hx hxP hxl => (h x (mem_on.2 ⟨hx, hxP⟩) (by rwa [Set.pair_comm])).symm) hb.1 ha.1 hh hf hfq
  · refine two_heavy_collinear (K := span ℝ (q '' (U : Set V))) hS hv hF₁ hF₂ hne hvF₁ hvF₂ hF₁3 hF₂3 (by omega) (hTS htT)
      (subset_span ⟨t, hTU t htT, rfl⟩) htE fun x hx => ?_
    exact (hcov x hx).imp_right fun h => h.imp_right fun h => subset_span ⟨x, hTU x h, rfl⟩

/-- The theorem for vector configurations satisfying the inequality, also after every contraction. -/
theorem geo {q : V → Q} (hq : Ineq q) {S : Finset V} (hS : Simple q S)
    (hr : 4 ≤ finrank ℝ (span ℝ (q '' (S : Set V))))
    (hcon : ∀ v ∈ S, ∃ (Q' : Type u) (_ : AddCommGroup Q') (_ : Module ℝ Q') (_ : FiniteDimensional ℝ Q')
      (f : Q →ₗ[ℝ] Q'), LinearMap.ker f = span ℝ {q v} ∧ Ineq (f ∘ q)) : ThreePt q S ∨ TwoLines q S := by
  classical
  by_cases hno : ThreePt q S
  · exact Or.inl hno
  obtain ⟨v, hv, 𝓗, hc, h𝓗⟩ := exists_heavy hq hS hr
  obtain ⟨Q', _, _, _, f, hf, hfq⟩ := hcon v hv
  have hP := light_plane hS hv hc h𝓗 hf hfq hno
  set T := {x | x ∈ S ∧ Light q S v x} with hT
  have hTS : T ⊆ S := fun x hx => hx.1
  have hvT : v ∉ T := fun h => h.2.1 rfl
  have hcov : ∀ x ∈ S, x = v ∨ (∃ L ∈ 𝓗, q x ∈ L) ∨ x ∈ T := by
    intro x hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    by_cases hl : Light q S v x
    · exact Or.inr (Or.inr ⟨hx, hl⟩)
    · exact Or.inr (Or.inl ⟨_, heavy_of_not_light hS hv h𝓗 hx hxv hl, subset_span (by simp)⟩)
  obtain h0 | h1 | h2 : 𝓗.card = 0 ∨ 𝓗.card = 1 ∨ 𝓗.card = 2 := by omega
  · exfalso
    rw [Finset.card_eq_zero] at h0
    have : finrank ℝ (span ℝ (q '' (S : Set V))) ≤ finrank ℝ (span ℝ (insert (q v) (q '' T))) := by
      refine finrank_mono (span_mono ?_)
      rintro _ ⟨x, hx, rfl⟩
      rcases hcov x hx with rfl | ⟨L, hL, -⟩ | h
      · exact Set.mem_insert _ _
      · simp [h0] at hL
      · exact Set.mem_insert_of_mem _ ⟨x, h, rfl⟩
    omega
  · obtain ⟨F, rfl⟩ := Finset.card_eq_one.1 h1
    obtain ⟨a1, a2, a3⟩ := (h𝓗 F).1 (by simp)
    refine one_heavy hq hS hr hv a1 a2 a3 hTS hvT hP fun x hx => ?_
    rcases hcov x hx with rfl | ⟨L, hL, h⟩ | h
    · exact Or.inl a2
    · rw [Finset.mem_singleton] at hL
      exact Or.inl (hL ▸ h)
    · exact Or.inr h
  · obtain ⟨F₁, F₂, hne, rfl⟩ := Finset.card_eq_two.1 h2
    obtain ⟨a1, a2, a3⟩ := (h𝓗 F₁).1 (by simp)
    obtain ⟨b1, b2, b3⟩ := (h𝓗 F₂).1 (by simp)
    left
    refine two_heavy hq hS hr hv a1 b1 hne a2 b2 a3 b3 hTS hvT hP (fun x hx => ?_) hcon
    rcases hcov x hx with rfl | ⟨L, hL, h⟩ | h
    · exact Or.inl a2
    · rw [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end GAM
